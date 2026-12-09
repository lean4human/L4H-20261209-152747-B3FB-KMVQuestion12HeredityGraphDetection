import Mathlib

/-- An evolution algebra has a commutative bilinear product and a natural basis. -/
def KMVQuestion12Graph.IsEvolutionAlgebra {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ x y, μ x y = μ y x) ∧
    ∃ (ι : Type) (b : Module.Basis ι K V), ∀ i j, i ≠ j → μ (b i) (b j) = 0

/-- Restrict the product to a multiplication-closed linear subspace. -/
noncomputable def KMVQuestion12Graph.inheritedProduct {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V) (S : Submodule K V)
    (closed : ∀ (x y : V), x ∈ S → y ∈ S → μ x y ∈ S) :
    S →ₗ[K] S →ₗ[K] S :=
  (μ.domRestrict₁₂ S S).codRestrict₂ S.subtype Subtype.val_injective
    (fun x y => ⟨⟨μ x.val y.val, closed x.val y.val x.property y.property⟩, rfl⟩)

/-- A hereditary evolution algebra has an intrinsic natural basis in each subalgebra. -/
def KMVQuestion12Graph.Hereditary {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  ∀ (S : Submodule K V) (closed : ∀ (x y : V), x ∈ S → y ∈ S → μ x y ∈ S),
    KMVQuestion12Graph.IsEvolutionAlgebra (KMVQuestion12Graph.inheritedProduct μ S closed)

/-- The affirmative single-graph assertion in Question 12 of arXiv:2610.22248v1. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [CharZero K]
    (V W ι : Type) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Finite ι]
    (μ : V →ₗ[K] V →ₗ[K] V) (ν : W →ₗ[K] W →ₗ[K] W)
    (b : Module.Basis ι K V) (c : Module.Basis ι K W),
    KMVQuestion12Graph.IsEvolutionAlgebra μ →
    KMVQuestion12Graph.IsEvolutionAlgebra ν →
    (∀ i j, i ≠ j → μ (b i) (b j) = 0) →
    (∀ i j, i ≠ j → ν (c i) (c j) = 0) →
    (∀ i j, (b.repr (μ (b i) (b i)) j ≠ 0) ↔ (c.repr (ν (c i) (c i)) j ≠ 0)) →
    (KMVQuestion12Graph.Hereditary μ ↔ KMVQuestion12Graph.Hereditary ν)
