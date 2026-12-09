-- trureturing-ref: 70996b960d2cd874030af808348326f314616b98
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.HeredityGraphRefutation

open D5.S3.QuadraticForms.EvolutionAlgebras.DegenerateGraphBalanceRefutation (associatedGraph)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro detects
  apply D5.S3.QuadraticForms.EvolutionAlgebras.HeredityGraphRefutation.result
  intro K _ _ V W ι _ _ _ _ _ μ ν b c hμ hν hb hc sameGraph
  refine detects K V W ι μ ν b c hμ hν hb hc ?_
  intro i j
  change (associatedGraph μ b).Adj i j ↔ (associatedGraph ν c).Adj i j
  rw [sameGraph]
