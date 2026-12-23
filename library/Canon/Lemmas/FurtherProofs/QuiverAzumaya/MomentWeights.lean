import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentGauge
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.QuiverMatrix
import Canon.QuantumGroup.QuantumQuiver.Reduction

/-!
# The weights of the quantum moment ideal

The quantum groups at the vertices and the torus of diagonal matrices keep the quantum moment ideal
of `D_q(Mat(Q, d))°`.

## Main results

* `FurtherProofs.QuiverAzumaya.isWeighted_reductionIdeal`: the moment ideal.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {q : ℂˣ} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] [Fintype Q.I₁]

/-- The quantum moment ideal is kept by the quantum groups at the vertices and by the torus. -/
theorem isWeighted_reductionIdeal (ξ : Q.I₀ → ℂˣ) :
    IsWeighted (DetLocalizedQuantumQuiverAlgebra.action Q d q) (quiverMatrix Q d q)
      (reductionIdeal q ξ) where
  gauged v := quiverMatrix_gauge (isExchangeFamily_coeff d q v _)
    (actionHom_gen (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) v)
  adjoin_eq_top := adjoin_letter_quiverMatrix
  act_mem v h a ha := act_mem_momentIdeal
    (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) v _ ha h
  exists_torus t := by
    let t' : ∀ w, Fin (d w) → ℂˣ := fun w i => t ⟨w, i⟩
    have hT := FurtherNotions.isExchangeFamily_torusMatrix (q := q)
      (B := DetLocalizedQuantumQuiverAlgebra q Q d) t'
    obtain ⟨θ, hθ⟩ := exists_gauge_torusMatrix (q := q) t'
    refine ⟨θ, fun e => apply_of_torusMatrix t' (quiverMatrix_gauge hT hθ e.1) e.2.1 e.2.2,
      fun a ha => ?_⟩
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨v, i, j, rfl⟩ := ha
      rw [apply_of_torusMatrix t' (momentShift_map_gauge hT θ _ hθ v (ξ v)) i j]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨v, i, j, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul b a _ ha => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ ha

end FurtherProofs.QuiverAzumaya
