/-
Charts about the base points of the circles of the spun disc with holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.HoleChart
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunDiagram

/-!
# Charts about the base points of the circles

## Main results

* `FurtherProofs.KuperbergHennings.exists_isBaseChart_slitCircle`: the base points of the circles
  of the diagram are zeros of index `-1`, and charts which show this avoid the slab.
-/

open Set Kuperberg Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- **The base points of the circles** are zeros of index `-1` of the combing. -/
theorem exists_isBaseChart_slitCircle (σ : ℤˣ) (k : Fin n) :
    ∃ χ, IsBaseChart (isDefining_discFun n).orientation (bookFrame n)
        (height (isDefining_discFun n)) χ ∧ χ 0 = slitCircle σ k 1 ∧
      ∀ v, χ v ∉ spunSlab n '' slabBox (movedPart n) (1 / 2) := by
  obtain ⟨χ, h, h0, hχ⟩ := exists_isBaseChart k (ε := (σ : ℤ)) (by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp)
  refine ⟨χ, h, (isDefining_discFun n).isEmbedding_val.injective ?_, ?_⟩
  · rw [h0, val_slitCircle, slitHeight_eq, holeRadius]
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
    · simp [holeCentre]
    · simp [div_eq_mul_inv]
    · simp
    · simp
  · rintro v ⟨x, hx, e⟩
    have h1 := hχ v
    rw [← e, val_spunSlab ⟨movedPart_subset_slabRegion n hx.1, hx.2⟩, slabVal,
      toPlane.symm_apply_apply, expand_shrink] at h1
    linarith [hx.1.2.2.2 k]

end FurtherProofs.KuperbergHennings

end
