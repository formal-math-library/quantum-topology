/-
The cylinder in the collar of a bordism, up to a given depth.
-/
import Canon.Lemmas.Bordism.CylinderUnitProduct

/-!
# The cylinder in a thin collar

A bordism is a gluing of itself and the cylinder over its outgoing end in such a way that the
cylinder fills the collar up to a small depth.  A subset that is a product in the collar only loses
its part in the cylinder.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isGluing_depth`
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set SmoothReparam

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **The cylinder in a thin collar.**  A bordism is a gluing of itself and the cylinder over its
outgoing end where the level `u` of the cylinder goes to the depth `ψ u < ε`, and every subset that
is a product up to the depth `ε` goes to its part below the cylinder. -/
theorem exists_isGluing_depth (U : BordismB M N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : ℝ → ℝ) (j₁ : U.carrier → U.carrier) (j₂ : (cylinder N).carrier → U.carrier),
      IsGluing U (cylinder N) U j₁ j₂ ∧ Continuous ψ ∧ StrictAntiOn ψ (Icc 0 1) ∧ ψ 1 = 0 ∧
      ψ 0 < ε ∧
      (∀ w, j₂ w = U.outCollar
        (halfLineMk (ψ (cylinderDiffeomorph N w).1), (cylinderDiffeomorph N w).2)) ∧
      ∀ (K : Set U.carrier) (C : Set N.carrier),
        (∀ q, halfLineCoord q.1 < ε → (U.outCollar q ∈ K ↔ q.2 ∈ C)) →
          j₁ '' K = K \ U.outCollar '' {q | halfLineCoord q.1 < ψ 0} := by
  obtain ⟨σ, β, hσ, hβ, hg⟩ := exists_isGluing_cylinder_shrink U hε
  set U' := U.shrinkOutCollar hε with hU'
  have hout : ∀ q, U'.outCollar q = U.outCollar (halfLineMap (shrink ε) q.1, q.2) := fun _ => rfl
  have hs := strictMono_shrink hε
  have hs0 := shrink_zero hε
  refine ⟨fun u => shrink ε (1 - β u), _, _, hg,
    (contDiff_shrink ε).continuous.comp (continuous_const.sub hβ.contDiff.continuous),
    fun u _ v _ huv => hs (sub_lt_sub_left (hβ.strictMono huv) 1), ?_, shrink_lt hε _, fun w => ?_,
    fun K C hK => ?_⟩
  · simp only [hβ.apply_one, sub_self, hs0]
  · have h1 := hβ.le_one (cylinderDiffeomorph N w).1.2.2
    show U'.outCollar _ = _
    rw [hout, halfLineMap, halfLineCoord_mk_of_nonneg (by linarith)]
  · have hc : ∀ q, U'.outCollar q ∈ K ↔ q.2 ∈ C := fun q =>
      hK (halfLineMap (shrink ε) q.1, q.2) (halfLineCoord_halfLineMap_shrink_lt hε q.1)
    have hK' : ∀ w, collarTwist U'.outCollar σ w ∈ K ↔ w ∈ K := fun w => by
      by_cases hw : w ∈ range U'.outCollar
      · obtain ⟨q, rfl⟩ := hw
        rw [collarTwist_apply U'.injective_outCollar, hc, hc]
      · rw [collarTwist_of_notMem_range hw]
    have hd : U'.outCollar '' {q | halfLineCoord q.1 < 1} =
        U.outCollar '' {q | halfLineCoord q.1 < shrink ε (1 - β 0)} := by
      rw [hβ.apply_zero, sub_zero]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨(halfLineMap (shrink ε) q.1, q.2), ?_, rfl⟩
        show halfLineCoord (halfLineMk (shrink ε (halfLineCoord q.1))) < _
        rw [halfLineCoord_mk_of_nonneg (shrink_nonneg hε (halfLineCoord_nonneg _))]
        exact hs hq
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le_one' ℝ)
          (contDiff_shrink ε).continuous.continuousOn
          (show halfLineCoord q.1 ∈ Icc (shrink ε 0) (shrink ε 1) from
            ⟨hs0.symm ▸ halfLineCoord_nonneg _, le_of_lt hq⟩)
        refine ⟨(halfLineMk t, q.2), ?_, ?_⟩
        · show halfLineCoord (halfLineMk t) < 1
          rw [halfLineCoord_mk_of_nonneg ht.1]
          exact hs.lt_iff_lt.1 (he ▸ hq)
        · rw [hout, halfLineMap, halfLineCoord_mk_of_nonneg ht.1, he, halfLineMk_coord]
    rw [← hd]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hK' w).2 hw, (range_collarTwist_outCollar U' hσ).subset ⟨w, rfl⟩⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨w, rfl⟩ := (range_collarTwist_outCollar U' hσ).superset hx'
      exact ⟨w, (hK' w).1 hx, rfl⟩

end FurtherTheorems.GraphLikeBasis
