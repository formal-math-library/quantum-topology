/-
Inclusions of the weighted spaces of the half plane with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Rotation
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothTests

/-!
# Inclusions of weighted spaces

If a weight is bounded by a multiple of another one and the scales are comparable, sections and
right-hand sides for the second weight are ones for the first.

## Main results

* `ScaledHalfPlane.exists_inclusion`: the inclusions, which commute with the operators.
-/

open MeasureTheory Set Filter
open KnotContact (upperHalf)
open FloerAnalysis (GLUA.IsBoundedField)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X X' : Finset ℂ} {C C' c : ℝ} {w w' : ℂ → ℝ}

/-- **Inclusions of weighted spaces.**  Sections and right-hand sides for the weight `w` are ones for
the weight `w'`, the first densely many of the second, and the operators agree. -/
theorem exists_inclusion (hX : IsMarking X) (hX' : IsMarking X') (hw : IsWeight X C w)
    (hw' : IsWeight X' C' w') (hc : 1 ≤ c)
    (h : ∀ z ∈ upperHalf \ (X ∪ X' : Finset ℂ), w' z ≤ c * w z ∧ scale X z ≤ c * scale X' z ∧
      scale X' z ≤ c * scale X z) (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    ∃ (i : sections X w F →L[ℝ] sections X' w' F)
      (j : Lp (Fin d → ℂ) 4 (area X w) →L[ℝ] Lp (Fin d → ℂ) 4 (area X' w')),
      Function.Injective i ∧ DenseRange j ∧
      (∀ ξ, ((i ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z =>
        ((ξ.1 z).1, (scale X' z / scale X z) • (ξ.1 z).2)) ∧
      (∀ f, (j f : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z =>
        (scale X' z / scale X z) • f z) ∧
      ∀ B, GLUA.IsBoundedField (area X w) (symbol X B) →
        GLUA.IsBoundedField (area X' w') (symbol X' B) →
          ∀ ξ, operator X' w' F B (i ξ) = j (operator X w F B ξ) := by
  have hae := ae_restrict_mem_diff (X ∪ X')
  have hsub {z : ℂ} (hz : z ∈ upperHalf \ (X ∪ X' : Finset ℂ)) :
      z ∈ upperHalf \ X ∧ z ∈ upperHalf \ X' := by
    rw [Finset.coe_union, ← sdiff_sdiff] at hz
    exact ⟨hz.1, hz.1.1, hz.2⟩
  have hs {z : ℂ} (hz : z ∈ upperHalf \ (X ∪ X' : Finset ℂ)) : 0 < scale X z ∧ 0 < scale X' z :=
    ⟨scale_pos hX.1 (hsub hz).1.2, scale_pos hX'.1 (hsub hz).2.2⟩
  have h0 (z : ℂ) : fderivWithin ℝ (scalarField fun _ => 1 : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ)
      upperHalf z = 0 := fderivWithin_const_apply _
  have hm : IsMultiplier X w F X' w' F c (scalarField fun _ => 1) :=
    { one_le := hc
      contDiffOn := (contDiff_scalarField contDiff_const).contDiffOn
      boundary := fun s _ x hx => by rwa [scalarField_apply, one_smul]
      norm_le := fun z hz => by
        have h1 := norm_scalarField_le (d := d) (fun _ => 1) z
        rw [abs_one] at h1
        exact (mul_le_of_le_one_right (hw'.pos z (hsub hz).2).le h1).trans (h z hz).1
      norm_fderiv_le := fun z hz => by
        rw [h0, ContinuousLinearMap.opNorm_zero, mul_zero, mul_zero]
        exact mul_nonneg (zero_le_one.trans hc) (hw.pos z (hsub hz).1).le
      comparable := fun z hz => .inr (h z hz).2 }
  obtain ⟨i, -, hi⟩ := hm.exists_map hX hX' hw hw'
  obtain ⟨j, -, hj⟩ := exists_targetMap hX hX' hw hw' (d := d) (c := c ^ 2) (one_le_pow₀ hc)
    (m := scalarField fun z => scale X' z / scale X z)
    (((measurable_scale X').div (measurable_scale X)).aestronglyMeasurable.smul_const _) (by
      filter_upwards [hae] with z hz
      obtain ⟨h1, h2, h3⟩ := h z hz
      have h4 := norm_scalarField_le (d := d) (fun z => scale X' z / scale X z) z
      have h5 : scale X' z / scale X z ≤ c := (div_le_iff₀ (hs hz).1).2 h3
      rw [abs_of_pos (div_pos (hs hz).2 (hs hz).1)] at h4
      have h6 := (hw'.pos z (hsub hz).2).le
      refine .inr ⟨?_, h2.trans ?_⟩
      · calc w' z * _ ≤ w' z * c := by gcongr; exact h4.trans h5
          _ ≤ c * w z * c := by gcongr
          _ = c ^ 2 * w z := by ring
      · gcongr
        exacts [(hs hz).2.le, le_self_pow₀ hc two_ne_zero])
  have hi' : ∀ ξ, ((i ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z =>
      ((ξ.1 z).1, (scale X' z / scale X z) • (ξ.1 z).2) := fun ξ => by
    filter_upwards [hi ξ] with z h1
    rw [h1, productRule, h0]
    simp [scalarField_apply, smul_smul, div_eq_mul_inv, Prod.ext_iff]
  refine ⟨i, j, (injective_iff_map_eq_zero i).2 fun ξ hξ => Subtype.ext (Lp.ext ?_), ?_, hi', hj,
    fun B hB hB' ξ => Lp.ext ((ae_area_iff hX' hw').2 ?_)⟩
  · refine EventuallyEq.trans ((ae_area_iff hX hw).2 ?_) (Lp.coeFn_zero _ _ _).symm
    filter_upwards [hi' ξ, (ae_area_iff hX' hw').1
      (Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X' w')), hae] with z h1 h2 hz
    rw [hξ] at h1
    have h3 := h1.symm.trans h2
    have h4 : (scale X' z / scale X z) • (ξ.1 z).2 = 0 := congrArg Prod.snd h3
    exact Prod.ext (congrArg Prod.fst h3 :)
      ((smul_eq_zero.1 h4).resolve_left (div_pos (hs hz).2 (hs hz).1).ne')
  · refine (dense_openTests hX' hw').mono ?_
    rintro f ⟨g, hg, hf⟩
    have h1 := memLp_of_openTests hX hw (smul_mem_openTests hg (contDiffOn_scale hX))
    refine ⟨h1.toLp _, Lp.ext ((ae_area_iff hX' hw').2 ?_)⟩
    filter_upwards [hj (h1.toLp _), (ae_area_iff hX hw).1 h1.coeFn_toLp,
      (ae_area_iff hX' hw').1 hf, hae] with z h2 h3 h4 hz
    rw [h2, h3, h4, scalarField_apply, smul_smul, div_mul_cancel₀ _ (hs hz).1.ne']
  · filter_upwards [(ae_area_iff hX' hw').1 (coeFn_operator hB' (i ξ)), hj (operator X w F B ξ),
      (ae_area_iff hX hw).1 (coeFn_operator hB ξ), hi ξ, hae] with z h1 h2 h3 h4 hz
    rw [h1, h2, h3, h4, symbol_productRule (fun v => ?_) (hsub hz).1.2 hX.1 B, h0]
    · simp [scalarField_apply]
    · simp [scalarField_apply]

end ScaledHalfPlane

end
