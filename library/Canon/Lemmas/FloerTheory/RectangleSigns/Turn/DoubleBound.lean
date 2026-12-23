/-
A bound for the double turn of right-hand sides, and the coordinate at a puncture as a change.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoublePotential
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotation

/-!
# Bounds for changes with bounded weights

A change that keeps two weights up to one factor carries right-hand sides with a bound that depends
on the factor alone.  The double turn does so with the factor twenty five for every height, and the
coordinate at the puncture of a triangle keeps the weight of the triangle.

## Main results

* `FloerTheory.RectangleSigns.exists_norm_changeFields_le`: the bound for a change.
* `FloerTheory.RectangleSigns.exists_norm_doubleTarget_le`: **one bound for all double turns**.
* `FloerTheory.RectangleSigns.isWeightChange_cornerMap`: the coordinate at the puncture.
-/

open Complex Set MeasureTheory Filter FloerAnalysis
open FloerAnalysis.Punctured
open FloerAnalysis.Gauge (mulI)
open HeegaardFloer (strip)
open scoped Real ENNReal NNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {C C' : Finset ℝ} {T T' : ℂ → ℂ}

/-- The factor of a change is bounded by one more than the factor of the weights. -/
theorem norm_changeFactor_le_of_density_le {M : ℝ≥0} {x : ℝ × ℝ}
    (hM : puncturedDensity C' (holoMap T x) * ‖T' (equivRealProdCLM.symm x)‖ ^ 2 ≤
      M * puncturedDensity C x) :
    ‖changeFactor C C' T T' x‖ ≤ 1 + M := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hp := zero_lt_one.trans_le (one_le_puncturedDensity C x)
  have hp' := zero_lt_one.trans_le (one_le_puncturedDensity C' (holoMap T x))
  rw [changeFactor, norm_mul, norm_real, norm_mul, Real.norm_of_nonneg (scale_spec C x).1.le,
    Real.norm_of_nonneg (show 0 ≤ unscale C' _ from Real.sqrt_nonneg _), scale, unscale, unscale,
    mul_pow, mul_pow, inv_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hp'.le, ← mul_assoc,
    mul_comm _ (puncturedDensity C x)⁻¹, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hp,
    mul_comm (‖_‖ ^ 2)]
  exact hM.trans (mul_le_mul_of_nonneg_right (by nlinarith [M.coe_nonneg]) hp.le)

/-- **The bound for a change.** -/
theorem exists_norm_changeFields_le (d : ℕ) (M : ℝ≥0) : ∃ K : ℝ,
    ∀ {C C' : Finset ℝ} {T T' : ℂ → ℂ} (h : IsWeightChange C C' T T'),
      (∀ x ∈ interior strip,
        puncturedDensity C' (holoMap T x) * ‖T' (equivRealProdCLM.symm x)‖ ^ 2 ≤
            M * puncturedDensity C x ∧
          puncturedDensity C x ≤
            M * (puncturedDensity C' (holoMap T x) * ‖T' (equivRealProdCLM.symm x)‖ ^ 2)) →
        ‖(changeFields (A := fun _ => mulI d) h (mulI_field_props d).1 :
          Lp (Fin d → ℂ) 4 (puncturedMeasure C') →L[ℝ] Lp (Fin d → ℂ) 4 (puncturedMeasure C))‖ ≤
            K := by
  set N : ℝ≥0 := (1 + M) * (1 + ‖mulI d‖₊)
  refine ⟨N * (M : ℝ) ^ (1 / (4 : ℝ≥0∞)).toReal, fun {C C' T T'} h hx => ?_⟩
  obtain ⟨_, _, hs⟩ := h.exists_isSubstitution_fields (A := fun _ => mulI d) (mulI_field_props d).1
  have hs' : IsSubstitution (puncturedMeasure C) (puncturedMeasure C') (interior strip) (holoMap T)
      (fun x => conjAction (mulI d) (changeFactor C C' T T' x)) M N := by
    refine ⟨hs.measurableSet, hs.aemeasurable,
      map_holoMap_le h.hasDerivAt h.mapsTo h.injOn fun x hxs => (hx x hxs).2,
      hs.aestronglyMeasurable, ?_⟩
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hxs
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    refine (norm_conjAction_le _ _).trans ?_
    push_cast [N]
    exact mul_le_mul_of_nonneg_right (norm_changeFactor_le_of_density_le (hx x hxs).1)
      (by positivity)
  have hn : ‖(substitution hs' : Lp (Fin d → ℂ) 4 (puncturedMeasure C') →L[ℝ]
      Lp (Fin d → ℂ) 4 (puncturedMeasure C))‖ ≤ N * (M : ℝ) ^ (1 / (4 : ℝ≥0∞)).toReal :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  refine le_trans (le_of_eq (congrArg _ ?_)) hn
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_changeFields h (A := fun _ => mulI d) (mulI_field_props d).1 f,
    coeFn_substitution hs' f, ae_mem_interior C] with x h₁ h₂ hxs
  rw [h₁, h₂, substitutionFun, indicator_of_mem hxs]

variable {H : ℝ}

/-- **The double turn keeps the weight up to twenty five.** -/
theorem density_doubleTurn_le (hH : 0 < H) {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    puncturedDensity ({0, H} : Finset ℝ) (holoMap (doubleTurn H) x) *
          ‖doubleDeriv H (equivRealProdCLM.symm x)‖ ^ 2 ≤
        25 * puncturedDensity ({0, H} : Finset ℝ) x ∧
      puncturedDensity ({0, H} : Finset ℝ) x ≤
        25 * (puncturedDensity ({0, H} : Finset ℝ) (holoMap (doubleTurn H) x) *
          ‖doubleDeriv H (equivRealProdCLM.symm x)‖ ^ 2) := by
  have hy : holoMap (turnStrip H) x ∈ interior strip := by
    rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_turnStrip (mem_interior_strip_iff.1 hx)
  obtain ⟨a₁, a₂⟩ := density_turn_le hH hx
  obtain ⟨b₁, b₂⟩ := density_turn_le (dualHeight_pos hH) hy
  rw [dualHeight_dualHeight hH, ← holoMap_doubleTurn,
    show equivRealProdCLM.symm (holoMap (turnStrip H) x) =
      turnStrip H (equivRealProdCLM.symm x) from
        ContinuousLinearEquiv.symm_apply_apply _ _] at b₁ b₂
  rw [doubleDeriv, norm_mul, mul_pow]
  set u := ‖turnDeriv H (equivRealProdCLM.symm x)‖ ^ 2
  set v := ‖turnDeriv (dualHeight H) (turnStrip H (equivRealProdCLM.symm x))‖ ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right b₁ hu],
    by nlinarith [mul_le_mul_of_nonneg_right b₂ hu]⟩

/-- **One bound for all double turns.** -/
theorem exists_norm_doubleTarget_le (d : ℕ) : ∃ K : ℝ, ∀ {H : ℝ} (hH : 0 < H),
    ∀ f : RectangleE d H, ‖doubleTarget hH f‖ ≤ K * ‖f‖ := by
  obtain ⟨K, hK⟩ := exists_norm_changeFields_le d 25
  refine ⟨K, fun hH f => ?_⟩
  exact ContinuousLinearMap.le_of_opNorm_le _
    (hK (isWeightChange_doubleTurn hH) fun x hx => by simpa using density_doubleTurn_le hH hx) f

/-- The coordinate at the puncture keeps the weight of the triangle up to three. -/
theorem density_cornerMap_le {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    puncturedDensity ({0} : Finset ℝ) (holoMap (cornerMap 0) x) *
          ‖cornerDeriv 0 (equivRealProdCLM.symm x)‖ ^ 2 ≤
        3 * puncturedDensity ({0} : Finset ℝ) x ∧
      puncturedDensity ({0} : Finset ℝ) x ≤
        3 * (puncturedDensity ({0} : Finset ℝ) (holoMap (cornerMap 0) x) *
          ‖cornerDeriv 0 (equivRealProdCLM.symm x)‖ ^ 2) := by
  set z := equivRealProdCLM.symm x
  have hz : z ∈ complexStrip := mem_interior_strip_iff.1 hx
  have h1 := cornerExp_sub_one_ne_zero (c := 0) hz
  have h0 : cornerExp 0 z ≠ 0 := Complex.exp_ne_zero _
  have key : cornerDeriv 0 (cornerMap 0 z) * cornerDeriv 0 z = -(1 + cornerDeriv 0 z) := by
    have h2 : (1 : ℂ) - cornerExp 0 z ≠ 0 := fun e => h1 (by linear_combination -e)
    rw [cornerDeriv, cornerDeriv, cornerExp_cornerMap hz,
      show (1 : ℂ) - (1 - cornerExp 0 z)⁻¹ = -cornerExp 0 z / (1 - cornerExp 0 z) by
        field_simp; ring]
    field_simp
    ring
  simp only [puncturedDensity, Finset.sum_singleton, holoMap,
    ContinuousLinearEquiv.symm_apply_apply, add_mul, one_mul, ← mul_pow, ← norm_mul]
  rw [show equivRealProdCLM.symm x = z from rfl, key, norm_neg]
  set a := cornerDeriv 0 z
  have k₁ : ‖1 + a‖ ≤ 1 + ‖a‖ := by simpa using norm_add_le (1 : ℂ) a
  have k₂ : 1 ≤ ‖1 + a‖ + ‖a‖ := by simpa using norm_sub_le (1 + a) a
  constructor <;>
    nlinarith [sq_nonneg (‖a‖ - 1), sq_nonneg (‖1 + a‖ - ‖a‖), norm_nonneg a,
      norm_nonneg (1 + a)]

/-- **The coordinate at the puncture keeps the weight of the triangle.** -/
theorem isWeightChange_cornerMap :
    IsWeightChange ({0} : Finset ℝ) {0} (cornerMap 0) (cornerDeriv 0) where
  hasDerivAt _ := hasDerivAt_cornerMap
  mapsTo := mapsTo_cornerMap
  injOn := cornerInv_cornerMap.injOn
  measurable := (measurable_cornerInv_cornerMap 0).2.1
  measurable_deriv := (measurable_cornerInv_cornerMap 0).2.2
  le_density := ⟨3, fun _ hx => by simpa using (density_cornerMap_le hx).1⟩
  density_le := ⟨3, fun _ hx => by simpa using (density_cornerMap_le hx).2⟩

end FloerTheory.RectangleSigns

end
