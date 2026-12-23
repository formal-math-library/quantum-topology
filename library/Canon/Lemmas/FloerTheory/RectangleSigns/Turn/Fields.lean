/-
Right-hand sides and operators on the strip of a rectangle under the turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.FieldMap
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Change

/-!
# The turn on the operators

Under a holomorphic change of variable with derivative `α + i β` the expression `∂_s + A ∂_t`
is multiplied by `α - β A`, for a field `A` of square `-1`.  So this factor times the quotient of
the scales is the change of the right-hand sides, an isomorphism, and it intertwines the operator
of two fields at the dual height with that of the turned fields at the height.

## Main definitions

* `FloerTheory.RectangleSigns.changeFields`: the change of the right-hand sides.
* `FloerTheory.RectangleSigns.turnFields`: the isomorphism for the turn.
* `FloerTheory.RectangleSigns.turnedTerm`: the turned term of order zero.

## Main results

* `FloerTheory.RectangleSigns.changeFields_changeFields`: the chain rule.
* `FloerTheory.RectangleSigns.rectangleFieldMap_change`: **the intertwining** for a change.
* `FloerTheory.RectangleSigns.rectangleFieldMap_turn`: that for the turn.
-/

open Complex Set MeasureTheory Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Real ENNReal NNReal Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {A A' A'' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {C C' C'' : Finset ℝ}
  {T T' U U' Q Q' : ℂ → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The complex number `c` for the structure `L`: `c.re - c.im L`. -/
def conjAction (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  c.re • ContinuousLinearMap.id ℝ (Fin d → ℂ) - c.im • L

/-- Its values. -/
@[simp]
theorem conjAction_apply (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℂ) (v : Fin d → ℂ) :
    conjAction L c v = c.re • v - c.im • L v :=
  rfl

/-- For a structure it is multiplicative. -/
theorem conjAction_conjAction {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : ∀ v, L (L v) = -v)
    (c c' : ℂ) (v : Fin d → ℂ) : conjAction L c (conjAction L c' v) = conjAction L (c * c') v := by
  simp only [conjAction_apply, map_sub, map_smul, hL, Complex.mul_re, Complex.mul_im]
  module

/-- It is bounded by the modulus. -/
theorem norm_conjAction_le (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℂ) :
    ‖conjAction L c‖ ≤ ‖c‖ * (1 + ‖L‖) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
  exact add_le_add (mul_le_mul (abs_re_le_norm c) ContinuousLinearMap.norm_id_le (norm_nonneg _)
    (norm_nonneg _)) (mul_le_mul_of_nonneg_right (abs_im_le_norm c) (norm_nonneg _))

/-- A structure with bounded difference to `i` is bounded. -/
theorem exists_norm_le_of_isPuncturedTerm (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d) :
    ∃ M, ∀ x ∈ interior strip, ‖A x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hA.bounded
  exact ⟨M + ‖Gauge.mulI d‖, fun x hx =>
    (norm_le_norm_sub_add _ _).trans (add_le_add (hM x hx) le_rfl)⟩

/-- The change of the right-hand sides is a substitution. -/
theorem IsWeightChange.exists_isSubstitution_fields (h : IsWeightChange C C' T T')
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d) :
    ∃ c B : ℝ≥0, IsSubstitution (puncturedMeasure C) (puncturedMeasure C') (interior strip)
      (holoMap T) (fun x => conjAction (A x) (changeFactor C C' T T' x)) c B := by
  obtain ⟨c, hc⟩ := h.exists_map_le
  obtain ⟨K, hK⟩ := h.exists_norm_changeFactor_le
  obtain ⟨M, hM⟩ := exists_norm_le_of_isPuncturedTerm hA
  refine ⟨c, K * (1 + M.toNNReal), isOpen_interior.measurableSet,
    h.measurable_holoMap.aemeasurable, hc, ?_, ?_⟩
  · have hm : Measurable (changeFactor C C' T T') :=
      (h.measurable_deriv.comp equivRealProdCLM.symm.continuous.measurable).mul
        (measurable_ofReal.comp ((measurable_scale C).1.mul
          ((measurable_scale C').2.comp h.measurable_holoMap)))
    have hAm : AEStronglyMeasurable A ((puncturedMeasure C).restrict (interior strip)) :=
      ((hA.continuousOn.add continuousOn_const).congr fun x _ => (sub_add_cancel _ _).symm
        ).aestronglyMeasurable isOpen_interior.measurableSet
    exact ((measurable_re.comp hm).stronglyMeasurable.smul_const _).aestronglyMeasurable.sub
      ((measurable_im.comp hm).aestronglyMeasurable.smul hAm)
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  rw [← norm_toNNReal, Real.toNNReal_le_iff_le_coe]
  refine (norm_conjAction_le _ _).trans ?_
  push_cast
  exact mul_le_mul (hK x hx) (add_le_add le_rfl ((hM x hx).trans (Real.le_coe_toNNReal M)))
    (by positivity) K.coe_nonneg

/-- The right-hand sides of `C'` carried by the change to those of `C`, for the structure `A`. -/
def changeFields (h : IsWeightChange C C' T T') (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d) :
    Lp (Fin d → ℂ) p (puncturedMeasure C') →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  substitution (h.exists_isSubstitution_fields hA).choose_spec.choose_spec

/-- Its values. -/
theorem coeFn_changeFields (h : IsWeightChange C C' T T')
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure C')) :
    changeFields h hA f =ᵐ[puncturedMeasure C]
      fun x => conjAction (A x) (changeFactor C C' T T' x) (f (holoMap T x)) := by
  filter_upwards [coeFn_substitution (h.exists_isSubstitution_fields hA).choose_spec.choose_spec f,
    ae_mem_interior C] with x hx hs
  exact hx.trans (indicator_of_mem hs _)

/-- **The chain rule.** -/
theorem changeFields_changeFields (hT : IsWeightChange C C' T T')
    (hU : IsWeightChange C' C'' U U') (hQ : IsWeightChange C C'' Q Q')
    (he : EqOn Q (U ∘ T) complexStrip) (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (hsq : ∀ x ∈ interior strip, ∀ v, A x (A x v) = -v)
    (hAA' : ∀ x ∈ interior strip, A' (holoMap T x) = A x)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure C'')) :
    changeFields hT hA (changeFields hU hA' f) = changeFields hQ hA f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeFields hT hA (changeFields hU hA' f), coeFn_changeFields hQ hA f,
    hT.ae_comp (coeFn_changeFields hU hA' f), ae_mem_interior C] with x h₁ h₂ h₃ hx
  have hz := mem_interior_strip_iff.1 hx
  have hd : Q' (equivRealProdCLM.symm x) =
      U' (T (equivRealProdCLM.symm x)) * T' (equivRealProdCLM.symm x) :=
    (hQ.hasDerivAt _ hz).unique (((hU.hasDerivAt _ (hT.mapsTo hz)).comp _
      (hT.hasDerivAt _ hz)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_complexStrip.mem_nhds hz) he))
  rw [h₁, h₂, h₃, hAA' x hx, conjAction_conjAction (hsq x hx)]
  simp only [changeFactor, holoMap, ContinuousLinearEquiv.symm_apply_apply, hd, he hz,
    Function.comp_apply]
  set y := equivRealProdCLM (T (equivRealProdCLM.symm x))
  have hσ : (scale C' y : ℂ) * unscale C' y = 1 := by exact_mod_cast (scale_spec C' y).2.2
  refine congrArg (fun c => conjAction (A x) c _) ?_
  push_cast
  linear_combination (T' (equivRealProdCLM.symm x) * U' (T (equivRealProdCLM.symm x)) *
    (scale C x : ℂ) * (unscale C'' (equivRealProdCLM (U (T (equivRealProdCLM.symm x)))) : ℂ)) * hσ

/-- A change that is the identity on the open strip acts by the identity. -/
theorem changeFields_eq_self (hQ : IsWeightChange C C Q Q') (he : EqOn Q id complexStrip)
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure C)) : changeFields hQ hA f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeFields hQ hA f, ae_mem_interior C] with x h₁ hx
  have hz := mem_interior_strip_iff.1 hx
  have hd : Q' (equivRealProdCLM.symm x) = 1 := (hQ.hasDerivAt _ hz).unique
    ((hasDerivAt_id _).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_complexStrip.mem_nhds hz) he))
  have hp : holoMap Q x = x := by
    rw [holoMap, he hz, id, ContinuousLinearEquiv.apply_symm_apply]
  rw [h₁, hp, changeFactor, hp, hd, (scale_spec C x).2.2]
  simp

/-- The term of order zero `B` read through the change, for the structure `A`. -/
def turnedTerm (T T' : ℂ → ℂ) (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (conjAction (A x) (T' (equivRealProdCLM.symm x))).comp (B (holoMap T x))

variable {k : ℝ} {hh : 1 / 5 ≤ k} {hh' : 1 / 5 ≤ dualHeight k}

/-- A field read at the turned points, both ways. -/
theorem turned_field_inverse (hAA' : ∀ x ∈ interior strip, A' (holoMap (turnStrip k) x) = A x)
    {y : ℝ × ℝ} (hy : y ∈ interior strip) : A (holoMap (turnBack k) y) = A' y := by
  have hz := mem_interior_strip_iff.1 hy
  have hx : holoMap (turnBack k) y ∈ interior strip := by
    rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_turnBack hz
  rw [← hAA' _ hx]
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, turnStrip_turnBack hz,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **The turn on the right-hand sides**, for the structures `A` and `A'` that correspond. -/
def turnFields (hk : 0 < k) (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (hsq : ∀ x ∈ interior strip, ∀ v, A x (A x v) = -v)
    (hsq' : ∀ x ∈ interior strip, ∀ v, A' x (A' x v) = -v)
    (hAA' : ∀ x ∈ interior strip, A' (holoMap (turnStrip k) x) = A x) :
    RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k :=
  ContinuousLinearEquiv.equivOfInverse (changeFields (isWeightChange_turnStrip hk) hA)
    (changeFields (isWeightChange_turnBack hk) hA')
    (fun f => by
      rw [changeFields_changeFields (isWeightChange_turnBack hk) (isWeightChange_turnStrip hk)
        (isWeightChange_id ({0, dualHeight k} : Finset ℝ))
        (fun z hz => (turnStrip_turnBack hz).symm) hA' hA hsq'
        (fun y hy => turned_field_inverse hAA' hy), changeFields_eq_self _ (fun _ _ => rfl)])
    fun f => by
      rw [changeFields_changeFields (isWeightChange_turnStrip hk) (isWeightChange_turnBack hk)
        (isWeightChange_id ({0, k} : Finset ℝ)) (fun z hz => (turnBack_turnStrip hz).symm) hA hA'
        hsq hAA', changeFields_eq_self _ (fun _ _ => rfl)]

/-- **The intertwining for a change.**  The operator of the fields on the second strip, carried
along, is that of the changed fields on the first. -/
theorem rectangleFieldMap_change {m : ℝ} {hm : 1 / 5 ≤ m}
    (hT : IsWeightChange ({0, k} : Finset ℝ) {0, m} T T')
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (hsq : ∀ x ∈ interior strip, ∀ v, A x (A x v) = -v)
    (hAA' : ∀ x ∈ interior strip, A' (holoMap T x) = A x)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB' : IsPuncturedTerm fun x => scale ({0, m} : Finset ℝ) x • B x)
    (hB : IsPuncturedTerm fun x => scale ({0, k} : Finset ℝ) x • turnedTerm T T' A B x)
    {ξ : RectangleW d hm} {ζ : RectangleW d hh}
    (hζ : (ζ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) =
      changeJets hT (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, m} : Finset ℝ)))) :
    rectangleFieldMap hh A (turnedTerm T T' A B) ζ =
      changeFields hT hA (rectangleFieldMap hm A' B ξ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_rectangleFieldMap hA hB ζ,
    coeFn_changeFields hT hA (rectangleFieldMap hm A' B ξ),
    coeFn_changeJets hT (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, m} : Finset ℝ))),
    hT.ae_comp (coeFn_rectangleFieldMap hA' hB' ξ),
    ae_mem_interior ({0, k} : Finset ℝ)] with x h₁ h₂ h₃ h₄ hx
  rw [h₁, h₂, h₄, hζ, h₃, hAA' x hx]
  have hσ : unscale ({0, m} : Finset ℝ) (holoMap T x) *
      scale ({0, m} : Finset ℝ) (holoMap T x) = 1 :=
    (mul_comm _ _).trans (scale_spec _ _).2.2
  simp only [turnedTerm, changeFactor, jetPull_apply, ContinuousLinearMap.comp_apply,
    conjAction_apply, one_mul, one_smul, zero_apply, zero_smul, add_zero, map_add, map_smul,
    map_neg, hsq x hx, Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero,
    zero_add, smul_sub, smul_smul, smul_neg, neg_smul]
  match_scalars <;>
    first
    | ring1
    | linear_combination
        (-scale ({0, k} : Finset ℝ) x * (T' (equivRealProdCLM.symm x)).re) * hσ
    | linear_combination
        (scale ({0, k} : Finset ℝ) x * (T' (equivRealProdCLM.symm x)).im) * hσ

/-- **The intertwining.**  The operator of the fields at the dual height, carried along, is that of
the turned fields at the height. -/
theorem rectangleFieldMap_turn (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (hsq : ∀ x ∈ interior strip, ∀ v, A x (A x v) = -v)
    (hsq' : ∀ x ∈ interior strip, ∀ v, A' x (A' x v) = -v)
    (hAA' : ∀ x ∈ interior strip, A' (holoMap (turnStrip k) x) = A x)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB' : IsPuncturedTerm fun x => scale ({0, dualHeight k} : Finset ℝ) x • B x)
    (hB : IsPuncturedTerm fun x =>
      scale ({0, k} : Finset ℝ) x • turnedTerm (turnStrip k) (turnDeriv k) A B x)
    (ξ : RectangleW d hh') :
    rectangleFieldMap hh A (turnedTerm (turnStrip k) (turnDeriv k) A B) (turnSections hh hh' ξ) =
      turnFields (pos_of_fifth_le hh) hA hA' hsq hsq' hAA' (rectangleFieldMap hh' A' B ξ) :=
  rectangleFieldMap_change _ hA hA' hsq hAA' hB' hB (coe_turnSections ξ)

end FloerTheory.RectangleSigns

end
