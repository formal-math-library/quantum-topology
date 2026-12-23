/-
The sections and the operators of a rectangle under the double turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Fields

/-!
# The double turn between the Banach spaces

The double turn of a height is an involution of its strip that is smooth on the half plane off the
punctures, so it acts by isomorphisms on the sections and on the right-hand sides of that height,
and it intertwines the operators.

## Main definitions

* `FloerTheory.RectangleSigns.doubleSections`: the isomorphism on the sections.
* `FloerTheory.RectangleSigns.doubleFields`: the isomorphism on the right-hand sides.

## Main results

* `FloerTheory.RectangleSigns.rep_doubleSections`: the values of a section turned twice.
* `FloerTheory.RectangleSigns.rectangleFieldMap_doubleTurn`: **the intertwining**.
-/

open Complex Set MeasureTheory Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Real ENNReal NNReal Topology ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {H : ℝ}

/-- **The double turn carries sections to sections.** -/
theorem changeJets_doubleTurn_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {R : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hH : 0 < H)
    (hC : IsSpaced ({0, H} : Finset ℝ))
    {ξ : Lp (V × V × V) p (puncturedMeasure ({0, H} : Finset ℝ))}
    (hξ : ξ ∈ puncturedSpace R hC p) :
    changeJets (isWeightChange_doubleTurn hH) ξ ∈ puncturedSpace R hC p := by
  refine changeJets_mem _ (isStripAut_doubleTurn hH) (continuousOn_holoMap_doubleTurn hH)
    (mapsTo_doubleTurn_puncturedStrip hH) (fun _ => doubleTurn_edge H) hC hC
    (Γ := fun w => (Real.exp (-(π * H)) : ℂ) * (w - 1) / (w - (Real.exp (-(π * H)) : ℂ)))
    (fun w _ hw => ?_) (fun z hz => cornerExp_zero_doubleTurn hH hz) hξ
  simp only [div_eq_mul_inv]
  refine (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul
    ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 fun e => hw H (by simp) ?_))
  rw [show w = (Real.exp (-(π * H)) : ℂ) from e, ← ofReal_mul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, ofReal_one]

/-- Two double turns are the identity on the jets. -/
theorem changeJets_doubleTurn_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hH : 0 < H)
    (η : Lp (V × V × V) p (puncturedMeasure ({0, H} : Finset ℝ))) :
    changeJets (isWeightChange_doubleTurn hH) (changeJets (isWeightChange_doubleTurn hH) η) =
      η := by
  rw [changeJets_changeJets (isWeightChange_doubleTurn hH) (isWeightChange_doubleTurn hH)
    (isWeightChange_id ({0, H} : Finset ℝ)) (fun z hz => (doubleTurn_doubleTurn hH hz).symm),
    changeJets_eq_self _ (fun _ _ => rfl)]

variable {d : ℕ} {hh : 1 / 5 ≤ H}

/-- The double turn as a map of sections. -/
def doubleMapSections (hh : 1 / 5 ≤ H) : RectangleW d hh →L[ℝ] RectangleW d hh :=
  ((changeJets (isWeightChange_doubleTurn (pos_of_fifth_le hh))).comp
    (puncturedSpace (CR.realSubspace d) (isSpaced_pair hh) 4).subtypeL).codRestrict _ fun ξ =>
      changeJets_doubleTurn_mem (pos_of_fifth_le hh) (isSpaced_pair hh) ξ.2

/-- **The double turn on the sections.** -/
def doubleSections (hh : 1 / 5 ≤ H) : RectangleW d hh ≃L[ℝ] RectangleW d hh :=
  ContinuousLinearEquiv.equivOfInverse (doubleMapSections hh) (doubleMapSections hh)
    (fun ξ => Subtype.ext (changeJets_doubleTurn_inverse (pos_of_fifth_le hh) ξ.1))
    fun ξ => Subtype.ext (changeJets_doubleTurn_inverse (pos_of_fifth_le hh) ξ.1)

/-- Its jets. -/
theorem coe_doubleSections (ξ : RectangleW d hh) :
    (doubleSections hh ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))) =
      changeJets (isWeightChange_doubleTurn (pos_of_fifth_le hh))
        (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))) :=
  rfl

/-- **The values of a section turned twice** are those at the doubly turned points. -/
theorem rep_doubleSections (ξ : RectangleW d hh) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip ({0, H} : Finset ℝ)) :
    rep (doubleSections hh ξ) x = rep ξ (holoMap (doubleTurn H) x) :=
  rep_of_changeJets (isWeightChange_doubleTurn (pos_of_fifth_le hh))
    (continuousOn_holoMap_doubleTurn (pos_of_fifth_le hh))
    (mapsTo_doubleTurn_puncturedStrip (pos_of_fifth_le hh)) (coe_doubleSections ξ) hx

variable {A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A field read at the doubly turned points, both ways. -/
theorem doubleTurned_field_inverse (hH : 0 < H)
    (hAA' : ∀ x ∈ interior strip, A' (holoMap (doubleTurn H) x) = A x)
    {y : ℝ × ℝ} (hy : y ∈ interior strip) : A (holoMap (doubleTurn H) y) = A' y := by
  have hz := mem_interior_strip_iff.1 hy
  have hx : holoMap (doubleTurn H) y ∈ interior strip := by
    rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_doubleTurn hz
  rw [← hAA' _ hx]
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, doubleTurn_doubleTurn hH hz,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **The double turn on the right-hand sides**, for the structures `A` and `A'` that correspond. -/
def doubleFields (hH : 0 < H) (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (hsq : ∀ x ∈ interior strip, ∀ v, A x (A x v) = -v)
    (hsq' : ∀ x ∈ interior strip, ∀ v, A' x (A' x v) = -v)
    (hAA' : ∀ x ∈ interior strip, A' (holoMap (doubleTurn H) x) = A x) :
    RectangleE d H ≃L[ℝ] RectangleE d H :=
  ContinuousLinearEquiv.equivOfInverse (changeFields (isWeightChange_doubleTurn hH) hA)
    (changeFields (isWeightChange_doubleTurn hH) hA')
    (fun f => by
      rw [changeFields_changeFields (isWeightChange_doubleTurn hH) (isWeightChange_doubleTurn hH)
        (isWeightChange_id ({0, H} : Finset ℝ))
        (fun z hz => (doubleTurn_doubleTurn hH hz).symm) hA' hA hsq'
        (fun y hy => doubleTurned_field_inverse hH hAA' hy),
        changeFields_eq_self _ (fun _ _ => rfl)])
    fun f => by
      rw [changeFields_changeFields (isWeightChange_doubleTurn hH) (isWeightChange_doubleTurn hH)
        (isWeightChange_id ({0, H} : Finset ℝ)) (fun z hz => (doubleTurn_doubleTurn hH hz).symm)
        hA hA' hsq hAA', changeFields_eq_self _ (fun _ _ => rfl)]

/-- Its values. -/
theorem coeFn_doubleFields (hH : 0 < H) (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (hsq : ∀ x ∈ interior strip, ∀ v, A x (A x v) = -v)
    (hsq' : ∀ x ∈ interior strip, ∀ v, A' x (A' x v) = -v)
    (hAA' : ∀ x ∈ interior strip, A' (holoMap (doubleTurn H) x) = A x) (f : RectangleE d H) :
    doubleFields hH hA hA' hsq hsq' hAA' f =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x =>
      conjAction (A x) (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) x)
        (f (holoMap (doubleTurn H) x)) :=
  coeFn_changeFields (isWeightChange_doubleTurn hH) hA f

/-- **The intertwining.**  The operator of the fields, carried along by the double turn, is that of
the fields turned twice. -/
theorem rectangleFieldMap_doubleTurn (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (hsq : ∀ x ∈ interior strip, ∀ v, A x (A x v) = -v)
    (hsq' : ∀ x ∈ interior strip, ∀ v, A' x (A' x v) = -v)
    (hAA' : ∀ x ∈ interior strip, A' (holoMap (doubleTurn H) x) = A x)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB' : IsPuncturedTerm fun x => scale ({0, H} : Finset ℝ) x • B x)
    (hB : IsPuncturedTerm fun x =>
      scale ({0, H} : Finset ℝ) x • turnedTerm (doubleTurn H) (doubleDeriv H) A B x)
    (ξ : RectangleW d hh) :
    rectangleFieldMap hh A (turnedTerm (doubleTurn H) (doubleDeriv H) A B)
        (doubleSections hh ξ) =
      doubleFields (pos_of_fifth_le hh) hA hA' hsq hsq' hAA' (rectangleFieldMap hh A' B ξ) :=
  rectangleFieldMap_change _ hA hA' hsq hAA' hB' hB (coe_doubleSections ξ)

end FloerTheory.RectangleSigns

end
