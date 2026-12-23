import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Knot.ParametrizedBridge

/-!
# The two sets of knot types

`Canon.KnotType` is the set of oriented knots in `ℝ³`, given as closed curves `ℝ → ℝ³` of period
one, up to ambient isotopy.  `KnotType` is the set of smooth embeddings of the circle in `ℝ³` up
to reparametrization and isotopy through embeddings.  A curve `K` of period one is the map
`e^{2πit} ↦ K t` of the circle, and passing from one to the other identifies the two sets of
classes.

## Main definitions

* `Published.Links.KnotType.toParametrizedKnot`, `Published.Links.KnotType.ofParametrizedKnot`:
  a closed curve of period one as a map of the circle, and back.
* `Published.Links.KnotType.equiv`: the bijection between the two sets of knot types.

## Main statements

* `Published.Links.KnotType.knotType`: there is exactly one map between the two sets that sends
  the type of a closed curve to the type of its map of the circle, and it is a bijection.
* `Published.Links.KnotType.isIsotopic_iff`: two closed curves are ambient isotopic exactly when
  their maps of the circle are isotopic.
-/

noncomputable section

open Real Function
open scoped Manifold ContDiff

namespace Published.Links.KnotType

/-- The knot `K` of period one as a map of the unit circle: it sends `e^{2πit}` to `K t`. -/
def toParametrizedKnot (K : Canon.Knot) : ParametrizedKnot :=
  (Knot.Link.ofPeriodOne K.1
    (finCongr (K.2 : K.1.numComponents = 1).symm)).toParametrizedKnot

/-- The map of the circle of a knot of period one, at the point `e^{2πit}`. -/
@[simp] theorem toParametrizedKnot_exp (K : Canon.Knot) (t : ℝ) :
    toParametrizedKnot K (Circle.exp (2 * π * t)) = K.curve t := by
  rw [toParametrizedKnot, Knot.Link.toParametrizedKnot_exp, Knot.Link.ofPeriodOne_apply,
    inv_mul_cancel_left₀ (by positivity), Canon.Knot.curve_apply]

/-- The map `k` of the unit circle as a knot of period one: the parameter `t` goes to the image
of `e^{2πit}`. -/
def ofParametrizedKnot (k : ParametrizedKnot) : Canon.Knot :=
  k.toLink.toPeriodOneKnot

/-- The curve of period one of a map of the circle. -/
@[simp] theorem ofParametrizedKnot_curve (k : ParametrizedKnot) (t : ℝ) :
    (ofParametrizedKnot k).curve t = k (Circle.exp (2 * π * t)) := rfl

/-- Two maps of the circle that agree at all points `e^{2πit}` are equal. -/
theorem parametrizedKnot_ext {k k' : ParametrizedKnot}
    (h : ∀ t : ℝ, k (Circle.exp (2 * π * t)) = k' (Circle.exp (2 * π * t))) : k = k' :=
  DFunLike.ext _ _ fun z => by
    have := h (Complex.arg z / (2 * π))
    rwa [mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0), Circle.exp_arg] at this

/-- Passing from a map of the circle to a curve of period one and back gives the map. -/
@[simp] theorem toParametrizedKnot_ofParametrizedKnot (k : ParametrizedKnot) :
    toParametrizedKnot (ofParametrizedKnot k) = k :=
  parametrizedKnot_ext fun t => by rw [toParametrizedKnot_exp, ofParametrizedKnot_curve]

/-- Passing from a curve of period one to a map of the circle and back gives the same curve. -/
@[simp] theorem ofParametrizedKnot_toParametrizedKnot_curve (K : Canon.Knot) :
    (ofParametrizedKnot (toParametrizedKnot K)).curve = K.curve :=
  funext fun t => by rw [ofParametrizedKnot_curve, toParametrizedKnot_exp]

/-- Two maps of the circle have one type exactly when their curves of period one do. -/
theorem type_ofParametrizedKnot_eq_iff {k k' : ParametrizedKnot} :
    (ofParametrizedKnot k).type = (ofParametrizedKnot k').type ↔
      _root_.KnotType.mk k = _root_.KnotType.mk k' := by
  rw [ofParametrizedKnot, ofParametrizedKnot, Knot.Link.type_toPeriodOneKnot_eq_iff,
    ParametrizedKnot.toLink_isotopicB_iff, _root_.KnotType.mk_eq_mk_iff]

/-- Two curves of period one have one type exactly when their maps of the circle do. -/
theorem type_eq_iff {K K' : Canon.Knot} : K.type = K'.type ↔
    _root_.KnotType.mk (toParametrizedKnot K) = _root_.KnotType.mk (toParametrizedKnot K') := by
  rw [← type_ofParametrizedKnot_eq_iff,
    Canon.Knot.type_eq_of_curve_eq (ofParametrizedKnot_toParametrizedKnot_curve K),
    Canon.Knot.type_eq_of_curve_eq (ofParametrizedKnot_toParametrizedKnot_curve K')]

/-- Two knots of period one are ambient isotopic exactly when their maps of the circle are
isotopic through embeddings of the circle. -/
theorem isIsotopic_iff {K K' : Canon.Knot} :
    K.1.IsIsotopic K'.1 ↔ (toParametrizedKnot K).Isotopic (toParametrizedKnot K') := by
  rw [← Canon.Knot.type_eq_iff, type_eq_iff, _root_.KnotType.mk_eq_mk_iff]

/-- The bijection between the types of knots of period one and the types of maps of the circle.
The type of the curve `K` corresponds to the type of the map `e^{2πit} ↦ K t`. -/
def equiv : Canon.KnotType ≃ _root_.KnotType where
  toFun := Quotient.lift (fun K : Canon.Knot => _root_.KnotType.mk (toParametrizedKnot K))
    fun _ _ h => type_eq_iff.1 (Quotient.sound h)
  invFun := Quot.lift (Quot.lift (fun k => (ofParametrizedKnot k).type)
    fun _ _ h => type_ofParametrizedKnot_eq_iff.2 (congrArg (Quot.mk _) (Quot.sound h)))
    fun k k' => by
      induction k using Quot.ind
      induction k' using Quot.ind
      exact fun h => type_ofParametrizedKnot_eq_iff.2 (Quot.sound h)
  left_inv T := by
    induction T using Quotient.ind with
    | _ K => exact Canon.Knot.type_eq_of_curve_eq (ofParametrizedKnot_toParametrizedKnot_curve K)
  right_inv T := by
    obtain ⟨k, rfl⟩ := _root_.KnotType.mk_surjective T
    exact congrArg _root_.KnotType.mk (toParametrizedKnot_ofParametrizedKnot k)

/-- The bijection on the type of a curve of period one. -/
@[simp] theorem equiv_type (K : Canon.Knot) :
    equiv K.type = _root_.KnotType.mk (toParametrizedKnot K) := rfl

/-- The inverse bijection on the type of a map of the circle. -/
@[simp] theorem equiv_symm_mk (k : ParametrizedKnot) :
    equiv.symm (_root_.KnotType.mk k) = (ofParametrizedKnot k).type := rfl

/-- The bijection on the type of a knot given as a curve of period `2π`, run through in unit
time. -/
theorem equiv_type_toPeriodOneKnot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    equiv K.toPeriodOneKnot.type = K.knotType :=
  congrArg _root_.KnotType.mk (parametrizedKnot_ext fun t => by
    rw [toParametrizedKnot_exp, Knot.Link.toPeriodOneKnot_curve,
      Knot.Link.toParametrizedKnot_exp])

/-- **The two sets of knot types agree.**  There is exactly one map from `Canon.KnotType`, the
oriented knots of period one up to ambient isotopy, to `KnotType`, the maps of the circle up to
reparametrization and isotopy, that sends the type of a curve `K` to the type of the map `k` of
the circle with `k (e^{2πit}) = K t` for all `t`; and this map is a bijection. -/
theorem knotType : ∃ e : Canon.KnotType → _root_.KnotType, Bijective e ∧
    (∀ (K : Canon.Knot) (k : ParametrizedKnot),
      (∀ t, k (Circle.exp (2 * π * t)) = K.curve t) → e K.type = _root_.KnotType.mk k) ∧
    ∀ e' : Canon.KnotType → _root_.KnotType,
      (∀ (K : Canon.Knot) (k : ParametrizedKnot),
        (∀ t, k (Circle.exp (2 * π * t)) = K.curve t) → e' K.type = _root_.KnotType.mk k) →
      e' = e := by
  refine ⟨equiv, equiv.bijective, fun K k h => ?_, fun e' he' => funext fun T => ?_⟩
  · rw [equiv_type, parametrizedKnot_ext fun t => (toParametrizedKnot_exp K t).trans (h t).symm]
  · induction T using Quotient.ind with
    | _ K => exact he' K (toParametrizedKnot K) (toParametrizedKnot_exp K)

end Published.Links.KnotType
