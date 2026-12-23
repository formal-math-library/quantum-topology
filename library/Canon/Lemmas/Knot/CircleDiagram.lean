/-
Knot diagrams given as maps of the circle, as plane diagrams with one component.
-/
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Knot.CrossingNumber
import Canon.Topology.Knot.Diagram.Basic

/-!
# Knot diagrams as plane diagrams

A `KnotDiagram` is a map of the unit circle into `ℝ × ℝ` with a set of over-strand points; a
`Diagram.PlaneDiagram 1` is a `2π`-periodic curve in the Euclidean plane.  They are the same
thing, and they are diagrams of the same knots.

## Main results

* `KnotDiagram.toPlane`, `KnotDiagram.ofPlane`: the two passages.
* `KnotDiagram.crossingNumber_toPlane`, `KnotDiagram.encard_over_ofPlane`: the over-strand points
  are as many as the crossings.
* `KnotType.iInf_encard_over`: the least number of over-strand points of a diagram of a knot is
  the crossing number of its periodic curve.
-/

open Diagram Set
open scoped Manifold ContDiff

noncomputable section

/-- Two parameters are the same point of the circle exactly when they have the same point `e^{it}`
of the unit circle. -/
theorem Diagram.sameParam_iff_circle_exp_eq {i j : Fin 1} {s t : ℝ} :
    SameParam i j s t ↔ Circle.exp s = Circle.exp t := by
  rw [Circle.exp_eq_exp]
  exact ⟨fun ⟨_, m, hm⟩ => ⟨m, by linarith⟩, fun ⟨m, hm⟩ => ⟨Subsingleton.elim _ _, m, by linarith⟩⟩

namespace KnotDiagram

/-- The plane `ℝ × ℝ` as the Euclidean plane. -/
def planeEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- The coordinates of a point of the plane. -/
theorem planeEquiv_apply (p : ℝ × ℝ) : planeEquiv p = !₂[p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

/-- The velocity of a plane curve in the two models of the plane. -/
theorem deriv_planeEquiv_comp {f : ℝ → ℝ × ℝ} {t : ℝ} (h : DifferentiableAt ℝ f t) :
    deriv (fun t => planeEquiv (f t)) t = planeEquiv (deriv f t) :=
  (planeEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

/-- The velocity of a plane curve in the two models of the plane. -/
theorem deriv_planeEquiv_symm_comp {f : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : DifferentiableAt ℝ f t) :
    deriv (fun t => planeEquiv.symm (f t)) t = planeEquiv.symm (deriv f t) :=
  (planeEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

/-- Vectors of the plane are independent exactly when their determinant is not zero. -/
theorem linearIndependent_planeEquiv_iff {u v : ℝ × ℝ} :
    LinearIndependent ℝ ![planeEquiv u, planeEquiv v] ↔ u.1 * v.2 - u.2 * v.1 ≠ 0 := by
  constructor
  · intro h
    simpa [planeDet, planeEquiv_apply] using planeDet_ne_zero_of_linearIndependent h
  · intro h
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hab
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hab
    simp only [planeEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    refine ⟨(mul_eq_zero.1 (?_ : a * (u.1 * v.2 - u.2 * v.1) = 0)).resolve_right h,
      (mul_eq_zero.1 (?_ : b * (u.1 * v.2 - u.2 * v.1) = 0)).resolve_right h⟩
    · linear_combination v.2 * h0 - v.1 * h1
    · linear_combination u.1 * h1 - u.2 * h0

variable (D : KnotDiagram)

/-- The plane diagram with one component of a knot diagram. -/
def toPlane : PlaneDiagram 1 where
  toFun _ t := planeEquiv (D.toFun (Circle.exp t))
  contDiff' _ := planeEquiv.contDiff.comp D.contDiff'
  periodic' _ t := congrArg (fun z => planeEquiv (D.toFun z)) (Circle.periodic_exp t)
  deriv_ne_zero' _ t := by
    rw [deriv_planeEquiv_comp (D.contDiff'.differentiable (by simp) t)]
    exact (map_ne_zero_iff _ planeEquiv.injective).2 (D.deriv_ne_zero' t)
  transversal' _ _ s t h hne := by
    rw [deriv_planeEquiv_comp (D.contDiff'.differentiable (by simp) s),
      deriv_planeEquiv_comp (D.contDiff'.differentiable (by simp) t),
      linearIndependent_planeEquiv_iff]
    exact D.transversal' s t (sameParam_iff_circle_exp_eq.not.1 hne) (planeEquiv.injective h)
  no_triple' _ _ _ s t u h h' := by
    simp only [sameParam_iff_circle_exp_eq]
    have e := planeEquiv.injective h
    rcases D.double' _ _ _ e (e.trans (planeEquiv.injective h')) with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  IsOver _ t := Circle.exp t ∈ D.over
  isOver_periodic' _ t := by rw [Circle.periodic_exp t]
  isOver_crossing' _ s hs := by
    obtain ⟨w, hw, h⟩ := D.over_subset' _ hs
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact ⟨0, t, congrArg planeEquiv h.symm, sameParam_iff_circle_exp_eq.not.2 hw.symm⟩
  isOver_xor' _ _ s t h hne :=
    D.over_iff' _ _ (sameParam_iff_circle_exp_eq.not.1 hne) (planeEquiv.injective h)

/-- The curve of the plane diagram of a knot diagram. -/
theorem toPlane_apply (i : Fin 1) (t : ℝ) : D.toPlane i t = planeEquiv (D.toFun (Circle.exp t)) :=
  rfl

/-- The overcrossings of the plane diagram of a knot diagram. -/
theorem isOver_toPlane_iff (i : Fin 1) (t : ℝ) : D.toPlane.IsOver i t ↔ Circle.exp t ∈ D.over :=
  Iff.rfl

/-- The crossings are the images of the over-strand points. -/
theorem crossings_toPlane : D.toPlane.crossings = (fun z => planeEquiv (D.toFun z)) '' D.over := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, j, s, t, h, -, -, ho, -⟩ := D.toPlane.exists_over_of_mem_crossings hp
    exact ⟨Circle.exp s, ho, h⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨j, t, h, hne⟩ := D.toPlane.isOver_crossing (i := 0) (s := s) hz
    exact ⟨0, j, s, t, rfl, h.symm, hne⟩

/-- Two over-strand points do not lie over one crossing. -/
theorem injOn_over : InjOn (fun z => planeEquiv (D.toFun z)) D.over := fun z hz w hw h =>
  by_contra fun hne => (D.over_iff' z w hne (planeEquiv.injective h)).1 hz hw

/-- A knot diagram has as many over-strand points as crossings. -/
theorem crossingNumber_toPlane : (D.toPlane.crossingNumber : ℕ∞) = D.over.encard := by
  rw [PlaneDiagram.crossingNumber, D.toPlane.finite_crossings.cast_ncard_eq, crossings_toPlane,
    D.injOn_over.encard_image]

/-- A knot diagram of a knot is a plane diagram of its periodic curve. -/
theorem IsDiagramOf.toPlane {D : KnotDiagram} {f : ParametrizedKnot}
    (h : D.IsDiagramOf (KnotType.mk f)) : D.toPlane.IsDiagramOf f.toLink := by
  obtain ⟨k, hk, hD, hover⟩ := h
  refine ⟨k.toLink, (ParametrizedKnot.toLink_isotopicB_iff.2 (KnotType.mk_eq_mk_iff.1 hk)).symm,
    fun i t => ?_, fun i j s t e hne => ?_⟩
  · rw [toPlane_apply, planeEquiv_apply, ← hD]
    rfl
  · have e' := planeEquiv.injective e
    have hne' := sameParam_iff_circle_exp_eq.not.1 hne
    refine ⟨fun ho => hover _ ho _ (Ne.symm hne') e'.symm, fun hlt => ?_⟩
    by_contra ho
    have ho' : Circle.exp t ∈ D.over := by
      by_contra h
      exact ho ((D.over_iff' _ _ hne' e').2 h)
    exact lt_asymm hlt (hover _ ho' _ hne' e')

/-- The curve of a plane diagram at the angle of the point `e^{it}`. -/
theorem apply_arg_exp (P : PlaneDiagram 1) (t : ℝ) :
    P 0 (Complex.arg (Circle.exp t : ℂ)) = P 0 t :=
  P.apply_eq_of_sameParam (sameParam_iff_circle_exp_eq.2 (Circle.exp_arg _))

/-- The knot diagram of a plane diagram with one component. -/
def ofPlane (P : PlaneDiagram 1) : KnotDiagram where
  toFun z := planeEquiv.symm (P 0 (Complex.arg (z : ℂ)))
  contDiff' := by
    simp only [apply_arg_exp]
    exact planeEquiv.symm.contDiff.comp (P.contDiff 0)
  deriv_ne_zero' t := by
    simp only [apply_arg_exp]
    rw [deriv_planeEquiv_symm_comp ((P.contDiff 0).differentiable (by simp) t)]
    exact (map_ne_zero_iff _ planeEquiv.symm.injective).2 (P.deriv_ne_zero 0 t)
  double' z w v h h' := by
    have e := planeEquiv.symm.injective h
    have key := P.no_triple e (e.symm.trans (planeEquiv.symm.injective h'))
    simp only [sameParam_iff_circle_exp_eq, Circle.exp_arg] at key
    tauto
  transversal' s t hne h := by
    simp only [apply_arg_exp] at h ⊢
    rw [deriv_planeEquiv_symm_comp ((P.contDiff 0).differentiable (by simp) s),
      deriv_planeEquiv_symm_comp ((P.contDiff 0).differentiable (by simp) t),
      ← linearIndependent_planeEquiv_iff, planeEquiv.apply_symm_apply, planeEquiv.apply_symm_apply]
    exact P.transversal (planeEquiv.symm.injective h) (sameParam_iff_circle_exp_eq.not.2 hne)
  over := {z | P.IsOver 0 (Complex.arg (z : ℂ))}
  over_iff' z w hne h := P.isOver_xor (planeEquiv.symm.injective h) (by
    rwa [sameParam_iff_circle_exp_eq, Circle.exp_arg, Circle.exp_arg])
  over_subset' z hz := by
    obtain ⟨j, t, h, hne⟩ := P.isOver_crossing hz
    obtain rfl := Subsingleton.elim 0 j
    refine ⟨Circle.exp t, fun e => hne ?_, ?_⟩
    · rw [sameParam_iff_circle_exp_eq, Circle.exp_arg, e]
    · rw [apply_arg_exp, h]

/-- Passing from a plane diagram to a knot diagram and back gives the plane diagram. -/
theorem toPlane_ofPlane (P : PlaneDiagram 1) : (ofPlane P).toPlane = P := by
  refine PlaneDiagram.ext (fun i t => ?_) fun i t => ?_ <;> obtain rfl := Subsingleton.elim 0 i
  · rw [toPlane_apply, ofPlane, planeEquiv.apply_symm_apply, apply_arg_exp]
  · exact P.over_iff_of_sameParam (sameParam_iff_circle_exp_eq.2 (Circle.exp_arg _))

/-- The knot diagram of a plane diagram has as many over-strand points as crossings. -/
theorem encard_over_ofPlane (P : PlaneDiagram 1) :
    (ofPlane P).over.encard = P.crossingNumber := by
  rw [← crossingNumber_toPlane, toPlane_ofPlane]

/-- A plane diagram of the periodic curve of a knot is a knot diagram of the knot. -/
theorem isDiagramOf_ofPlane {P : PlaneDiagram 1} {f : ParametrizedKnot}
    (h : P.IsDiagramOf f.toLink) : (ofPlane P).IsDiagramOf (KnotType.mk f) := by
  obtain ⟨L, hL, hP, hover⟩ := h
  refine ⟨L.toParametrizedKnot, ?_, fun z => ?_, fun z hz w hne h => ?_⟩
  · rw [← Knot.Link.knotType_toLink f]
    exact (Knot.Link.knotType_eq_iff.2 hL).symm
  · refine planeEquiv.injective ?_
    rw [ofPlane, planeEquiv.apply_symm_apply, hP, planeEquiv_apply]
    rfl
  · exact (hover 0 0 _ _ (planeEquiv.symm.injective h).symm (by
      rw [sameParam_iff_circle_exp_eq, Circle.exp_arg, Circle.exp_arg]
      exact Ne.symm hne)).1 hz

end KnotDiagram

/-- **The crossing number of a knot** is the least number of over-strand points of its knot
diagrams. -/
theorem KnotType.iInf_encard_over (f : ParametrizedKnot) :
    (⨅ (D : KnotDiagram) (_ : D.IsDiagramOf (mk f)), D.over.encard) =
      Knot.crossingNumber f.toLink := by
  refine le_antisymm ?_ (le_iInf₂ fun D hD => ?_)
  · obtain ⟨P, hP, hc⟩ := Nat.sInf_mem f.toLink.nonempty_setOf_crossingNumber
    refine iInf₂_le_of_le (KnotDiagram.ofPlane P) (KnotDiagram.isDiagramOf_ofPlane hP) ?_
    rw [KnotDiagram.encard_over_ofPlane, hc]
    rfl
  · rw [← D.crossingNumber_toPlane]
    exact Nat.cast_le.2 (Nat.sInf_le ⟨D.toPlane, hD.toPlane, rfl⟩)

end
