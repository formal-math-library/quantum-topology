/-
The knot in `ℝ³` drawn by a plane diagram with one component, and its knot type.
-/
import Canon.Topology.Knot.ConnectedSum
import Canon.Topology.Knot.Concordance.Basic
import Canon.Lemmas.Knot.CircleMapAmbient
import Canon.Lemmas.Knot.ParametrizedBridge

/-!
# Knot types and classes of knot diagrams

The library has two carriers for knots up to isotopy.  `KnotType` is the set of isotopy classes of
oriented knots in `ℝ³`, where an isotopy is a smooth family of knots.  `Khovanov.KnotClass` is the
set of classes of plane diagrams with one component, which are knots in `(ℝ × ℝ) × ℝ` in general
position for the projection to the plane, under the isotopies of the ambient space by
homeomorphisms.

This file links the two.  A component of a plane diagram, read in `ℝ³` and run with period `2π`,
is a knot, and two diagrams with one component whose knots have the same knot type are isotopic:
a smooth isotopy of knots extends to a smooth isotopy of `ℝ³`, which is one of the isotopies that
define the classes of diagrams.

## Main definitions and results

* `Khovanov.PlaneDiagram.spaceCurve`: a component of a plane diagram as a curve in `ℝ³` of period
  `2π`; it is smooth, its velocity vanishes nowhere and it is injective modulo the period.
* `Khovanov.PlaneDiagram.isotopicIn_univ_of_knotType_eq`: diagrams with one component whose knots
  have the same knot type are isotopic.
-/

open scoped Manifold ContDiff

namespace Khovanov

namespace PlaneDiagram

/-- The point of `ℝ³` with the coordinates of a point `((x, y), z)` of the plane and a height. -/
noncomputable def spacePoint : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.1, p.1.2, p.2]
      invFun := fun x => ((x 0, x 1), x 2)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

/-- The point `spacePoint ((x, y), z)` has the coordinates `x`, `y`, `z`. -/
theorem spacePoint_apply (p : (ℝ × ℝ) × ℝ) : spacePoint p = !₂[p.1.1, p.1.2, p.2] := rfl

variable (D : PlaneDiagram)

/-- The `i`-th component of a plane diagram as a curve in `ℝ³` of period `2π`. -/
noncomputable def spaceCurve (i : Fin D.n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (D.toFun i (t / (2 * Real.pi)))

/-- At `2 * π * s` the space curve of the component `i` is `spacePoint (D.toFun i s)`. -/
theorem spaceCurve_two_pi_mul (i : Fin D.n) (s : ℝ) :
    D.spaceCurve i (2 * Real.pi * s) = spacePoint (D.toFun i s) := by
  rw [spaceCurve, mul_div_cancel_left₀ _ (by positivity)]

/-- The space curve of a component of a plane diagram is smooth. -/
theorem contDiff_spaceCurve (i : Fin D.n) : ContDiff ℝ ∞ (D.spaceCurve i) :=
  spacePoint.contDiff.comp ((D.smooth i).comp (contDiff_id.div_const _))

/-- The space curve of a component of a plane diagram has the period `2 * π`. -/
theorem periodic_spaceCurve (i : Fin D.n) : Function.Periodic (D.spaceCurve i) (2 * Real.pi) := by
  intro t
  have h : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
    field_simp
  rw [spaceCurve, spaceCurve, h, D.periodic i]

/-- The velocity of a component of a plane diagram vanishes nowhere, since that of its projection
to the plane does not. -/
theorem deriv_toFun_ne_zero (i : Fin D.n) (s : ℝ) : deriv (D.toFun i) s ≠ 0 := by
  intro h0
  apply D.deriv_ne_zero i s
  have hd : HasDerivAt (D.toFun i) (deriv (D.toFun i) s) s :=
    ((D.smooth i).differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun t => (D.toFun i t).1) (deriv (D.toFun i) s).1 s :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s hd
  rw [h1.deriv, h0]
  rfl

/-- The derivative of the space curve of a component of a plane diagram never vanishes. -/
theorem deriv_spaceCurve_ne_zero (i : Fin D.n) (t : ℝ) : deriv (D.spaceCurve i) t ≠ 0 := by
  have hd : HasDerivAt (D.toFun i) (deriv (D.toFun i) (t / (2 * Real.pi))) (t / (2 * Real.pi)) :=
    ((D.smooth i).differentiable (by simp) _).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
    (hasDerivAt_id t).div_const _
  have h2 : HasDerivAt (D.spaceCurve i)
      (spacePoint ((1 / (2 * Real.pi)) • deriv (D.toFun i) (t / (2 * Real.pi)))) t :=
    spacePoint.hasFDerivAt.comp_hasDerivAt t (hd.scomp t h1)
  rw [h2.deriv]
  intro h0
  have h3 := spacePoint.injective (h0.trans (map_zero spacePoint).symm)
  rcases smul_eq_zero.1 h3 with h | h
  · exact absurd h (by positivity)
  · exact D.deriv_toFun_ne_zero i _ h

/-- Two parameters with the same point on the space curve of a component differ by an integer
multiple of `2 * π`. -/
theorem spaceCurve_injective (i : Fin D.n) (s t : ℝ) (h : D.spaceCurve i s = D.spaceCurve i t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨-, k, hk⟩ := D.eq i i _ _ (spacePoint.injective h)
  refine ⟨-k, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp at hk
  linarith

variable {D} {D' : PlaneDiagram}

/-- **Knot types determine the classes of knot diagrams.**  Let `K` and `K'` be the knots in `ℝ³`
that two plane diagrams with one component draw: `K` runs once along the component of `D` while
the parameter runs from `0` to `2π`, and so does `K'` along that of `D'`.  If `K` and `K'` have
the same knot type, the diagrams are isotopic: an isotopy of `ℝ³` by homeomorphisms carries the
first to the second, with the parametrizations. -/
theorem isotopicIn_univ_of_knotType_eq
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : D.n = 1) (h' : D'.n = 1) (i : Fin D.n) (j : Fin D'.n)
    (hK : ∀ s, K 0 (2 * Real.pi * s) = spacePoint (D.toFun i s))
    (hK' : ∀ s, K' 0 (2 * Real.pi * s) = spacePoint (D'.toFun j s))
    (e : K.knotType = K'.knotType) : D.IsotopicIn Set.univ D' := by
  obtain ⟨ψ, ⟨hψ, hψ0⟩, hfg⟩ :=
    (KnotType.mk_eq_mk_iff.trans ParametrizedKnot.ambientIsotopic_iff_isotopic.symm).1 e
  have : Subsingleton (Fin D.n) := by rw [h]; infer_instance
  have : Subsingleton (Fin D'.n) := by rw [h']; infer_instance
  refine ⟨fun t => (spacePoint.toHomeomorph.trans (ψ t).toHomeomorph).trans
    spacePoint.symm.toHomeomorph, ?_, ?_, fun t y hy => ?_, finCongr (h.trans h'.symm),
    fun i' => ⟨Homeomorph.refl ℝ, strictMono_id, fun s => rfl, fun s => ?_⟩⟩
  · have hc : Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) =>
        ψ (p.1 : ℝ) (spacePoint p.2) :=
      hψ.continuousOn.comp_continuous (f := fun p : unitInterval × ((ℝ × ℝ) × ℝ) =>
        ((p.1 : ℝ), spacePoint p.2)) (by fun_prop) fun p => ⟨p.1.2, Set.mem_univ _⟩
    exact spacePoint.symm.continuous.comp hc
  · ext y : 1
    show spacePoint.symm (ψ 0 (spacePoint y)) = y
    rw [hψ0]
    exact spacePoint.symm_apply_apply y
  · rw [interior_univ] at hy
    exact absurd (Set.mem_univ _) hy
  · show spacePoint.symm (ψ 1 (spacePoint (D.toFun i' s))) = D'.toFun _ s
    have e1 : ψ 1 (K 0 (Complex.arg (Circle.exp (2 * Real.pi * s)))) =
        K' 0 (Complex.arg (Circle.exp (2 * Real.pi * s))) := hfg (Circle.exp (2 * Real.pi * s))
    rw [Knot.apply_arg_exp (K.periodic 0), Knot.apply_arg_exp (K'.periodic 0), hK, hK'] at e1
    rw [Subsingleton.elim i' i, e1, spacePoint.symm_apply_apply]
    exact congrArg (fun k => D'.toFun k s) (Subsingleton.elim _ _)

end PlaneDiagram

end Khovanov
