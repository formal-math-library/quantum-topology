/-
Degrees of closed curves on the boundary torus of a tube.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Torus.CircleCurve

/-!
# Degrees of closed curves on the boundary torus of a tube

## Main definitions and results

* `Knot.Tube.torusCoord`
* `Knot.Tube.coe_framingBase'`
* `Knot.Tube.representsLoop_framingLoop`
* `Knot.Tube.degree_snd_eq_of_nullhomotopic`
-/

open scoped Manifold unitInterval
open Set Metric

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The angular coordinates of the `i`-th boundary torus of a tube, as a map of the torus
`S¹ × S¹` into the complement of the `i`-th component: `(u, w) ↦ T i (arg u, w)`. -/
def torusCoord (T : Tube L) (i : Fin n) : C(Circle × Circle, ↥(Set.range (L i))ᶜ) where
  toFun x := ⟨T i (Complex.arg (x.1 : ℂ), (x.2 : ℂ)),
    T.apply_notMem_range i _ (Circle.coe_ne_zero x.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h' : Continuous fun x : Circle × Circle => (x.1, (x.2 : ℂ)) := by fun_prop
    have h := (T.continuous_apply_int_mul_arg i 1).comp h'
    simp only [Int.cast_one, one_mul] at h
    exact h

/-- The base point of the parallel and of the meridian is the point `T i (0, 1)`. -/
theorem coe_framingBase' (T : Tube L) (i : Fin n) : (T.framingBase i : M) = T i (0, 1) := rfl

open FundamentalGroup in
/-- On the boundary torus of a tube, a closed curve with degrees `p` along the component and `q`
around it is represented, in the fundamental group of the complement of the component, by the
loop `s ↦ T i (2πps, e^{2πiqs})`. -/
theorem representsLoop_framingLoop (T : Tube L) (i : Fin n) (γ : C(Circle, Circle × Circle)) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk
      (T.framingLoop i (T.coe_framingBase' i)
        (Circle.degree (ContinuousMap.fst.comp γ)) (Circle.degree (ContinuousMap.snd.comp γ)))))
      ((T.torusCoord i).comp γ) := by
  set p := Circle.degree (ContinuousMap.fst.comp γ)
  set q := Circle.degree (ContinuousMap.snd.comp γ)
  let sl : C(Circle, Circle × Circle) := ⟨fun z => (z ^ p, z ^ q), Torus.continuous_slopeMap p q⟩
  have hsl : sl.Homotopic γ := by
    have h1 : (⟨fun z : Circle => z ^ p, continuous_zpow p⟩ : C(Circle, Circle)).Homotopic
        (ContinuousMap.fst.comp γ) :=
      Circle.homotopic_of_degree_eq (Circle.degree_zpow p)
    have h2 : (⟨fun z : Circle => z ^ q, continuous_zpow q⟩ : C(Circle, Circle)).Homotopic
        (ContinuousMap.snd.comp γ) :=
      Circle.homotopic_of_degree_eq (Circle.degree_zpow q)
    exact h1.prodMk h2
  have hrep : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk
      (T.framingLoop i (T.coe_framingBase' i) p q))) ((T.torusCoord i).comp sl) := by
    refine representsLoop_fromPath _ _ fun t => ?_
    apply Subtype.ext
    rw [T.framingLoop_apply]
    show T i (Complex.arg (((Circle.exp (2 * Real.pi * t)) ^ p : Circle) : ℂ),
      (((Circle.exp (2 * Real.pi * t)) ^ q : Circle) : ℂ)) = _
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, T.apply_arg_exp, Circle.coe_exp]
    congr 2
    · ring
    · congr 1
      push_cast
      ring
  exact hrep.of_homotopic ((ContinuousMap.Homotopic.refl (T.torusCoord i)).comp hsl)

section Sphere

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- In the 3-sphere, let the tube `T` have framing number `a` on the `i`-th component.  If a
closed curve on the `i`-th boundary torus, read in the angular coordinates, is null-homotopic in
the complement of the component, then its degree around the component is `-a` times its degree
along the component. -/
theorem degree_snd_eq_of_nullhomotopic (T : Tube L) (i : Fin n) {a : ℤ} (ha : T.HasFraming i a)
    (γ : C(Circle, Circle × Circle)) (h : ((T.torusCoord i).comp γ).Nullhomotopic) :
    Circle.degree (ContinuousMap.snd.comp γ) =
      -(a * Circle.degree (ContinuousMap.fst.comp γ)) := by
  have hrep := T.representsLoop_framingLoop i γ
  have h1 := hrep.eq_one_iff_nullhomotopic.2 h
  rw [T.fromPath_framingLoop i (T.coe_framingBase' i) (T.parallelLoop i) (T.meridianLoop i)
    (fun _ => rfl) (fun _ => rfl)] at h1
  have h2 := congrArg Abelianization.of h1
  rw [map_mul, map_zpow, map_zpow, map_one] at h2
  change T.parallelHomology i ^ _ * T.meridianHomology i ^ _ = 1 at h2
  rw [ha, ← zpow_mul, ← zpow_add] at h2
  have h3 := T.meridianHomology_zpow_injective_sphere i (h2.trans (zpow_zero _).symm)
  linarith

end Sphere

end Knot.Tube
