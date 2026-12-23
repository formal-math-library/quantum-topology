/-
Turns of a logarithm along an isotopy of the torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homotopy.Lifting

/-!
# Isotopies of the torus without turns

A map from the torus to the circle that changes along an isotopy by full turns only can be made to
change by no turn: let the points move first along a closed curve on which the map has degree one.

## Main results

* `InstantonKnot.exists_homotopy_unturned`
-/

open Function
open scoped unitInterval

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S]

/-- **No turns.**  On the torus an isotopy can be changed so that the logarithm makes no turns. -/
theorem exists_homotopy_unturned (h : Circle × Circle ≃ₜ S) {v : C(S, Circle)} {φ f : C(S, S)}
    (H : φ.Homotopy f) (hH : ∀ t, Bijective fun p => H (t, p)) {V : C(I × S, ℝ)}
    (hV : ∀ x, v (H x) = v x.2 * Circle.exp (V x)) {k : ℤ}
    (hk : ∀ p, V (1, p) = k * (2 * Real.pi)) {d : ℝ → S} (hd : Continuous d) (hd1 : Periodic d 1)
    (hvd : PropertyP.HasDegree (fun x => (v x : ℂ)) d 1) :
    ∃ (H' : φ.Homotopy f) (V' : C(I × S, ℝ)), (∀ t, Bijective fun p => H' (t, p)) ∧
      (∀ x, v (H' x) = v x.2 * Circle.exp (V' x)) ∧ (∀ p, V' (0, p) = V (0, p)) ∧
        ∀ p, V' (1, p) = 0 := by
  have : ConnectedSpace S := h.surjective.connectedSpace h.continuous
  obtain ⟨θ, hθ, hθ1, hθd⟩ := hvd
  have hvd (t : ℝ) : v (d t) = Circle.exp (2 * Real.pi * θ t) := by
    ext
    simp [hθd]
  have hθk : θ (-k) = θ 0 - k := by
    have h1 : Periodic (fun t => θ t - t) 1 := fun t => by simp [hθ1]
    exact eq_sub_of_add_eq (by simpa using h1.int_mul (-k) 0)
  -- the motion of the points
  let Λ : C(I × S, S) :=
    ⟨fun x => h (h.symm x.2 * (h.symm (d (-k * x.1)) / h.symm (d 0))), by fun_prop⟩
  have hΛ (t : I) : Bijective fun p => Λ (t, p) :=
    h.bijective.comp ((Group.mulRight_bijective (h.symm (d (-k * t)) / h.symm (d 0))).comp
      h.symm.bijective)
  have hΛ0 (p : S) : Λ (0, p) = p := by simp [Λ]
  have hΛ1 (p : S) : Λ (1, p) = p := by
    have := hd1.int_mul (-k) 0
    simp_all [Λ]
  -- its logarithm
  let V₁ : C(I × S, ℝ) := Circle.isCoveringMap_exp.liftHomotopy
    ⟨fun x => v (Λ x) / v x.2, by fun_prop⟩ (.const S 0) fun p => by simp [hΛ0]
  have hV₁ (x : I × S) : Circle.exp (V₁ x) = v (Λ x) / v x.2 :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts _ _ _) x
  have hV0 (p : S) : V₁ (0, p) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero _ _ _ p
  have hV1 (p : S) : V₁ (1, p) = -(k * (2 * Real.pi)) := by
    have h1 : V₁ (1, p) = V₁ (1, d 0) := Circle.isCoveringMap_exp.const_of_comp
      (g := fun q => V₁ (1, q)) (by fun_prop) (fun a b => by simp [hV₁, hΛ1]) _ _
    have h2 := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t : I => V₁ (t, d 0))
      (g₂ := fun t : I => 2 * Real.pi * (θ (-k * t) - θ 0)) (by fun_prop) (by fun_prop)
      (funext fun t => by simp [hV₁, Λ, hvd, mul_sub, Circle.exp_sub]) 0 (by simp [hV0])
    have h3 := congrFun h2 1
    simp only [Set.Icc.coe_one, mul_one, hθk] at h3
    rw [h1, h3]
    ring
  refine ⟨⟨H.toContinuousMap.comp (ContinuousMap.fst.prodMk Λ), fun p => ?_, fun p => ?_⟩,
    V.comp (ContinuousMap.fst.prodMk Λ) + V₁, fun t => (hH t).comp (hΛ t), fun x => ?_,
    fun p => ?_, fun p => ?_⟩
  · simp [hΛ0]
  · simp [hΛ1]
  · refine (hV (x.1, Λ x)).trans ?_
    rw [ContinuousMap.add_apply, Circle.exp_add, hV₁, mul_left_comm, mul_div_cancel, mul_comm]
    rfl
  · simp [hΛ0, hV0]
  · simp [hΛ1, hV1, hk]

end FurtherProofs.InstantonKnot

end
