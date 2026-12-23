/-
The graph of a smooth closed curve, a knot in the product of a manifold and the circle.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The graph of a closed curve

For a smooth closed curve `c : S¹ → S` in a manifold `S`, the map `t ↦ (c (e^{it}), e^{it})` is a
knot of the product `S × S¹`: it is smooth, of period `2π`, its velocity has a nowhere vanishing
component along the circle, and two parameters have the same image only if they differ by a
multiple of `2π`.

## Main definitions

* `Knot.graphKnot c hc`: the graph of the smooth closed curve `c`, a knot of `S × S¹`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {S : Type*} [TopologicalSpace S] [ChartedSpace G S]

/-- A curve `t ↦ (f t, e^{it})` in the product of a manifold and the circle, with `f` smooth, has
nowhere vanishing differential. -/
theorem mfderiv_prodMk_circleExp_ne_zero {f : ℝ → S} (hf : ContMDiff 𝓘(ℝ, ℝ) J ∞ f) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (J.prod (𝓡 1)) (fun s : ℝ => (f s, Circle.exp s)) t ≠ 0 := by
  intro h0
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (J.prod (𝓡 1)) ∞ (fun s : ℝ => (f s, Circle.exp s)) :=
    hf.prodMk contMDiff_circleExp
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (J.prod (𝓡 1)) (fun s : ℝ => (f s, Circle.exp s)) t :=
    hsm.mdifferentiableAt (by simp)
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Prod.snd ∘ fun s : ℝ => (f s, Circle.exp s)) t =
      (mfderiv (J.prod (𝓡 1)) (𝓡 1) Prod.snd (f t, Circle.exp t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (J.prod (𝓡 1)) (fun s : ℝ => (f s, Circle.exp s)) t) :=
    mfderiv_comp t mdifferentiableAt_snd hd
  have h3 : (Prod.snd ∘ fun s : ℝ => (f s, Circle.exp s) : ℝ → Circle) = Circle.exp := rfl
  rw [h3, h0] at h2
  apply Manifold.mfderiv_circleExp_ne_zero t
  rw [h2]
  exact ContinuousLinearMap.comp_zero _

/-- The graph of a smooth closed curve `c` in a manifold `S`: the knot `t ↦ (c (e^{it}), e^{it})`
of the product `S × S¹`. -/
noncomputable def graphKnot [IsManifold J ∞ S] [T2Space S] (c : C(Circle, S))
    (hc : ContMDiff (𝓡 1) J ∞ c) :
    Link (J.prod (𝓡 1)) (S × Circle) 1 where
  toFun _ t := (c (Circle.exp t), Circle.exp t)
  contMDiff' _ := (hc.comp contMDiff_circleExp).prodMk contMDiff_circleExp
  periodic' _ t := by
    show (c (Circle.exp (t + 2 * Real.pi)), Circle.exp (t + 2 * Real.pi)) = _
    rw [Circle.exp_add_two_pi]
  mfderiv_ne_zero' _ t := mfderiv_prodMk_circleExp_ne_zero (hc.comp contMDiff_circleExp) t
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    exact ⟨m, by rw [hm]; ring⟩

@[simp] theorem graphKnot_apply [IsManifold J ∞ S] [T2Space S] (c : C(Circle, S))
    (hc : ContMDiff (𝓡 1) J ∞ c) (i : Fin 1)
    (t : ℝ) : graphKnot c hc i t = (c (Circle.exp t), Circle.exp t) := rfl

end Knot
