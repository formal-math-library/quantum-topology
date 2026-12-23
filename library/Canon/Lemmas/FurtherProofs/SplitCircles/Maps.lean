/-
Products, conjugates and constancy of maps between connections with values in the quaternions.
-/
import Canon.Lemmas.Analysis.FlatPrimitive
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Maps between connections

Maps between connections with values in the quaternions can be multiplied and conjugated, and a map
from the trivial connection to itself is constant on connected open sets.  A flat connection on a
whole space is isomorphic to the trivial one.

## Main results

* `FurtherProofs.SplitCircles.Intertwines.mul`, `FurtherProofs.SplitCircles.Intertwines.star`:
  products and conjugates.
* `FurtherProofs.SplitCircles.exists_intertwines_zero`: flat connections on a whole space.
-/

open scoped ContDiff Quaternion Topology
open Set Metric

namespace FurtherProofs.SplitCircles

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A B C : V → V →L[ℝ] ℍ[ℝ]}
  {u v : V → ℍ[ℝ]} {s t : Set V}

/-- A map between connections on a set is one on every part of the set. -/
theorem Intertwines.mono (hu : Intertwines s A B u) (h : t ⊆ s) : Intertwines t A B u :=
  fun x hx => hu x (h hx)

/-- The product of two maps between connections. -/
theorem Intertwines.mul (hu : Intertwines s A B u) (hv : Intertwines s B C v) :
    Intertwines s A C fun x => u x * v x := fun x hx => by
  obtain ⟨hu, hu'⟩ := hu x hx
  obtain ⟨hv, hv'⟩ := hv x hx
  refine ⟨hu.fun_mul hv, fun w => ?_⟩
  rw [fderiv_fun_mul' hu hv]
  simp [hu', hv', mul_sub, sub_mul, mul_assoc]

/-- The conjugate of a map between connections with imaginary values. -/
protected theorem Intertwines.star (hA : ∀ x ∈ s, ∀ w, (A x w).re = 0)
    (hB : ∀ x ∈ s, ∀ w, (B x w).re = 0) (hu : Intertwines s A B u) :
    Intertwines s B A fun x => star (u x) := fun x hx => by
  obtain ⟨hu, hu'⟩ := hu x hx
  have : StarModule ℝ ℍ[ℝ] := ⟨fun _ _ => by ext <;> simp⟩
  refine ⟨hu.star, fun w => ?_⟩
  have hA := Quaternion.star_eq_neg.2 (hA x hx w)
  have hB := Quaternion.star_eq_neg.2 (hB x hx w)
  have h : fderiv ℝ (fun x => star (u x)) x w = star (fderiv ℝ u x w) := by
    rw [fderiv_star]
    rfl
  rw [h, hu', star_sub, star_mul, star_mul, hA, hB]
  simp
  abel

/-- A map from the trivial connection to itself is constant on connected open sets. -/
theorem Intertwines.eq (hu : Intertwines s 0 0 u) (hs : IsOpen s) (hc : IsPreconnected s) {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) : u x = u y :=
  hs.is_const_of_fderiv_eq_zero hc (fun x hx => (hu x hx).1.differentiableWithinAt)
    (fun x hx => ContinuousLinearMap.ext fun w => by simp [(hu x hx).2 w]) hx hy

/-- The real part of a product of two quaternions does not depend on their order. -/
theorem re_mul_comm (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

/-- The real part of a map from a connection to itself is constant on connected open sets. -/
theorem Intertwines.re_eq (hu : Intertwines s A A u) (hs : IsOpen s) (hc : IsPreconnected s)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) : (u x).re = (u y).re := by
  let L : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
  refine hs.is_const_of_fderiv_eq_zero (f := L ∘ u) hc (fun x hx =>
    (L.differentiableAt.comp x (hu x hx).1).differentiableWithinAt) (fun x hx => ?_) hx hy
  ext w
  rw [fderiv_comp x L.differentiableAt (hu x hx).1, L.fderiv, ContinuousLinearMap.comp_apply,
    (hu x hx).2]
  exact sub_eq_zero.2 (re_mul_comm _ _)

/-- A real map from a connection to itself of norm one is a sign on connected open sets. -/
theorem Intertwines.exists_units (hu : Intertwines s A A u) (hs : IsOpen s)
    (hc : IsPreconnected s) (hu1 : ∀ x ∈ s, ‖u x‖ = 1) (hu0 : ∀ x ∈ s, (u x).im = 0) :
    ∃ σ : ℤˣ, ∀ x ∈ s, u x = ((σ : ℤ) : ℍ[ℝ]) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  have h {x} (hx : x ∈ s) : u x = ((u y).re : ℍ[ℝ]) := by
    rw [← hu.re_eq hs hc hx hy, ← Quaternion.re_add_im (u x), hu0 x hx]
    simp
  have h1 := hu1 y hy
  rw [h hy, Quaternion.norm_coe, Real.norm_eq_abs] at h1
  rcases eq_or_eq_neg_of_abs_eq h1 with h1 | h1
  · exact ⟨1, fun x hx => by simp [h hx, h1]⟩
  · exact ⟨-1, fun x hx => by simp [h hx, h1]⟩

/-- **A flat connection on a whole space is isomorphic to the trivial one.** -/
theorem exists_intertwines_zero [FiniteDimensional ℝ V] (hA : ContDiff ℝ ∞ A)
    (hre : ∀ x v, (A x v).re = 0) (hF : ∀ x v w, curvature A x v w = 0) :
    ∃ u : V → ℍ[ℝ], (∀ x, ‖u x‖ = 1) ∧ Intertwines univ A 0 u := by
  have h (n : ℕ) : ∃ u : V → ℍ[ℝ], u 0 = 1 ∧ Intertwines (ball 0 (n + 1)) A 0 u := by
    obtain ⟨g, -, hg0, hg⟩ := FlatPrimitive.exists_primitive_of_convex hA convex_univ (mem_univ 0)
      (r := n + 1) (by positivity) fun x _ v w => hF x v w
    refine ⟨fun x => star (g x), by simp [hg0], Intertwines.star (A := 0) (fun _ _ _ => rfl)
      (fun x _ => hre x) fun x hx => ⟨(hg x ⟨mem_univ x, hx⟩).differentiableAt, fun w => ?_⟩⟩
    rw [(hg x ⟨mem_univ x, hx⟩).fderiv]
    simp
  choose g hg0 hg using h
  have h1 {n m : ℕ} (hnm : n ≤ m) {x : V} (hx : x ∈ ball (0 : V) (n + 1)) :
      star (g n x) * g m x = 1 := by
    rw [(((hg n).star (fun x _ => hre x) fun _ _ _ => rfl).mul
      ((hg m).mono (ball_subset_ball (by gcongr)))).eq isOpen_ball (convex_ball _ _).isPreconnected
      hx (mem_ball_self (by positivity)), hg0, hg0, star_one, one_mul]
  have h2 {n m : ℕ} (hnm : n ≤ m) {x : V} (hx : x ∈ ball (0 : V) (n + 1)) : g n x = g m x :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (h1 le_rfl hx))
      ((h1 le_rfl hx).trans (h1 hnm hx).symm)
  have hx (x : V) : x ∈ ball (0 : V) (⌈‖x‖⌉₊ + 1) := by
    rw [mem_ball_zero_iff]
    linarith [Nat.le_ceil ‖x‖]
  refine ⟨fun x => g ⌈‖x‖⌉₊ x, fun x => ?_, fun x _ => ?_⟩
  · have h := congrArg norm (h1 le_rfl (hx x))
    rw [norm_mul, norm_star, norm_one] at h
    exact (mul_self_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg (g ⌈‖x‖⌉₊ x)])
  · have h : (fun y => g ⌈‖y‖⌉₊ y) =ᶠ[𝓝 x] g ⌈‖x‖⌉₊ := by
      filter_upwards [isOpen_ball.mem_nhds (hx x)] with y hy
      rw [h2 (le_max_left _ ⌈‖x‖⌉₊) (hx y), h2 (le_max_right ⌈‖y‖⌉₊ _) hy]
    exact ⟨(hg _ x (hx x)).1.congr_of_eventuallyEq h, fun w => by
      rw [h.fderiv_eq, (hg _ x (hx x)).2]⟩

end FurtherProofs.SplitCircles
