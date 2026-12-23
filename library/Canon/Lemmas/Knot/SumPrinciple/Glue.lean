/-
A knot made of one half of each of two knots that agree near the two junctions.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gluing two knots along the two halves of the parameter circle

Two knots `a` and `b` of a real normed space that agree at all parameters `t` with `|cos t| < η`
can be cut at the parameters with `cos t = 0` and glued crosswise: the curve that follows `a`
where `cos t ≤ 0` and `b` where `cos t > 0` is smooth and regular, because near each junction it
is both `a` and `b`.  It is a knot as soon as the half of `a` that is used does not meet the half
of `b` that is used (`Knot.exists_link_of_halves`).

This is the way the two pieces of a knot cut by a sphere are closed up by an arc, without
rounding corners: the closing arc is half of a closed curve that runs along the knot near the two
points where the knot meets the sphere.
-/

open scoped Manifold ContDiff Topology

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two knots `a`, `b` of a real normed space that agree at the parameters `t` with
`|cos t| < η`, and such that no point of `a` with `cos ≤ 0` is a point of `b` with `cos > 0`,
give a knot that follows `a` where `cos t ≤ 0` and `b` where `cos t > 0`. -/
theorem exists_link_of_halves (a b : Link 𝓘(ℝ, F) F 1) {η : ℝ} (hη : 0 < η)
    (hab : ∀ t, |Real.cos t| < η → a 0 t = b 0 t)
    (hdisj : ∀ s t, Real.cos s ≤ 0 → 0 < Real.cos t → a 0 s ≠ b 0 t) :
    ∃ k : Link 𝓘(ℝ, F) F 1, ∀ t, k 0 t = if Real.cos t ≤ 0 then a 0 t else b 0 t := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → F, g = fun t => if Real.cos t ≤ 0 then a 0 t else b 0 t := ⟨_, rfl⟩
  have hg1 : ∀ t, Real.cos t ≤ 0 → g t = a 0 t := fun t ht => by rw [hg]; exact if_pos ht
  have hg2 : ∀ t, 0 < Real.cos t → g t = b 0 t := fun t ht => by
    rw [hg]; exact if_neg (not_le.2 ht)
  have hgm : ∀ t, |Real.cos t| < η → g t = a 0 t := by
    intro t ht
    rcases le_or_gt (Real.cos t) 0 with h | h
    · exact hg1 t h
    · rw [hg2 t h, hab t ht]
  have hA : ∀ t, Real.cos t < 0 → g =ᶠ[𝓝 t] a 0 := by
    intro t ht
    have hopen : IsOpen {s : ℝ | Real.cos s < 0} := isOpen_lt Real.continuous_cos continuous_const
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact hg1 s (le_of_lt hs)
  have hB : ∀ t, 0 < Real.cos t → g =ᶠ[𝓝 t] b 0 := by
    intro t ht
    have hopen : IsOpen {s : ℝ | 0 < Real.cos s} := isOpen_lt continuous_const Real.continuous_cos
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact hg2 s hs
  have hM : ∀ t, Real.cos t = 0 → g =ᶠ[𝓝 t] a 0 := by
    intro t ht
    have hopen : IsOpen {s : ℝ | |Real.cos s| < η} :=
      isOpen_lt (continuous_abs.comp Real.continuous_cos) continuous_const
    filter_upwards [hopen.mem_nhds (show |Real.cos t| < η by rw [ht, abs_zero]; exact hη)]
      with s hs
    exact hgm s hs
  have hsmooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_trichotomy (Real.cos t) 0 with h | h | h
    · exact ((a.contDiff 0).contDiffAt).congr_of_eventuallyEq (hA t h)
    · exact ((a.contDiff 0).contDiffAt).congr_of_eventuallyEq (hM t h)
    · exact ((b.contDiff 0).contDiffAt).congr_of_eventuallyEq (hB t h)
  have hperiodic : Function.Periodic g (2 * Real.pi) := by
    intro t
    rw [hg]
    simp only [Real.cos_add_two_pi, a.periodic 0 t, b.periodic 0 t]
  have hderiv : ∀ t, deriv g t ≠ 0 := by
    intro t
    rcases lt_trichotomy (Real.cos t) 0 with h | h | h
    · rw [(hA t h).deriv_eq]
      exact a.deriv_ne_zero 0 t
    · rw [(hM t h).deriv_eq]
      exact a.deriv_ne_zero 0 t
    · rw [(hB t h).deriv_eq]
      exact b.deriv_ne_zero 0 t
  have hinj : ∀ s t, g s = g t → ∃ j : ℤ, s - t = j * (2 * Real.pi) := by
    intro s t hst
    rcases le_or_gt (Real.cos s) 0 with hs | hs <;> rcases le_or_gt (Real.cos t) 0 with ht | ht
    · rw [hg1 s hs, hg1 t ht] at hst
      exact (a.injective hst).2
    · rw [hg1 s hs, hg2 t ht] at hst
      exact absurd hst (hdisj s t hs ht)
    · rw [hg2 s hs, hg1 t ht] at hst
      exact absurd hst.symm (hdisj t s ht hs)
    · rw [hg2 s hs, hg2 t ht] at hst
      exact (b.injective hst).2
  exact ⟨Link.ofContDiff (fun _ => g) (fun _ => hsmooth) (fun _ => hperiodic) (fun _ => hderiv)
    (fun i j s t h => ⟨Subsingleton.elim i j, hinj s t h⟩), fun t => congrFun hg t⟩

end Knot
