/-
Bands next to a side, in which a map that turns outside the side is made constant.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SmallerSide

/-!
# Maps made constant on a side

A map to the circle that turns outside a side is near `-1` on the side.  In a band next to the side
it can be turned to a constant, in one direction or the other at each component of the edge.

## Main definitions

* `MonopoleKnot.Sides.IsSwapBand`: the band.
* `MonopoleKnot.Sides.swapped`: the new map.

## Main results

* `MonopoleKnot.Sides.exists_isSwapBand`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Canon.Sutured (rateAlong turnRate IsEdgeLines)
open Complex (exp I)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {E : N → ℂ}

/-- A band next to the side `0 ≤ h`.  In it and in the side the map `E` is given by the angle `X`
from `-1`; the lines `Φ` of `V` run across the band and keep `E` where it is `-1`, and the cutoff
`ρ` rises in the band from `0` to `1`, so fast that it outweighs the change of the angle. -/
structure IsSwapBand (h X : N → ℝ) (E : N → ℂ) (ρ : ℝ → ℝ) (δ η M : ℝ) (Φ : ℝ → N → N)
    (V : (x : N) → TangentSpace (𝓡 3) x) : Prop extends IsEdgeLines h X δ η M Φ V where
  pos : 0 < δ
  gap_pos : 0 < η
  contMDiff_angle : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ X
  apply_eq : ∀ x, -δ ≤ h x → |X x| < π / 2 ∧ E x = -exp (X x * I)
  exists_turn : ∀ x, |h x| ≤ δ → ∃ v : EuclideanSpace ℝ (Fin 3),
    0 < turnRate (fun _ => v) E x ∧ rateAlong (fun _ => v) h x = (E x).im
  contDiff : ContDiff ℝ ∞ ρ
  monotone : Monotone ρ
  mem_Icc : ∀ s, ρ s ∈ Icc (0 : ℝ) 1
  eq_zero : ∀ s ≤ -δ, ρ s = 0
  eq_one : ∀ s, 0 ≤ s → ρ s = 1
  pos_of_lt : ∀ s, -δ < s → 0 < ρ s
  slope_neg : ∀ s u w D : ℝ, 0 < ρ s → (1 - ρ s) * u = w → π ≤ w → u ≤ 3 * π / 2 → |D| ≤ M →
    (D ≠ 0 → η ≤ u - w) → (1 - ρ s) * D - deriv ρ s * u < 0

/-- The negative of the map `E`, turned in the band to `-1` in the direction of the sign `κ`, and
`-1` on the side. -/
def swapped (h X : N → ℝ) (E : N → ℂ) (ρ : ℝ → ℝ) (κ : N → ℝ) (x : N) : ℂ :=
  if h x ≤ 0 then -E x * exp ((ρ (h x) * (π * κ x - X x) : ℝ) * I) else -1

/-- A point given by the tangent of half its angle. -/
private theorem ofHalfAngle_eq (p : ℝ) : ofHalfAngle p = -exp ((2 * Real.arctan p : ℝ) * I) := by
  have h1 := Real.cos_sq_arctan p
  have h2 : Real.sin (2 * Real.arctan p) = 2 * p / (1 + p ^ 2) := by
    rw [Real.sin_two_mul, ← Real.tan_mul_cos (Real.cos_arctan_pos p).ne', Real.tan_arctan]
    linear_combination 2 * p * h1
  have h3 : (1 + p ^ 2) ≠ 0 := by positivity
  refine Complex.ext ?_ ?_
  · rw [Complex.neg_re, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, h1]
    simp only [ofHalfAngle]
    field_simp
    ring
  · rw [Complex.neg_im, Complex.exp_ofReal_mul_I_im, h2, ofHalfAngle]
    ring

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- Next to the side the map is given by a smooth angle from `-1`. -/
theorem exists_angle (H : TurnsOutside h E) : ∃ X : N → ℝ, ∃ a > 0, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ X ∧
    (∀ x, |X x| < π / 2) ∧ ∀ x, -a ≤ h x → E x = -exp (X x * I) := by
  obtain ⟨u, a, ha, hu, hu1, hE⟩ := H.exists_halfAngle
  refine ⟨fun x => 2 * Real.arctan (u x), a, ha,
    contMDiff_const.mul (Real.contDiff_arctan.contMDiff.comp hu), fun x => ?_, fun x hx => ?_⟩
  · have h1 := abs_lt.1 (hu1 x)
    have h2 := Real.arctan_strictMono h1.2
    have h3 := Real.arctan_strictMono h1.1
    rw [Real.arctan_neg] at h3
    rw [Real.arctan_one] at h2 h3
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hE x hx
    rw [← ofHalfAngle_eq, h2.self_of_nhds, ofHalfAngle_halfAngle (H.norm_eq_one x) fun h3 => by
      norm_num [h3] at h1]

/-- **The band.** It exists in every neighbourhood of the edge. -/
theorem exists_isSwapBand (H : TurnsOutside h E) {O : Set N} (hO : O ∈ 𝓝ˢ {x | h x = 0}) :
    ∃ X ρ δ η M Φ V, IsSwapBand h X E ρ δ η M Φ V ∧ {x | |h x| ≤ δ} ⊆ O := by
  have hh := H.isCompactSide.contMDiff
  obtain ⟨X, a, ha, hX, hX1, hE⟩ := exists_angle H
  obtain ⟨W, d, hd, -, hW⟩ := H.exists_field
  obtain ⟨e, he, heO⟩ := exists_subset_of_le (f := fun x => |h x|) hh.continuous.abs
    (isOpen_interior (s := O)) fun x hx => mem_interior_iff_mem_nhds.2
      (mem_nhdsSet_iff_forall.1 hO x (abs_nonpos_iff.1 hx))
  have hpos : 0 < min a (min d e) := lt_min ha (lt_min hd he)
  obtain ⟨δ₀, hδ₀, η, hη, M, Φ, V, hl⟩ := Canon.Sutured.exists_isEdgeLines hh hX le_rfl hpos
    (isClosed_le hh.continuous.abs continuous_const).isCompact
    (fun x hx => H.isCompactSide.regular x (abs_nonpos_iff.1 hx)) fun x hx hs => by
      have h0 : h x = 0 := abs_nonpos_iff.1 hx
      have h1 := abs_lt.1 (hX1 x)
      have h2 : X x = 0 := by
        have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])).1 hs
        linarith
      have h3 : E x = -1 := by rw [hE x (by rw [h0]; linarith), h2]; simp
      have hXd := hX.mdifferentiableAt (x := x) (n := ∞) (by simp)
      have h4 := H.surjective_mfderiv h0 (by simp [h3])
      have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (E y).im) x :=
        (Complex.imCLM.contDiff.contMDiff.comp H.contMDiff).mdifferentiableAt (by simp)
      rw [Canon.surjective_mfderiv_pair_iff (hh.mdifferentiableAt (by simp)) him] at h4
      refine (Canon.surjective_mfderiv_pair_iff (hh.mdifferentiableAt (by simp)) hXd).2
        fun s t => ?_
      obtain ⟨v, hv, hv'⟩ := h4 s (-t)
      refine ⟨v, hv, ?_⟩
      have h5 : (fun y => (E y).im) =ᶠ[𝓝 x] fun y => -Real.sin (X y) := by
        filter_upwards [hh.continuous.continuousAt.eventually_const_lt
          (show -a < h x by rw [h0]; linarith)] with y hy
        rw [hE y hy.le, Complex.neg_im, Complex.exp_ofReal_mul_I_im]
      have h6 := Canon.Sutured.rateAlong_real_comp (fun _ => v) (u := X) (f := fun t => -Real.sin t)
        (x := x) (by fun_prop) hXd
      have h7 : -t = deriv (fun t => -Real.sin t) (X x) * rateAlong (fun _ => v) X x :=
        hv'.symm.trans ((DFunLike.congr_fun h5.mfderiv_eq v).trans h6)
      rw [h2, deriv.fun_neg, Real.deriv_sin, Real.cos_zero, neg_one_mul, neg_inj] at h7
      exact h7.symm
  obtain ⟨δ, hδ, ρ, hρ, hρm, hρ1, hρ2, hρ3, hρ4, -, hρ5⟩ :=
    Canon.Sutured.exists_swap_cutoff hδ₀.1 hη Real.pi_pos M (3 * π / 2)
  have hle : ∀ {r : ℝ}, |r| ≤ δ → |r| ≤ δ₀ := fun hr => hr.trans hδ.2
  have hδa : δ < min a (min d e) := hδ.2.trans_lt hδ₀.2
  refine ⟨X, ρ, δ, η, M, Φ, V, ⟨{ hl with
    speed := fun x hx => hl.speed x (hle hx)
    bound := fun x hx => hl.bound x (hle hx)
    still := fun x hx => hl.still x (hle hx)
    transverse := fun x hx => hl.transverse x (hle hx)
    height := fun x τ hx hτ => hl.height x τ (hle hx) (hle hτ)
    turn := fun x τ n hx hτ => hl.turn x τ n (hle hx) (hle hτ) }, hδ.1, hη, hX, fun x hx =>
      ⟨hX1 x, hE x (by linarith [min_le_left a (min d e)])⟩, fun x hx => ⟨W x, ?_, ?_⟩, hρ, hρm,
      hρ1, hρ2, hρ3, hρ4, hρ5⟩, fun x hx => interior_subset (heO x ?_)⟩
  · exact (hW x).1 (by linarith [le_abs_self (h x), min_le_right a (min d e), min_le_left d e])
  · exact (hW x).2 (by linarith [min_le_right a (min d e), min_le_left d e])
  · have : |h x| ≤ δ := hx
    linarith [min_le_right a (min d e), min_le_right d e]

end FurtherProofs.MonopoleKnot.Sides
