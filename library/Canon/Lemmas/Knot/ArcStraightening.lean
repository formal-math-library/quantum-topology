/-
A family of homeomorphisms that straightens a short arc of a curve onto its chord.
-/
import Canon.Lemmas.Analysis.ChordDirection
import Canon.Lemmas.Analysis.GraphOverChord
import Canon.Lemmas.Topology.GraphShear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Straightening an arc onto its chord

A short arc `γ '' [a, b]` of a curve with almost constant velocity is the graph of a small
function over its chord, and the shear along this graph, cut off near the arc, pushes the arc
onto the chord through homeomorphisms of the space that move only the points near the arc.

* `Knot.IsArcStraightening γ a b w ρ e ℓ Φ`: the family `Φ` straightens the arc `γ '' [a, b]`
  onto its chord, of direction `e` and length `ℓ`, within the distance `ρ` of the arc; the
  coordinate along `e` increases along the curve on `[a - w, b + w]`.
* `Knot.exists_isArcStraightening`: such a family exists when the velocity on `[a - w, b + w]`
  is almost constant and the arc is short with respect to `ρ`.
-/

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The family `Φ τ`, `0 ≤ τ ≤ 1`, of homeomorphisms *straightens the arc* `γ '' [a, b]`: the
chord is `γ b - γ a = ℓ • e` with `e` a unit vector and `ℓ > 0`; the coordinate `⟪γ t - γ a, e⟫`
increases strictly with `t` on `[a - w, b + w]`; the family is jointly continuous and starts at
the identity; `Φ 1` maps the point `γ t` of the arc to the point of the chord with the same
coordinate, and every coordinate in `[0, ℓ]` occurs; no point is moved by more than `ρ / 16`;
and a point `p` that some `Φ τ` moves lies at distance less than `ρ` from the point `γ s`,
`a < s < b`, of the arc that has the same coordinate as `p`. -/
def IsArcStraightening (γ : ℝ → E) (a b w ρ : ℝ) (e : E) (ℓ : ℝ) (Φ : unitInterval → E ≃ₜ E) :
    Prop :=
  ‖e‖ = 1 ∧ 0 < ℓ ∧ γ b = γ a + ℓ • e ∧
    StrictMonoOn (fun t => inner ℝ (γ t - γ a) e) (Set.Icc (a - w) (b + w)) ∧
    Continuous (fun q : unitInterval × E => Φ q.1 q.2) ∧ Φ 0 = Homeomorph.refl E ∧
    (∀ t ∈ Set.Icc a b, Φ 1 (γ t) = γ a + inner ℝ (γ t - γ a) e • e) ∧
    (∀ x ∈ Set.Icc 0 ℓ, ∃ t ∈ Set.Icc a b, inner ℝ (γ t - γ a) e = x) ∧
    (∀ (τ : unitInterval) (p : E), ‖Φ τ p - p‖ ≤ ρ / 16) ∧
    ∀ (τ : unitInterval) (p : E), Φ τ p ≠ p →
      ∃ s ∈ Set.Ioo a b, ‖p - γ s‖ < ρ ∧ inner ℝ (p - γ a) e = inner ℝ (γ s - γ a) e

/-- Let `γ : ℝ → E` be differentiable in a finite dimensional inner product space, `a < b`,
`w ≥ 0`, `0 < m ≤ ‖γ' a‖`, let `‖γ' t - γ' a‖ ≤ m / 20` for `a - w ≤ t ≤ b + w`, and let
`(b - a) (‖γ' a‖ + m / 20) ≤ ρ / 2`.  Then some family of homeomorphisms straightens the arc
`γ '' [a, b]` onto its chord within the distance `ρ`. -/
theorem exists_isArcStraightening [FiniteDimensional ℝ E] {γ : ℝ → E} (hγ : Differentiable ℝ γ)
    {a b w m ρ : ℝ} (hab : a < b) (hw : 0 ≤ w) (hm : 0 < m) (hma : m ≤ ‖deriv γ a‖)
    (hosc : ∀ t ∈ Set.Icc (a - w) (b + w), ‖deriv γ t - deriv γ a‖ ≤ m / 20)
    (hsmall : (b - a) * (‖deriv γ a‖ + m / 20) ≤ ρ / 2) :
    ∃ (e : E) (ℓ : ℝ) (Φ : unitInterval → E ≃ₜ E), IsArcStraightening γ a b w ρ e ℓ Φ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e, ℓ, he, hℓ, hchord, hℓle, hpar, hperp⟩ :=
    exists_chord_direction hγ hab hw hm hma hosc
  have hsub : Set.Icc a b ⊆ Set.Icc (a - w) (b + w) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨u, hu, huperp, hubound, husupp, hgraph, hsurj⟩ :=
    exists_lipschitzWith_graph_of_inner_deriv hγ hab (c₀ := 4 / 5 * m) (by linarith) e he
      hchord (fun t ht => hpar t (hsub ht))
      (fun t ht => (hperp t (hsub ht)).trans (by linarith))
  have hρ : 0 < ρ := by
    have h : 0 < (b - a) * (‖deriv γ a‖ + m / 20) :=
      mul_pos (sub_pos.2 hab) (by linarith [norm_nonneg (deriv γ a)])
    linarith
  obtain ⟨Φ, hcont, hΦ0, hΦ1, hmove, hsupp⟩ :=
    Homeomorph.exists_family_graph_shear (γ a) e he hρ u hu huperp
      (fun x => (hubound x).trans (by linarith))
  refine ⟨e, ℓ, Φ, he, hℓ, hchord, ?_, hcont, hΦ0, ?_, hsurj, hmove, ?_⟩
  · have hderiv : ∀ t, HasDerivAt (fun t => inner ℝ (γ t - γ a) e) (inner ℝ (deriv γ t) e) t := by
      intro t
      have h := ((hγ t).hasDerivAt.sub_const (γ a)).inner ℝ (hasDerivAt_const t e)
      simpa using h
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt).continuousOn ?_
    intro t ht
    rw [(hderiv t).deriv]
    exact lt_of_lt_of_le (by linarith) (hpar t (interior_subset ht))
  · intro t ht
    have h := hΦ1 (inner ℝ (γ t - γ a) e)
    rwa [← hgraph t ht] at h
  · intro τ p hp
    obtain ⟨hne, hdist⟩ := hsupp τ p hp
    obtain ⟨hx0, hxℓ⟩ := husupp _ hne
    obtain ⟨s, hs, hsx⟩ := hsurj _ ⟨hx0.le, hxℓ.le⟩
    have hsa : s ≠ a := by
      rintro rfl
      rw [sub_self, inner_zero_left] at hsx
      exact hx0.ne hsx
    have hsb : s ≠ b := by
      rintro rfl
      rw [hchord, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one] at hsx
      exact hxℓ.ne hsx.symm
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), lt_of_le_of_ne hs.2 hsb⟩, ?_, hsx.symm⟩
    have hγs := hgraph s hs
    rw [hsx] at hγs
    rwa [hγs]

end Knot
