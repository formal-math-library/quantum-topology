/-
The coordinates of the ends of the chords of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.AnglePeriods
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord

/-!
# The coordinates of the ends of chords

The chords of a thin knot join two points of a slice, or of two opposite slices.  The covector of a
short one has one angle at both ends; that of a long one points to the axis where the chord begins,
and away from it where the chord ends, up to a small angle.

## Main results

* `KnotContact.Thin.torusPoint_ends`: a framed chord of a knot has the coordinates of its ends.
* `KnotContact.Thin.IsSteep.eventually_ends`: the coordinates of the ends of chords.
-/

open Filter Set Braid Braid.ClosedBraid
open scoped Topology RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder mem_unitConormal)

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- The coordinates of the ends of a framed chord of a knot are those of the ends of the chord. -/
theorem torusPoint_ends {c : Chord (conormalCone K)} {f : S.FramedChord}
    (hf : f.IsOver (stripCylinder (c, false))) :
    torusPoint K S.normal (f.right 0) (f.right 1) = c.start ∧
      torusPoint K S.normal (f.left 0) (f.left 1) = reebFlow c.length c.start := by
  have key {x : Phase} {v : Fin 3 → ℝ} (hx : x ∈ conormalCone K) (h1 : ‖x.2‖ = 1)
      (hv : S.HasCoordinates x f.frame v) : torusPoint K S.normal (v 0) (v 1) = x := by
    obtain ⟨-, s, hs, -⟩ := hx
    obtain ⟨h2, -⟩ | ⟨h2, -⟩ := hv
    · exact absurd (hs.trans h2) (S.ne s)
    · rw [h2]
      simp [unitCovector, h1]
  have h0 := (hf 0 (by simp [endStrip, Real.pi_pos.le])).2
  have h1 := (hf (Real.pi * Complex.I) (by simp [endStrip, Real.pi_pos.le])).2
  have h2 : f.curve 0 = c.start := by
    simpa [stripCylinder, flowCylinder, unitCovector, direction, c.norm_start] using h0.symm
  have h3 : f.curve Real.pi = reebFlow c.length c.start := by
    simpa [stripCylinder, flowCylinder, unitCovector, direction, c.norm_start, reebFlow,
      Real.pi_ne_zero] using h1.symm
  exact ⟨key c.start_mem c.norm_start (h2 ▸ f.right_mem),
    key c.finish_mem c.norm_start (h3 ▸ f.left_mem)⟩

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

theorem norm_cyl_sq (a : ℝ × ℝ) (t : ℝ) : ‖cyl a t‖ ^ 2 = a.1 ^ 2 + a.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [cyl, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination a.1 ^ 2 * Real.sin_sq_add_cos_sq t

/-- A covector across the circle from a point to one on the other side of the axis has the angle
`π - ψ` where it begins and `ψ` where it ends. -/
theorem hasAngle_across {a b t : ℝ} (ha : 0 < a) {p : Space} {s : ℝ} (hs : 0 < s)
    (hp : cyl (-a, b) t = s • p) : HasAngle t (Real.pi - Real.arctan (b / a)) p ∧
      HasAngle (t + Real.pi) (Real.arctan (b / a)) p := by
  have hc := Real.cos_arctan_pos (b / a)
  have h1 : b = a / Real.cos (Real.arctan (b / a)) * Real.sin (Real.arctan (b / a)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.tan_eq_sin_div_cos, Real.tan_arctan,
      mul_div_cancel₀ _ ha.ne']
  obtain rfl : p = s⁻¹ • cyl (-a, b) t := by rw [hp, inv_smul_smul₀ hs.ne']
  have h2 : (s⁻¹ • cyl (-a, b) t) 2 =
      s⁻¹ * (a / Real.cos (Real.arctan (b / a))) * Real.sin (Real.arctan (b / a)) := by
    rw [mul_assoc, ← h1]
    simp [cyl]
  have h3 := Real.sin_sq_add_cos_sq t
  have h4 := div_mul_cancel₀ a hc.ne'
  refine ⟨⟨s⁻¹ * (a / Real.cos (Real.arctan (b / a))), by positivity, ?_, ?_⟩,
    s⁻¹ * (a / Real.cos (Real.arctan (b / a))), by positivity, ?_, h2⟩
  · rw [inner_smul_right, cyl, cyl, inner_vec, Real.cos_pi_sub]
    linear_combination -(s⁻¹ * a) * h3 + s⁻¹ * h4
  · rw [h2, Real.sin_pi_sub]
  · rw [inner_smul_right, cyl, cyl, inner_vec, Real.cos_add_pi, Real.sin_add_pi]
    linear_combination (s⁻¹ * a) * h3 - s⁻¹ * h4

/-- **The coordinates of the ends of the chords of a thin knot.**  A short chord joins two points of
a slice, and its covector has one angle at both ends.  A long chord joins points of opposite slices,
and the angle of its covector is nearly `π` where it begins and nearly `0` where it ends. -/
theorem IsSteep.eventually_ends (hm : 0 < m) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ),
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (c : Chord (conormalCone K)) (f : S.FramedChord), f.IsOver (stripCylinder (c, false)) →
      ∃ k : Fin (4 * m), (∃ q : ℤ, n * f.right 0 - k * (Real.pi / (2 * m)) = q * (2 * Real.pi)) ∧
        (c.length < 1 ∧
            (∃ q : ℤ, n * f.left 0 - k * (Real.pi / (2 * m)) = q * (2 * Real.pi)) ∧
            (∃ q : ℤ, Θ f.left - Θ f.right = q * (2 * Real.pi)) ∨
          c.length ∈ Ico 2 3 ∧
            (∃ q : ℤ, n * f.left 0 - (k * (Real.pi / (2 * m)) + Real.pi) = q * (2 * Real.pi)) ∧
            ∃ ψ, |ψ| ≤ δ ∧ (∃ q : ℤ, Θ f.left - ψ = q * (2 * Real.pi)) ∧
              ∃ q : ℤ, Θ f.right - (Real.pi - ψ) = q * (2 * Real.pi)) := by
  obtain ⟨η, hη, hδη⟩ :=
    Metric.continuousAt_iff.1 (Real.continuous_arctan.continuousAt (x := 0)) δ hδ
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_exists_name hm C,
    nhdsWithin_le_nhds ((continuous_mul_const C).continuousAt.eventually_lt_const
      (show 0 * C < min (1 / 3) (η / 2) by simp [hη]))] with ε hε hname hεC ρ r z h K p
        i₀ hK S Θ hΘ c f hf
  obtain ⟨hεC, hεη⟩ := lt_min_iff.1 hεC
  have hsub {x y : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) : |ε * (x - y)| ≤ 2 * (ε * C) := by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [mul_le_mul_of_nonneg_left ((abs_sub x y).trans (add_le_add hx hy)) (le_of_lt hε)]
  have hsq {x : ℝ} (hx : |x| ≤ 2 * (ε * C)) : x ^ 2 < 4 / 9 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  obtain ⟨x, hx, hx'⟩ := hname h K ⟨i₀, hK⟩ ⟨c.start, c.length, c.length_pos,
    mem_unitConormal c.start_mem c.norm_start, mem_unitConormal c.finish_mem c.norm_start⟩
  have hc {a b : ℝ} {q : ℤ} (e : a - b = q * (2 * Real.pi)) : cyl (1, 0) a = cyl (1, 0) b := by
    rw [sub_eq_iff_eq_add'.1 e, cyl_add_int_mul_two_pi]
  obtain ⟨hR, hL⟩ := torusPoint_ends hf
  have hR' := hΘ f.right
  have hL' := hΘ f.left
  have hR1 : point r z ε i₀ (n * f.right 0) = c.start.1 := (hK _).symm.trans (congrArg Prod.fst hR)
  have hL1 : point r z ε i₀ (n * f.left 0) = c.start.1 + c.length • c.start.2 :=
    (hK _).symm.trans (congrArg Prod.fst hL)
  rw [hR] at hR'
  rw [hL] at hL'
  change c.start.1 = _ at hx
  change c.start.1 + c.length • c.start.2 = _ at hx'
  have hv : c.length • c.start.2 = x.finish r z ε - x.start r z ε := by
    rw [← hx, ← hx', add_sub_cancel_left]
  have hl : c.length = ‖x.finish r z ε - x.start r z ε‖ := by
    rw [← hv, norm_smul, c.norm_start, mul_one, Real.norm_of_nonneg c.length_pos.le]
  rcases x with ⟨k, ⟨⟨i, j⟩, hij⟩⟩ | ⟨k, i, j⟩
  · obtain ⟨-, q, hq⟩ := eq_of_point_eq h.toIsConfLoop hε (hR1.trans hx)
    obtain ⟨-, q', hq'⟩ := eq_of_point_eq h.toIsConfLoop hε (hL1.trans hx')
    refine ⟨k, ⟨q, hq⟩, .inl ⟨hl.trans_lt ?_, ⟨q', hq'⟩,
      hR'.exists_int hL' ((hc hq').trans (hc hq).symm)⟩⟩
    rw [ChordName.finish, ChordName.start, point_sub_point,
      ← pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_cyl_sq]
    have h1 (t : ℝ) : (ε * (r j t - r i t)) ^ 2 + (ε * (z j t - z i t)) ^ 2 < 1 ^ 2 := by
      linarith [hsq (hsub (h.abs_le j t).1 (h.abs_le i t).1),
        hsq (hsub (h.abs_le j t).2 (h.abs_le i t).2)]
    exact h1 _
  · obtain ⟨-, q, hq⟩ := eq_of_point_eq h.toIsConfLoop hε (hR1.trans hx)
    obtain ⟨-, q', hq'⟩ := eq_of_point_eq h.toIsConfLoop hε (hL1.trans hx')
    simp only [ChordName.finish, ChordName.start, point_add_pi_sub_point] at hv hl
    set t := k * (Real.pi / (2 * m))
    set a := 2 + ε * r i t + ε * r j (t + Real.pi)
    set b := ε * (z j (t + Real.pi) - z i t)
    have ha : 2 ≤ a := by
      have h1 := mul_pos hε (h.pos i t)
      have h2 := mul_pos hε (h.pos j (t + Real.pi))
      linarith
    have h4 : |b| ≤ 2 * (ε * C) := hsub (h.abs_le j _).2 (h.abs_le i _).2
    obtain ⟨h5, h6⟩ := hasAngle_across (by linarith) c.length_pos hv.symm
    refine ⟨k, ⟨q, hq⟩, .inr ⟨⟨?_, hl.trans_lt ?_⟩, ⟨q', hq'⟩, Real.arctan (b / a), ?_,
      h6.exists_int hL' (hc hq'), h5.exists_int hR' (hc hq)⟩⟩
    · rw [hl, ← pow_le_pow_iff_left₀ zero_le_two (norm_nonneg _) two_ne_zero, norm_cyl_sq]
      nlinarith
    · rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_three two_ne_zero, norm_cyl_sq]
      have h7 : a ≤ 2 + 2 * (ε * C) := by
        have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.abs_le i t).1) (le_of_lt hε)
        have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.abs_le j (t + Real.pi)).1)
          (le_of_lt hε)
        linarith
      nlinarith [hsq h4]
    · have h7 : |b / a| < η := by
        rw [abs_div, abs_of_pos (show 0 < a by linarith)]
        exact (div_le_self (abs_nonneg b) (by linarith)).trans_lt (by linarith)
      simpa using (hδη (by rwa [Real.dist_0_eq_abs])).le

/-- The coordinates of the ends of the chords of a thin knot with sliced strands. -/
theorem IsSliced.eventually_ends (hm : 0 < m) (h : IsSliced m ρ r z) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ),
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (c : Chord (conormalCone K)) (f : S.FramedChord), f.IsOver (stripCylinder (c, false)) →
      ∃ k : Fin (4 * m), (∃ q : ℤ, n * f.right 0 - k * (Real.pi / (2 * m)) = q * (2 * Real.pi)) ∧
        (c.length < 1 ∧
            (∃ q : ℤ, n * f.left 0 - k * (Real.pi / (2 * m)) = q * (2 * Real.pi)) ∧
            (∃ q : ℤ, Θ f.left - Θ f.right = q * (2 * Real.pi)) ∨
          c.length ∈ Ico 2 3 ∧
            (∃ q : ℤ, n * f.left 0 - (k * (Real.pi / (2 * m)) + Real.pi) = q * (2 * Real.pi)) ∧
            ∃ ψ, |ψ| ≤ δ ∧ (∃ q : ℤ, Θ f.left - ψ = q * (2 * Real.pi)) ∧
              ∃ q : ℤ, Θ f.right - (Real.pi - ψ) = q * (2 * Real.pi)) :=
  let ⟨C, _, hC⟩ := h.exists_isTame hm
  (IsSteep.eventually_ends hm C hδ).mono fun _ hε => hε hC.toIsSteep

end KnotContact.Thin

end
