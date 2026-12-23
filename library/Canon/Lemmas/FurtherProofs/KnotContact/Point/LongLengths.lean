/-
The lengths of the long chords of a thin knot round the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisWinding
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedClasses

/-!
# Lengths of long chords

A chord from the origin to a strand of a thin knot can bound a short chord and a chord to another
strand only if it is longer than both together.  Then the other strand is nearer to the axis, and
the long chords to it are shorter.

## Main result

* `KnotContact.Thin.AxisKnot.eventually_length_lt`
-/

open Braid Braid.ClosedBraid Filter Set Topology

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n q : ℕ}

/-- The distance of the ends of a chord. -/
private theorem norm_finish_sub_start {K : SpaceKnot} {p : Space} (c : LinkChord K p) :
    ‖c.finish.1 - c.start.1‖ = c.length := by
  rw [show c.finish.1 - c.start.1 = c.length • c.start.2 from add_sub_cancel_left _ _, norm_smul,
    c.norm_start, mul_one, Real.norm_of_nonneg c.length_pos.le]

section Distances

variable {r z : Fin n → ℝ → ℝ} {ε D κ : ℝ} {x y w : Fin n} {θ φ : ℝ}

/-- The distance of a point of a thin knot from the origin. -/
private theorem norm_point (hr : 0 ≤ ε * r x θ) (hz : |z x θ| ≤ D) (hε : 0 ≤ ε) :
    1 + ε * r x θ ≤ ‖point r z ε x θ‖ ∧ ‖point r z ε x θ‖ ≤ 1 + ε * r x θ + (ε * D) ^ 2 / 2 := by
  have h1 := norm_cyl_sq (1 + ε * r x θ, ε * z x θ) θ
  have h2 : (ε * z x θ) ^ 2 ≤ (ε * D) ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_nonneg hε]
    gcongr
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [point, h1]
    nlinarith [sq_nonneg (ε * z x θ)]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [point, h1]
    nlinarith [mul_nonneg hr (sq_nonneg (ε * D)), sq_nonneg ((ε * D) ^ 2)]

/-- The nearer to the axis, the nearer to the points on the other side. -/
private theorem norm_sub_lt (hφ : (φ : Real.Angle) = θ + Real.pi) (hε : 0 < ε)
    (hr : ∀ i t, 0 ≤ r i t) (hD : ∀ i t, |z i t| ≤ D) (hκ : ε * D ^ 2 < κ)
    (h : r y θ + κ ≤ r x θ) :
    ‖point r z ε y θ - point r z ε w φ‖ < ‖point r z ε x θ - point r z ε w φ‖ := by
  have h1 (i : Fin n) : point r z ε i θ - point r z ε w φ =
      cyl (2 + ε * r i θ + ε * r w φ, ε * (z i θ - z w φ)) θ := by
    have h2 := congrArg Real.Angle.cos hφ
    have h3 := congrArg Real.Angle.sin hφ
    simp only [← Real.Angle.coe_add, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_add_pi,
      Real.sin_add_pi] at h2 h3
    ext a
    fin_cases a <;> simp [point, cyl, h2, h3] <;> ring
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [h1, h1, norm_cyl_sq, norm_cyl_sq]
  have h2 : (ε * (z y θ - z w φ)) ^ 2 ≤ ε * (4 * (ε * D ^ 2)) := by
    have h3 : |z y θ - z w φ| ≤ 2 * D := (abs_sub _ _).trans (by linarith [hD y θ, hD w φ])
    rw [mul_pow, ← sq_abs (_ - _)]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h3 2, sq_nonneg ε]
  have h3 : ε * (4 * κ) ≤ (2 + ε * r x θ + ε * r w φ) ^ 2 - (2 + ε * r y θ + ε * r w φ) ^ 2 := by
    have h4 : 4 ≤ 4 + ε * (r x θ + r y θ + 2 * r w φ) := by
      have := mul_nonneg hε.le (add_nonneg (add_nonneg (hr x θ) (hr y θ))
        (mul_nonneg zero_le_two (hr w φ)))
      linarith
    have h5 : 0 ≤ r x θ - r y θ := by nlinarith [sq_nonneg D]
    nlinarith [mul_le_mul (by linarith : κ ≤ r x θ - r y θ) h4 (by norm_num) h5]
  nlinarith [sq_nonneg (ε * (z x θ - z w φ))]

end Distances

/-- The narrow slices on the two sides. -/
private theorem coe_narrowAngle_opposite {m : ℕ} (hm : 0 < m) (s : ZMod (2 * m)) :
    (narrowAngle (opposite s) : Real.Angle) = narrowAngle s + Real.pi := by
  obtain ⟨k, hk⟩ := ((SlicedChord.c s (0 : Fin 1) 0).finishAt_angle hm fun _ => 1).2 trivial
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨k, hk.trans (mul_comm _ _)⟩

/-- The distance from the axis at the narrow slice after a step. -/
private theorem Blocks.radius_next {β : Blocks n} (hm : 0 < β.length * q) {r z : Fin n → ℝ → ℝ}
    (h : IsConfLoop (β.slot β.length) r z) (hρ : ∀ i j, (β.slot β.length).SameCycle i j)
    (s : ZMod (2 * (β.length * q))) (i : Fin n) :
    r (β.strandAt q (s + 1) (β.renumber q s i)) (narrowAngle (s + 1)) =
      r (β.strandAt q s i) (wideAngle s + Real.pi / (2 * (β.length * q : ℕ))) := by
  obtain ⟨k, hk⟩ := hρ i (β.strandAt q s i)
  have h1 : β.HasNumber q i (wideAngle s + Real.pi / (2 * (β.length * q : ℕ)) + k * (2 * Real.pi))
    s (Real.pi / (2 * (β.length * q : ℕ))) i := ⟨k, rfl, hk⟩
  obtain ⟨l, h2, h3⟩ := (Blocks.HasNumber.next rfl hm).2 h1
  rw [← h3, ← hk, ← h.shift_r_int, ← h.shift_r_int, h2]
  congr 1
  rw [narrowAngle, wideAngle]
  field_simp
  ring

namespace AxisKnot

/-- **Long chords to the inner strand are shorter**, if a chord from the origin to the outer one
can bound a short chord and one to the inner strand. -/
theorem eventually_length_lt (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ β : Blocks n, β.IsClosed M → ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      ∀ s (p : OffDiag (Fin n)) (v w : Bool), (A.name (β.short q s (p, v))).length +
        (A.axisName (β.toNarrow q s p.1.2 w)).length ≤ (A.axisName (.toWide s p.1.1)).length →
      ∀ j, (A.name (.c (opposite s) p.1.2 j)).length < (A.name (.c (opposite s) p.1.1 j)).length ∧
        (A.name (.c (opposite (s + 1)) (β.renumber q s p.1.2) j)).length <
          (A.name (.c (opposite (s + 1)) (β.renumber q s p.1.1) j)).length := by
  obtain ⟨D, g, hg, hstrands⟩ := Blocks.exists_strands n hM hδ b c
  filter_upwards [hstrands (g / 16) (by positivity), eventually_gt_atTop 0] with q hq hq0
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * D ^ 2 < g / 8 :=
    ((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by positivity)
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε : 0 < ε) hεD β hβ A hA s p v w h j
  obtain rfl := hβ.length_eq
  obtain ⟨hD, hgap, hslow, -⟩ := hq β _ _ rfl rfl rfl
  have hm : 0 < β.length * q := Nat.mul_pos hM hq0
  set r := ripple (β.length * q) b (b ^ 2) (β.radius δ)
  set z := ripple (β.length * q) b 0 fun i θ => β.height δ i θ + c
  have hconf : IsConfLoop (β.slot β.length) r z := hA.isSliced.toIsConfLoop
  -- the strands at the narrow slices beside the step
  let t (w : Bool) : ZMod (2 * (β.length * q)) := bif w then s + 1 else s
  let k (w : Bool) (i : Fin n) : Fin n := bif w then β.renumber q s i else i
  let R (w : Bool) (i : Fin n) : ℝ := r (β.strandAt q (t w) (k w i)) (narrowAngle (t w))
  have hR (w i) : |R w i - r (β.strandAt q s i) (wideAngle s)| ≤ g / 16 := by
    have hu : 0 ≤ Real.pi / (2 * (β.length * q : ℕ)) := by positivity
    have hu' : Real.pi / (2 * (β.length * q : ℕ)) ≤ Real.pi / (β.length * q : ℕ) := by
      have : (0 : ℝ) < (β.length * q : ℕ) := Nat.cast_pos.2 hm
      gcongr
      linarith
    cases w
    · refine (hslow _ _ _ ?_).1
      have h1 : narrowAngle s - wideAngle s = -(Real.pi / (2 * (β.length * q : ℕ))) := by
        rw [narrowAngle, wideAngle]
        ring
      exact (congrArg abs h1).trans_le (by rwa [abs_neg, abs_of_nonneg hu])
    · show |r (β.strandAt q (s + 1) (β.renumber q s i)) (narrowAngle (s + 1)) - _| ≤ _
      rw [Blocks.radius_next hm hconf hβ.sameCycle]
      refine (hslow _ _ _ ?_).1
      rwa [add_sub_cancel_left, abs_of_nonneg hu]
  -- the lengths
  have hlen (x) : (A.name x).length = ‖(A.name x).finish.1 - (A.name x).start.1‖ :=
    (norm_finish_sub_start ((A.name x).toLinkChord 0)).symm
  simp only [hA.isNaming.start, hA.isNaming.finish] at hlen
  have hshort (t o) : g / 2 * ε ≤ (A.name (.a t o)).length := by
    rw [hlen]
    refine le_trans ?_ ((le_norm_cyl _ _).trans_eq (congrArg norm (point_sub_point ..).symm))
    rw [abs_mul, abs_mul, abs_of_pos hε, ← mul_add]
    have h1 := hgap _ _ (narrowAngle t) ((β.strandAt q t).injective.ne o.2)
    exact (by linarith : g / 2 * ε ≤ ε * g / 2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hε.le) zero_le_two)
  have haxis (x : AxisChord n (β.length * q)) (hx : x.IsTo) : (A.axisName x).length =
      ‖point r z ε (x.foot (β.strandAt q)).1 (x.foot (β.strandAt q)).2‖ := by
    obtain ⟨h1, h2⟩ := hA.isAxisNaming.isToKnot x hx
    rw [← h2, ← norm_finish_sub_start, h1.1.1, sub_zero]
  have hlong (t i j) : (A.name (.c t i j)).length =
      ‖point r z ε (β.strandAt q (opposite t) i) (narrowAngle (opposite t)) -
        point r z ε (β.strandAt q t j) (narrowAngle t)‖ := hlen _
  have hr (i t) : 0 ≤ ε * r i t := mul_nonneg hε.le (hconf.pos i t).le
  have h1 : g / 2 * ε ≤ (A.name (β.short q s (p, v))).length := by cases v <;> exact hshort _ _
  have h2 : 1 + ε * R w p.1.2 ≤ (A.axisName (β.toNarrow q s p.1.2 w)).length := by
    cases w
    · exact (norm_point (hr _ _) (hD _ _).2 hε.le).1.trans (haxis (.toNarrow s p.1.2) trivial).ge
    · exact (norm_point (hr _ _) (hD _ _).2 hε.le).1.trans
        (haxis (.toNarrow (s + 1) (β.renumber q s p.1.2)) trivial).ge
  have h3 := (haxis (.toWide s p.1.1) trivial).trans_le
    (norm_point (hr _ _) (hD _ _).2 hε.le).2
  have h4 : R w p.1.2 + g / 2 ≤ r (β.strandAt q s p.1.1) (wideAngle s) + g / 16 := by
    refine le_of_mul_le_mul_left ?_ hε
    change _ ≤ 1 + ε * r (β.strandAt q s p.1.1) (wideAngle s) + (ε * D) ^ 2 / 2 at h3
    nlinarith
  have key (w' : Bool) : R w' p.1.2 + g / 8 ≤ R w' p.1.1 := by
    have h5 := abs_le.1 (hR w p.1.2)
    have h6 := abs_le.1 (hR w' p.1.2)
    have h7 := abs_le.1 (hR w' p.1.1)
    linarith
  have key' (w : Bool) : (A.name (.c (opposite (t w)) (k w p.1.2) j)).length <
      (A.name (.c (opposite (t w)) (k w p.1.1) j)).length := by
    rw [hlong, hlong, opposite_involutive (t w)]
    exact norm_sub_lt (coe_narrowAngle_opposite hm _) hε (fun i t => (hconf.pos i t).le)
      (fun i t => (hD i t).2) hεD (key w)
  exact ⟨key' false, key' true⟩

end AxisKnot

end KnotContact.Thin

end
