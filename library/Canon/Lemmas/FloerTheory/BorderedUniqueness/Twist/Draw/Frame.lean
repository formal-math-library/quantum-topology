/-
The charts of a code at the crossings on a straight loop, in the coordinates of the strip.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.Transverse
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Picture

/-!
# Frames at the crossings of the loop

At a crossing of a straight loop the chart of the code, on a small disc, is in the coordinates of
the strip an open embedding that keeps the two axes and their four rays and quarters: the forward
ray is along the loop and the next one points to the left.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsFrame`: the charts in coordinates.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsGap`: bounds on the size of the boxes.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.exists_isFrame`: the frames.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- The open quarter of the plane that is `i` turns after the one up and forward. -/
def quarter (i : ZMod 4) : Set (ℝ × ℝ) :=
  if i = 0 then Ioi 0 ×ˢ Ioi 0 else if i = 1 then Iio 0 ×ˢ Ioi 0
  else if i = 2 then Iio 0 ×ˢ Iio 0 else Ioi 0 ×ˢ Iio 0

/-- The ray that is `i` turns after the forward one. -/
def ray (i : ZMod 4) : Set (ℝ × ℝ) :=
  if i = 0 then Ioi 0 ×ˢ {0} else if i = 1 then {0} ×ˢ Ioi 0
  else if i = 2 then Iio 0 ×ˢ {0} else {0} ×ˢ Iio 0

/-- The sign by which a forward end `d` turns the coordinates of a chart. -/
def turnSign (d : ZMod 4) : ℝ := if d = 0 then 1 else -1

theorem exists_eq_zero_one_two_three (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

theorem mem_sector_add_iff {d : ZMod 4} (hd : d = 0 ∨ d = 2) (i : ZMod 4) {z : ℂ} (hz : ‖z‖ < 1) :
    z ∈ sector (d + i) ↔ (turnSign d * z.re, turnSign d * z.im) ∈ quarter i := by
  rcases hd with rfl | rfl <;> rcases exists_eq_zero_one_two_three i with rfl | rfl | rfl | rfl <;>
    simp [sector, quarter, turnSign, hz, show (2 : ZMod 4) + 2 = 0 from rfl,
      show (2 : ZMod 4) + 3 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl,
      show (2 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide, pow_succ,
      and_comm]

theorem exists_mul_I_pow_iff {d : ZMod 4} (hd : d = 0 ∨ d = 2) (i : ZMod 4) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (∃ r ∈ Ioo (0 : ℝ) 1, z = r * Complex.I ^ (d + i).val) ↔
      (turnSign d * z.re, turnSign d * z.im) ∈ ray i := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  constructor
  · rintro ⟨r, ⟨hr, -⟩, rfl⟩
    rcases hd with rfl | rfl <;>
      rcases exists_eq_zero_one_two_three i with rfl | rfl | rfl | rfl <;>
      simp [ray, turnSign, show (2 : ZMod 4) + 2 = 0 from rfl,
        show (2 : ZMod 4) + 3 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
        show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
        show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl,
        show (2 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide, pow_succ, hr]
  · intro hm
    refine ⟨|z.re| + |z.im|, ?_⟩
    rcases hd with rfl | rfl <;>
      rcases exists_eq_zero_one_two_three i with rfl | rfl | rfl | rfl <;>
      simp [ray, turnSign, show (2 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide] at hm <;>
      simp [show (2 : ZMod 4) + 2 = 0 from rfl,
        show (2 : ZMod 4) + 3 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
        show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
        show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_succ,
        Complex.ext_iff, hm] <;>
      grind [abs_of_pos, abs_of_neg]

/-- A continuous function with the zeros of a nonzero linear one, positive somewhere where that
is and of both signs, has its signs everywhere on a disc. -/
theorem sign_eq_on_ball {f : ℂ → ℝ} {r : ℝ} {L : ℂ →ₗ[ℝ] ℝ} (hf : ContinuousOn f (ball 0 r))
    (h0 : ∀ z ∈ ball (0 : ℂ) r, f z = 0 ↔ L z = 0)
    (hw : ∃ z ∈ ball (0 : ℂ) r, 0 < L z ∧ 0 < f z ∨ L z < 0 ∧ f z < 0)
    (hp : ∃ z ∈ ball (0 : ℂ) r, 0 < f z) (hn : ∃ z ∈ ball (0 : ℂ) r, f z < 0) :
    ∀ z ∈ ball (0 : ℂ) r, (0 < f z ↔ 0 < L z) ∧ (f z < 0 ↔ L z < 0) := by
  have hconst : ∀ H : Set ℂ, Convex ℝ H → (∀ z ∈ H, L z ≠ 0) → ∀ x ∈ ball (0 : ℂ) r ∩ H,
      ∀ y ∈ ball (0 : ℂ) r ∩ H, 0 < f x → 0 < f y := by
    intro H hH hne x hx y hy hfx
    by_contra! hc
    obtain ⟨z, hz, e⟩ := ((convex_ball (0 : ℂ) r).inter hH).isPreconnected.intermediate_value hy hx
      (hf.mono inter_subset_left) ⟨hc, hfx.le⟩
    exact hne z hz.2 ((h0 z hz.1).1 e)
  have hP : Convex ℝ {z : ℂ | 0 < L z} := (convex_Ioi (0 : ℝ)).linear_preimage L
  have hN : Convex ℝ {z : ℂ | L z < 0} := (convex_Iio (0 : ℝ)).linear_preimage L
  have hne : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0 → 0 < L z ∨ L z < 0 := fun z hz hfz =>
    (lt_or_gt_of_ne fun e => hfz ((h0 z hz).2 e)).symm
  have hpos : ∀ z ∈ ball (0 : ℂ) r, (0 < L z → 0 < f z) ∧ (L z < 0 → f z < 0) := by
    obtain ⟨x, hx, hx'⟩ := hw
    rcases hx' with ⟨a, b⟩ | ⟨a, b⟩
    · have hall : ∀ z ∈ ball (0 : ℂ) r, 0 < L z → 0 < f z := fun z hz hz' =>
        hconst _ hP (fun _ q => (ne_of_gt q)) x ⟨hx, a⟩ z ⟨hz, hz'⟩ b
      obtain ⟨y, hy, hy'⟩ := hn
      have hyL : L y < 0 := (hne y hy hy'.ne).resolve_left fun q => (hall y hy q).not_gt hy'
      exact fun z hz => ⟨hall z hz, fun hz' => by
        by_contra! hc
        exact (hconst _ hN (fun _ q => ne_of_lt q) z ⟨hz, hz'⟩ y ⟨hy, hyL⟩
          (hc.lt_of_ne' fun e => hz'.ne ((h0 z hz).1 e))).not_gt hy'⟩
    · have hall : ∀ z ∈ ball (0 : ℂ) r, L z < 0 → f z < 0 := fun z hz hz' => by
        by_contra! hc
        exact (hconst _ hN (fun _ q => ne_of_lt q) z ⟨hz, hz'⟩ x ⟨hx, a⟩
          (hc.lt_of_ne' fun e => hz'.ne ((h0 z hz).1 e))).not_gt b
      obtain ⟨y, hy, hy'⟩ := hp
      have hyL : 0 < L y := (hne y hy hy'.ne').resolve_right fun q => (hall y hy q).not_gt hy'
      exact fun z hz => ⟨fun hz' => hconst _ hP (fun _ q => ne_of_gt q) y ⟨hy, hyL⟩ z ⟨hz, hz'⟩ hy',
        hall z hz⟩
  intro z hz
  constructor
  · refine ⟨fun q => (hne z hz q.ne').resolve_right fun q' => ((hpos z hz).2 q').not_gt q,
      (hpos z hz).1⟩
  · refine ⟨fun q => (hne z hz q.ne).resolve_left fun q' => ((hpos z hz).1 q').not_gt q,
      (hpos z hz).2⟩

/-- A size of boxes about the crossings, small against the parameters. -/
structure IsGap (n R : ℕ) (θ : ℕ → ℝ) (η : ℝ) : Prop where
  /-- It is positive. -/
  pos : 0 < η
  /-- It is small against the width of the finger. -/
  le_width : 8 * η ≤ width n R θ
  /-- It is small against the height. -/
  le_height : η ≤ 1 / 16
  /-- It is small against the distances of the crossings. -/
  two_mul_le : ∀ k ≤ n, θ k + 2 * η ≤ θ (k + 1)

theorem IsKnots.exists_isGap {n R : ℕ} {θ : ℕ → ℝ} (h : IsKnots n R θ) :
    ∃ η, IsGap n R θ η := by
  set d := (Finset.range (n + 1)).inf' ⟨0, by simp⟩ fun k => θ (k + 1) - θ k
  have hd : 0 < d := (Finset.lt_inf'_iff _).2 fun k hk => sub_pos.2 <|
    h.apply_lt (Nat.lt_succ_self k) (Nat.succ_le_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  refine ⟨min (min (width n R θ / 8) (1 / 16)) (d / 2), ?_, ?_, ?_, fun k hk => ?_⟩
  · have := h.margins.1
    positivity
  · linarith [min_le_left (min (width n R θ / 8) (1 / 16)) (d / 2),
      min_le_left (width n R θ / 8) (1 / 16 : ℝ)]
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · have : d ≤ θ (k + 1) - θ k :=
      Finset.inf'_le (fun k => θ (k + 1) - θ k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    linarith [min_le_right (min (width n R θ / 8) (1 / 16)) (d / 2)]

/-- Near a crossing the only fibre is that through it. -/
theorem IsKnots.mem_fibres_iff_of_mem {n R : ℕ} {θ : ℕ → ℝ} (h : IsKnots n R θ) {η : ℝ}
    (hη : IsGap n R θ η) {k : ℕ} (hk : k ≤ n) {t y : ℝ} (ht : t ∈ Ioo (θ k - η) (θ k + η)) :
    (t, y) ∈ fibres n θ ↔ 1 ≤ k ∧ t = θ k := by
  obtain ⟨q1, q2⟩ := ht
  constructor
  · rintro ⟨i, j, hj, hj', hi⟩
    simp only at hi
    have h3 := h.mem_Icc (hk.trans (Nat.le_succ n))
    have hj3 := h.mem_Icc (hj'.trans (Nat.le_succ n))
    have hlast := h.succ_last ▸ hη.two_mul_le n le_rfl
    have hfirst := hη.two_mul_le 0 (Nat.zero_le n)
    rw [h.zero] at hfirst
    have hj1 : θ 1 ≤ θ j := h.apply_le hj (hj'.trans (Nat.le_succ n))
    have hjn : θ j ≤ θ n := h.apply_le hj' (Nat.le_succ n)
    have hz0 : i = 0 := by
      have hkn : θ k ≤ θ n := h.apply_le hk (Nat.le_succ n)
      have a1 : (-1 : ℝ) < i := by linarith [h3.1]
      have a2 : (i : ℝ) < 1 := by linarith [h3.1, hη.pos]
      norm_cast at a1 a2
      omega
    subst hz0
    simp only [Int.cast_zero, add_zero] at hi
    rcases lt_trichotomy j k with q | rfl | q
    · linarith [hη.two_mul_le j hj', h.apply_le q (hk.trans (Nat.le_succ n))]
    · exact ⟨hj, hi⟩
    · linarith [hη.two_mul_le k hk, h.apply_le q (hj'.trans (Nat.le_succ n))]
  · rintro ⟨hk1, hi⟩
    exact ⟨0, k, hk1, hk, by simpa using hi⟩

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}

/-- The open box of the given size about the point `(x, y)`. -/
def box (η x y : ℝ) : Set (ℝ × ℝ) := Ioo (x - η) (x + η) ×ˢ Ioo (y - η) (y + η)

/-- In the coordinates of the strip the map `ψ` of the unit disc is an open embedding about
`(x, 0)` keeping the axes, with `d` along the first. -/
structure IsFrame (W : AnnulusCollar bd φ C U D G w) (η x : ℝ) (d : ZMod 4) (ψ : ℂ → M)
    (L : ℂ → ℝ × ℝ) : Prop where
  /-- The forward direction is on the first axis. -/
  dir_eq : d = 0 ∨ d = 2
  /-- It is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding fun z : ball (0 : ℂ) 1 => L z
  /-- It is in the box. -/
  mapsTo : MapsTo L (ball 0 1) (box η x 0)
  /-- The centre goes to the point. -/
  apply_zero : L 0 = (x, 0)
  /-- It is the given map in coordinates. -/
  strip_eq : ∀ z ∈ ball (0 : ℂ) 1, strip W (L z) = ψ z
  /-- The first coordinate has the sign of that of the chart. -/
  sign_fst : ∀ z ∈ ball (0 : ℂ) 1,
    (x < (L z).1 ↔ 0 < turnSign d * z.re) ∧ ((L z).1 < x ↔ turnSign d * z.re < 0)
  /-- The second coordinate has the sign of that of the chart. -/
  sign_snd : ∀ z ∈ ball (0 : ℂ) 1,
    (0 < (L z).2 ↔ 0 < turnSign d * z.im) ∧ ((L z).2 < 0 ↔ turnSign d * z.im < 0)

namespace IsFrame

variable {W : AnnulusCollar bd φ C U D G w} {η x : ℝ} {d : ZMod 4} {ψ : ℂ → M} {L : ℂ → ℝ × ℝ}
  (hF : IsFrame W η x d ψ L)
include hF

theorem mem_sector_iff (i : ZMod 4) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z ∈ sector (d + i) ↔ ((L z).1 - x, (L z).2) ∈ quarter i := by
  obtain ⟨a, b⟩ := hF.sign_fst z hz
  obtain ⟨c, e⟩ := hF.sign_snd z hz
  rw [mem_sector_add_iff hF.dir_eq i (mem_ball_zero_iff.1 hz)]
  rcases exists_eq_zero_one_two_three i with rfl | rfl | rfl | rfl <;>
    simp [quarter, a, b, c, e, show (2 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]

theorem fst_eq_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (L z).1 = x ↔ z.re = 0 := by
  obtain ⟨a, b⟩ := hF.sign_fst z hz
  have hne : turnSign d ≠ 0 := by unfold turnSign; split_ifs <;> norm_num
  constructor
  · intro e
    by_contra hc
    rcases lt_or_gt_of_ne (mul_ne_zero hne hc) with q | q
    · exact (b.2 q).ne e
    · exact (a.2 q).ne' e
  · intro e
    refine le_antisymm (not_lt.1 fun q => ?_) (not_lt.1 fun q => ?_)
    · simpa [e] using a.1 q
    · simpa [e] using b.1 q

theorem snd_eq_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (L z).2 = 0 ↔ z.im = 0 := by
  obtain ⟨a, b⟩ := hF.sign_snd z hz
  have hne : turnSign d ≠ 0 := by unfold turnSign; split_ifs <;> norm_num
  constructor
  · intro e
    by_contra hc
    rcases lt_or_gt_of_ne (mul_ne_zero hne hc) with q | q
    · exact (b.2 q).ne e
    · exact (a.2 q).ne' e
  · intro e
    refine le_antisymm (not_lt.1 fun q => ?_) (not_lt.1 fun q => ?_)
    · simpa [e] using a.1 q
    · simpa [e] using b.1 q

theorem exists_mul_I_pow_iff (i : ZMod 4) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∃ r ∈ Ioo (0 : ℝ) 1, z = r * Complex.I ^ (d + i).val) ↔
      ((L z).1 - x, (L z).2) ∈ ray i := by
  obtain ⟨a, b⟩ := hF.sign_fst z hz
  obtain ⟨c, e⟩ := hF.sign_snd z hz
  have hne : turnSign d ≠ 0 := by unfold turnSign; split_ifs <;> norm_num
  rw [FingerDrawing.exists_mul_I_pow_iff hF.dir_eq i (mem_ball_zero_iff.1 hz)]
  rcases exists_eq_zero_one_two_three i with rfl | rfl | rfl | rfl <;>
    simp [ray, a, b, c, e, hne, hF.fst_eq_iff hz, hF.snd_eq_iff hz, sub_eq_zero,
      show (2 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]

/-- The image is a neighbourhood of the centre. -/
theorem image_mem_nhds : L '' ball 0 1 ∈ 𝓝 (x, (0 : ℝ)) := by
  have := hF.isOpenEmbedding.isOpen_range.mem_nhds ⟨⟨0, mem_ball_self one_pos⟩, rfl⟩
  simp only [hF.apply_zero] at this
  refine Filter.mem_of_superset this ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨z, z.2, rfl⟩

end IsFrame

variable (W : AnnulusCollar bd φ C U D G w)

theorem injOn_strip_box {η x : ℝ} (hη : η ≤ 1 / 2) :
    InjOn (strip W) (box η x 0) := by
  rintro ⟨s, u⟩ ⟨hs, hu⟩ ⟨t, v⟩ ⟨ht, hv⟩ e
  simp only [mem_Ioo] at hs hu ht hv
  obtain ⟨e1, i, e2⟩ := (strip_eq_strip_iff W ⟨by linarith [hu.1], by linarith [hu.2]⟩
    ⟨by linarith [hv.1], by linarith [hv.2]⟩).1 e
  simp only at e1 e2
  have h1 : (-1 : ℝ) < i := by linarith
  have h2 : (i : ℝ) < 1 := by linarith
  norm_cast at h1 h2
  obtain rfl : i = 0 := by omega
  simp only [Int.cast_zero, add_zero] at e2
  rw [e1, e2]

variable {n R : ℕ} {θ : ℕ → ℝ} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z₀ : M}
  {s : TwistSite p₀ edge low P n}

/-- **The frames**: on a small disc the chart at a crossing of the loop is a frame. -/
theorem exists_isFrame [T2Space M] (h : IsKnots n R θ)
    (hc : IsBorderedCodeAt (C ∩ U) a b l p₀ edge low up P pt c z₀)
    (hW : IsStraight W b pt c s θ) (hGl : ∀ j u, G j (u, 0) = l j u)
    (hDa : ∀ i (x : closedBall (0 : ℂ) 1) (u : Circle), (x : ℂ) = u → D i x = a i u)
    {η : ℝ} (hη : IsGap n R θ η) {k : ℕ} (hk : k ≤ n) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ L : ℂ → ℝ × ℝ, IsFrame W η (θ k) (s.dir k)
      (fun z => (((c (s.pt k)).symm ((r : ℂ) * z) : ↥(C ∩ U)) : M)) L := by
  obtain ⟨-, -, hchart, hor, -⟩ := hc
  obtain ⟨htgt, hc0, hax⟩ := hchart (s.pt k)
  set e := c (s.pt k) with he
  have hη1 : η ≤ 1 / 2 := by linarith [hη.le_height]
  have hp0 : pt (s.pt k) = strip W (θ k, 0) := pt_eq_strip W hW hk
  have h00 : (0 : ℂ) ∈ e.target := htgt ▸ mem_ball_self one_pos
  set B := box η (θ k) 0 with hB
  have hBy : ∀ p ∈ B, p.2 ∈ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hBopen : IsOpen ((↑) ⁻¹' (strip W '' B) : Set ↥(C ∩ U)) :=
    isOpen_preimage_strip_image W (isOpen_Ioo.prod isOpen_Ioo) fun p hp =>
      ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hcen : (θ k, (0 : ℝ)) ∈ B :=
    ⟨⟨by linarith [hη.pos], by linarith [hη.pos]⟩, by linarith [hη.pos], by linarith [hη.pos]⟩
  -- a radius within the box
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((e.symm.continuousAt h00).preimage_mem_nhds
    (hBopen.mem_nhds (show e.symm 0 ∈ ((↑) ⁻¹' (strip W '' B) : Set ↥(C ∩ U)) by
      show ((e.symm 0 : ↥(C ∩ U)) : M) ∈ strip W '' B
      rw [hc0, hp0]
      exact ⟨_, hcen, rfl⟩)))
  set r := min ε 1 with hr
  have hr0 : 0 < r := lt_min hε one_pos
  have hin : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) 1 ∧ (r : ℂ) * z ∈ ball (0 : ℂ) ε :=
    fun z hz => by
      have : ‖(r : ℂ) * z‖ < r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.1 hz)
      exact ⟨mem_ball_zero_iff.2 (this.trans_le (min_le_right _ _)),
        mem_ball_zero_iff.2 (this.trans_le (min_le_left _ _))⟩
  set ψ : ℂ → M := fun z => ((e.symm ((r : ℂ) * z) : ↥(C ∩ U)) : M) with hψ
  let L : ℂ → ℝ × ℝ := fun z => Function.invFunOn (strip W) B (ψ z)
  have hL : ∀ z ∈ ball (0 : ℂ) 1, L z ∈ B ∧ strip W (L z) = ψ z := fun z hz => by
    have : ψ z ∈ strip W '' B := hball (hin z hz).2
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hLinv : ∀ p ∈ B, ∀ z ∈ ball (0 : ℂ) 1, strip W p = ψ z → L z = p := fun p hp z hz q =>
    injOn_strip_box W hη1 (hL z hz).1 hp ((hL z hz).2.trans q.symm)
  have hψc : ContinuousOn ψ (ball 0 1) :=
    continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.comp
      (continuous_const.mul continuous_id).continuousOn fun z hz => htgt ▸ (hin z hz).1)
  have hLc : ContinuousOn L (ball 0 1) := by
    set K := Icc (θ k - η) (θ k + η) ×ˢ Icc (-η) η with hK
    have hBK : B ⊆ K := fun p hp =>
      ⟨Ioo_subset_Icc_self hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hKi : InjOn (strip W) K := by
      rintro ⟨s', u⟩ ⟨hs, hu⟩ ⟨t, v⟩ ⟨ht, hv⟩ q
      simp only [mem_Icc] at hs hu ht hv
      obtain ⟨e1, i, e2⟩ := (strip_eq_strip_iff W ⟨by linarith [hu.1], by linarith [hu.2]⟩
        ⟨by linarith [hv.1], by linarith [hv.2]⟩).1 q
      simp only at e1 e2
      have h1 : (-1 : ℝ) < i := by linarith [hη.le_height]
      have h2 : (i : ℝ) < 1 := by linarith [hη.le_height]
      norm_cast at h1 h2
      obtain rfl : i = 0 := by omega
      simp only [Int.cast_zero, add_zero] at e2
      rw [e1, e2]
    have hcomp : ContinuousOn (Function.invFunOn (strip W) K ∘ strip W) K :=
      continuousOn_id.congr fun p hp => hKi.leftInvOn_invFunOn hp
    have hinv : ContinuousOn (Function.invFunOn (strip W) K) (strip W '' K) :=
      continuousOn_image_of_isCompact (isCompact_Icc.prod isCompact_Icc)
        (continuous_strip W).continuousOn hcomp
    refine (hinv.comp hψc fun z hz => ?_).congr fun z hz => ?_
    · exact ⟨L z, hBK (hL z hz).1, (hL z hz).2⟩
    · show L z = Function.invFunOn (strip W) K (ψ z)
      rw [← (hL z hz).2, hKi.leftInvOn_invFunOn (hBK (hL z hz).1)]
  have hinj : InjOn L (ball 0 1) := fun z hz z' hz' q => by
    have := (hL z hz).2.symm.trans ((congrArg (strip W) q).trans (hL z' hz').2)
    have h1 := e.symm.injOn (show (r : ℂ) * z ∈ e.target from htgt ▸ (hin z hz).1)
      (show (r : ℂ) * z' ∈ e.target from htgt ▸ (hin z' hz').1) (Subtype.ext this)
    exact mul_left_cancel₀ (by exact_mod_cast hr0.ne') h1
  have hemb : IsOpenEmbedding fun z : ball (0 : ℂ) 1 => L z := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 hLc)
      (fun z z' q => Subtype.ext (hinj z.2 z'.2 q)) fun V hV => ?_
    have hV' : IsOpen (Subtype.val '' V : Set ℂ) := isOpen_ball.isOpenMap_subtype_val V hV
    have hO : IsOpen (e.symm '' ((fun z => (r : ℂ) * z) '' (Subtype.val '' V))) := by
      refine e.symm.isOpen_image_of_subset_source
        ((Homeomorph.mulLeft₀ (r : ℂ) (by exact_mod_cast hr0.ne')).isOpenMap _ hV') ?_
      rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
      show (r : ℂ) * (z : ℂ) ∈ e.target
      rw [htgt]
      exact (hin z z.2).1
    obtain ⟨O, hOo, hOe⟩ := isOpen_induced_iff.1 hO
    convert ((continuous_strip W).isOpen_preimage O hOo).inter
      ((isOpen_Ioo.prod isOpen_Ioo : IsOpen B)) using 1
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, (hL z z.2).1⟩
      show strip W (L z) ∈ O
      rw [(hL z z.2).2]
      exact hOe.superset ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨hp, hpB⟩
      obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hz'⟩ :=
        hOe.subset (show (⟨strip W p, strip_mem W p⟩ : ↥(C ∩ U)) ∈ _ from hp)
      exact ⟨z, hz, hLinv p hpB z z.2 (congrArg Subtype.val hz').symm⟩
  have hL0 : L 0 = (θ k, 0) := hLinv _ hcen 0 (mem_ball_self one_pos) (by
    simp only [hψ, mul_zero]
    rw [hc0, hp0])
  -- the axes
  have hrange : L '' ball 0 1 ∈ 𝓝 (θ k, (0 : ℝ)) := by
    refine Filter.mem_of_superset
      (hemb.isOpen_range.mem_nhds ⟨⟨0, mem_ball_self one_pos⟩, hL0⟩) ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z, z.2, rfl⟩
  obtain ⟨δ, hδ, hδL⟩ := Metric.mem_nhds_iff.1 hrange
  have hnear : ∀ u v : ℝ, |u| < δ → |v| < δ →
      ∃ z ∈ ball (0 : ℂ) 1, L z = (θ k + u, v) := fun u v hu hv =>
    hδL (by simp [mem_ball, Prod.dist_eq, hu, hv])
  have hmem : ∀ z ∈ ball (0 : ℂ) 1,
      (L z).1 ∈ Ioo (θ k - η) (θ k + η) ∧ (L z).2 ∈ Icc (-1 : ℝ) 1 :=
    fun z hz => ⟨(hL z hz).1.1, hBy _ (hL z hz).1⟩
  have hne_int : ∀ z ∈ ball (0 : ℂ) 1, (∃ i : ℤ, (L z).1 + i = 0) ↔ k = 0 ∧ (L z).1 = 0 := by
    intro z hz
    obtain ⟨⟨q1, q2⟩, -⟩ := hmem z hz
    constructor
    · rintro ⟨i, hi⟩
      have h2 := hη.two_mul_le k hk
      have h3 := (h.mem_Icc (hk.trans (Nat.le_succ n))).1
      have h4 := (h.mem_Icc (Nat.succ_le_succ hk)).2
      have hz0 : i = 0 := by
        have a1 : (-1 : ℝ) < i := by linarith
        have a2 : (i : ℝ) < 1 := by linarith [hη.le_height]
        norm_cast at a1 a2
        omega
      subst hz0
      refine ⟨?_, by simpa using hi⟩
      by_contra hk0
      have := hη.two_mul_le 0 (Nat.zero_le n)
      rw [h.zero] at this
      have := h.apply_le (Nat.pos_of_ne_zero hk0) (hk.trans (Nat.le_succ n))
      simp only [Int.cast_zero, add_zero] at hi
      linarith [hη.pos]
    · rintro ⟨-, hi⟩
      exact ⟨0, by simpa using hi⟩
  have hfib : ∀ z ∈ ball (0 : ℂ) 1, L z ∈ fibres n θ ↔ 1 ≤ k ∧ (L z).1 = θ k := fun z hz =>
    h.mem_fibres_iff_of_mem hη hk (hmem z hz).1
  have haxes : ∀ z ∈ ball (0 : ℂ) 1, ((L z).2 = 0 ↔ z.im = 0) ∧ ((L z).1 = θ k ↔ z.re = 0) := by
    intro z hz
    obtain ⟨-, hy⟩ := hmem z hz
    obtain ⟨a1, a2, -, -⟩ := hax _ (hin z hz).1
    change (ψ z ∈ _ ↔ _) at a1
    change (ψ z ∈ _ ↔ _) at a2
    rw [← (hL z hz).2] at a1 a2
    have hr' : r ≠ 0 := hr0.ne'
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [if_pos s.pt_zero] at a1 a2
      rw [strip_mem_range_loop_zero_iff W hGl hy] at a1
      rw [strip_mem_range_loop_one_iff W hGl hy, hne_int z hz] at a2
      rw [h.zero]
      constructor
      · rw [a1]
        simp [hr']
      · rw [show (L z).1 = 0 ↔ 0 = 0 ∧ (L z).1 = 0 by simp, a2]
        simp [hr']
    · rw [if_neg (s.pt_ne hk1 hk)] at a1 a2
      rw [strip_mem_upper_iff W hW, hfib z hz] at a2
      have hA : strip W (L z) ∈ (⋃ i, range (a i)) ∪ ⋃ j, range (l j) ↔ (L z).2 = 0 := by
        simp only [mem_union, mem_iUnion, Fin.exists_fin_two, strip_notMem_range_alpha W hDa,
          exists_false, false_or, strip_mem_range_loop_zero_iff W hGl hy,
          strip_mem_range_loop_one_iff W hGl hy, hne_int z hz]
        exact or_iff_left fun q => absurd q.1 (by omega)
      rw [hA] at a1
      constructor
      · rw [a1]
        simp [hr']
      · rw [show (L z).1 = θ k ↔ 1 ≤ k ∧ (L z).1 = θ k from (and_iff_right hk1).symm, a2]
        simp [hr']
  -- points on the axes with known directions
  have hwit : ∀ u v : ℝ, |u| < δ → |v| < δ → ∀ i : ℂ, ∀ t : ℝ, 0 < t → t * ‖i‖ < 1 →
      strip W (θ k + u, v) = ((e.symm ((t : ℂ) * i) : ↥(C ∩ U)) : M) →
        ∃ z ∈ ball (0 : ℂ) 1, L z = (θ k + u, v) ∧ (r : ℂ) * z = t * i := by
    intro u v hu hv i t ht ht' q
    obtain ⟨z, hz, hLz⟩ := hnear u v hu hv
    refine ⟨z, hz, hLz, ?_⟩
    have : ψ z = ((e.symm ((t : ℂ) * i) : ↥(C ∩ U)) : M) := by
      rw [← (hL z hz).2, hLz, q]
    refine e.symm.injOn (show (r : ℂ) * z ∈ e.target from htgt ▸ (hin z hz).1)
      (show (t : ℂ) * i ∈ e.target from htgt ▸ mem_ball_zero_iff.2 ?_) (Subtype.ext this)
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hd := s.dir_eq k hk
  have hsign : turnSign (s.dir k) = 1 ∨ turnSign (s.dir k) = -1 := by
    unfold turnSign
    split_ifs <;> simp
  refine ⟨r, ⟨hr0, min_le_right _ _⟩, L,
    ⟨hd, hemb, fun z hz => (hL z hz).1, hL0, fun z hz => (hL z hz).2, ?_, ?_⟩⟩
  · have hlin := sign_eq_on_ball (f := fun z => (L z).1 - θ k)
      (L := turnSign (s.dir k) • Complex.reLm)
      ((continuous_fst.comp_continuousOn hLc).sub continuousOn_const)
      (fun z hz => by
        rw [sub_eq_zero, (haxes z hz).2]
        rcases hsign with q | q <;> simp [q])
      ?_ ?_ ?_
    · intro z hz
      have := hlin z hz
      simpa [sub_pos, sub_neg] using this
    · obtain ⟨δ', hδ', hfwd⟩ := hW.forward k hk
      set u := min δ δ' / 2 with hu
      have hu0 : 0 < u := by positivity
      obtain ⟨t, ht, q⟩ := hfwd u ⟨hu0, by linarith [min_le_right δ δ']⟩
      obtain ⟨z, hz, hLz, hz'⟩ := hwit u 0
        (by rw [abs_of_pos hu0]; linarith [min_le_left δ δ']) (by simpa using hδ)
        (Complex.I ^ (s.dir k).val) t ht.1 (by simpa using ht.2)
        (by rw [strip_of_mem W (by norm_num)]; exact q)
      refine ⟨z, hz, .inl ⟨?_, by simp [hLz, hu0]⟩⟩
      have h1 := congrArg Complex.re hz'
      rcases hd with q | q <;>
        simp [q, show (0 : ZMod 4).val = 0 from rfl, show (2 : ZMod 4).val = 2 from rfl] at h1 <;>
        simp [q, turnSign, show (2 : ZMod 4) ≠ 0 by decide] <;> nlinarith [ht.1]
    · obtain ⟨z, hz, hLz⟩ := hnear (δ / 2) 0 (by rw [abs_of_pos (by positivity)]; linarith)
        (by simpa using hδ)
      exact ⟨z, hz, by simp [hLz, hδ]⟩
    · obtain ⟨z, hz, hLz⟩ := hnear (-(δ / 2)) 0
        (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) (by simpa using hδ)
      exact ⟨z, hz, by simp [hLz, hδ]⟩
  · refine sign_eq_on_ball (f := fun z => (L z).2)
      (L := turnSign (s.dir k) • Complex.imLm) (continuous_snd.comp_continuousOn hLc)
      (fun z hz => by
        rw [(haxes z hz).1]
        rcases hsign with q | q <;> simp [q])
      ?_ ?_ ?_
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · obtain ⟨δ', hδ', hor'⟩ := hor
        have hw0 := W.width.1
        set v := min δ (min (1 / 2) (δ' / w)) / 2 with hv
        have hv0 : 0 < v := by positivity
        have hv1 : v < 1 := by
          linarith [min_le_right δ (min (1 / 2) (δ' / w)), min_le_left (1 / 2 : ℝ) (δ' / w)]
        have hwv : w * v < δ' := by
          have : v < δ' / w := by
            linarith [min_le_right δ (min (1 / 2) (δ' / w)), min_le_right (1 / 2 : ℝ) (δ' / w)]
          rwa [lt_div_iff₀ hw0, mul_comm] at this
        obtain ⟨t, ht, q⟩ := (hor' (w * v) ⟨mul_pos hw0 hv0, hwv⟩).2
        have hy : -v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hpt : strip W (0, -v) = l 1 (Circle.exp (2 * Real.pi * -(w * v))) := by
          rw [← hGl, strip_of_mem W hy, eq_comm, W.meet_one]
          exact ⟨by simp, rfl, by simp⟩
        obtain ⟨z, hz, hLz, hz'⟩ := hwit 0 (-v) (by simpa using hδ)
          (by rw [abs_neg, abs_of_pos hv0]; linarith [min_le_left δ (min (1 / 2) (δ' / w))])
          Complex.I t ht.1 (by simpa using ht.2)
          (by rw [h.zero, add_zero, hpt, q, he, s.pt_zero])
        refine ⟨z, hz, .inr ⟨?_, by simp [hLz, hv0]⟩⟩
        have h1 := congrArg Complex.im hz'
        simp at h1
        simp [s.dir_zero, turnSign, show (2 : ZMod 4) ≠ 0 by decide]
        nlinarith [ht.1]
      · obtain ⟨δ', hδ', hleft⟩ := hW.left k hk1 hk
        set v := min δ (min 1 δ') / 2 with hv
        have hv0 : 0 < v := by positivity
        have hy : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by
          linarith [min_le_right δ (min 1 δ'), min_le_left (1 : ℝ) δ']⟩
        obtain ⟨t, ht, q⟩ := hleft ⟨v, hy⟩ ⟨hv0, by
          show v < δ'
          linarith [min_le_right δ (min 1 δ'), min_le_right (1 : ℝ) δ']⟩
        obtain ⟨z, hz, hLz, hz'⟩ := hwit 0 v (by simpa using hδ)
          (by rw [abs_of_pos hv0]; linarith [min_le_left δ (min 1 δ')])
          (Complex.I ^ (s.dir k + 1).val) t ht.1 (by simpa using ht.2)
          (by rw [add_zero, strip_of_mem W hy]; exact q)
        refine ⟨z, hz, .inl ⟨?_, by simp [hLz, hv0]⟩⟩
        have h1 := congrArg Complex.im hz'
        rcases hd with q | q <;>
          simp [q, show (0 : ZMod 4) + 1 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
            show (1 : ZMod 4).val = 1 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_succ]
            at h1 <;>
          simp [q, turnSign, show (2 : ZMod 4) ≠ 0 by decide] <;> nlinarith [ht.1]
    · obtain ⟨z, hz, hLz⟩ := hnear 0 (δ / 2) (by simpa using hδ)
        (by rw [abs_of_pos (by positivity)]; linarith)
      exact ⟨z, hz, by simp [hLz, hδ]⟩
    · obtain ⟨z, hz, hLz⟩ := hnear 0 (-(δ / 2)) (by simpa using hδ)
        (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
      exact ⟨z, hz, by simp [hLz, hδ]⟩

end FloerTheory.BorderedUniqueness.FingerDrawing

end
