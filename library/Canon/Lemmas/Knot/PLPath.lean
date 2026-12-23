/-
Piecewise linear closed paths: break points, directions, and the curves near them.
-/
import Canon.Lemmas.Knot.NearPath
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Piecewise linear paths

A path `q : ℝ → F` is piecewise linear with break points in a set `B` if it is affine on every
interval that contains no point of `B` in its interior; the break points are supposed to be
at least `γ` apart (`Knot.IsPLPath B γ q`).  No indexing of the break points is used.

* `Knot.IsPLPath.continuous`: a piecewise linear path is continuous.
* `Knot.IsPLPath.monoRate_of_edges`: on a short interval, a rate of advance in a direction need
  only be checked on the chords that lie inside one edge.
* `Knot.IsPLPath.locDir`: an injective closed piecewise linear path advances in some direction
  on every short interval.
* `Knot.IsPLPath.exists_monoRate_quarterTurn`: if every edge of a piecewise linear path in `ℝ³`
  runs counterclockwise about the vertical axis, the path advances counterclockwise as seen
  from the points near it.
-/

open scoped InnerProductSpace

namespace Knot

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `IsPLPath B γ q` says that the path `q` is piecewise linear with break points in `B`: two
points of `B` are at least `γ` apart, and `q` is affine on every interval `[a, b]` whose interior
contains no point of `B`. -/
def IsPLPath (B : Set ℝ) (γ : ℝ) (q : ℝ → E) : Prop :=
  (∀ b ∈ B, ∀ b' ∈ B, b < b' → γ ≤ b' - b) ∧
    ∀ a b, a < b → Set.Ioo a b ∩ B = ∅ →
      ∀ x ∈ Set.Icc a b, q x = q a + ((x - a) / (b - a)) • (q b - q a)

/-- The gap of a piecewise linear path may be decreased. -/
theorem IsPLPath.mono {B : Set ℝ} {γ γ' : ℝ} {q : ℝ → E} (h : IsPLPath B γ q) (hγ : γ' ≤ γ) :
    IsPLPath B γ' q :=
  ⟨fun b hb b' hb' hbb' => hγ.trans (h.1 b hb b' hb' hbb'), h.2⟩

/-- The chord of a piecewise linear path between two parameters of one edge is the corresponding
fraction of the edge. -/
theorem IsPLPath.chord {B : Set ℝ} {γ : ℝ} {q : ℝ → E} (h : IsPLPath B γ q) {a b x y : ℝ}
    (hab : a < b) (hfree : Set.Ioo a b ∩ B = ∅) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    q y - q x = ((y - x) / (b - a)) • (q b - q a) := by
  rw [h.2 a b hab hfree y ⟨hx.trans hxy, hy⟩, h.2 a b hab hfree x ⟨hx, hxy.trans hy⟩,
    add_sub_add_left_eq_sub, ← sub_smul]
  congr 1
  ring

/-- There is no break point within the gap to the left of a break point. -/
theorem IsPLPath.inter_eq_empty_left {B : Set ℝ} {γ : ℝ} {q : ℝ → E} (h : IsPLPath B γ q) {c : ℝ}
    (hc : c ∈ B) {a : ℝ} (hac : c - γ ≤ a) : Set.Ioo a c ∩ B = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hxB
  have := h.1 x hxB c hc hx.2
  linarith [hx.1]

/-- There is no break point within the gap to the right of a break point. -/
theorem IsPLPath.inter_eq_empty_right {B : Set ℝ} {γ : ℝ} {q : ℝ → E} (h : IsPLPath B γ q)
    {c : ℝ} (hc : c ∈ B) {b : ℝ} (hcb : b ≤ c + γ) : Set.Ioo c b ∩ B = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hxB
  have := h.1 c hc x hxB hx.1
  linarith [hx.2]

/-- An interval shorter than the gap that has a break point in its interior has no other break
point in its interior: the two parts cut off by the break point are free of break points. -/
theorem IsPLPath.exists_split {B : Set ℝ} {γ : ℝ} {q : ℝ → E} (h : IsPLPath B γ q) {a b : ℝ}
    (hlen : b - a ≤ γ) (hB : Set.Ioo a b ∩ B ≠ ∅) :
    ∃ c ∈ B, a < c ∧ c < b ∧ Set.Ioo a c ∩ B = ∅ ∧ Set.Ioo c b ∩ B = ∅ := by
  obtain ⟨c, ⟨hac, hcb⟩, hcB⟩ := Set.nonempty_iff_ne_empty.2 hB
  exact ⟨c, hcB, hac, hcb, h.inter_eq_empty_left hcB (by linarith),
    h.inter_eq_empty_right hcB (by linarith)⟩

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A piecewise linear path with a positive gap between its break points is continuous. -/
theorem IsPLPath.continuous {B : Set ℝ} {γ : ℝ} {q : ℝ → E} (h : IsPLPath B γ q) (hγ : 0 < γ) :
    Continuous q := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · -- an interval free of break points to the left of `x`
    obtain ⟨a, hax, hfree⟩ : ∃ a, a < x ∧ Set.Ioo a x ∩ B = ∅ := by
      by_cases hB : Set.Ioo (x - γ) x ∩ B = ∅
      · exact ⟨x - γ, by linarith, hB⟩
      · obtain ⟨c, _, _, hcx, _, hc⟩ := h.exists_split (by linarith) hB
        exact ⟨c, hcx, hc⟩
    have hcont : ContinuousWithinAt (fun y => q a + ((y - a) / (x - a)) • (q x - q a))
        (Set.Iic x) x := by
      apply Continuous.continuousWithinAt
      fun_prop
    refine hcont.congr_of_eventuallyEq ?_ (h.2 a x hax hfree x ⟨hax.le, le_rfl⟩)
    filter_upwards [Ioc_mem_nhdsLE hax] with y hy
    exact h.2 a x hax hfree y ⟨hy.1.le, hy.2⟩
  · obtain ⟨b, hxb, hfree⟩ : ∃ b, x < b ∧ Set.Ioo x b ∩ B = ∅ := by
      by_cases hB : Set.Ioo x (x + γ) ∩ B = ∅
      · exact ⟨x + γ, by linarith, hB⟩
      · obtain ⟨c, _, hxc, _, hc, _⟩ := h.exists_split (by linarith) hB
        exact ⟨c, hxc, hc⟩
    have hcont : ContinuousWithinAt (fun y => q x + ((y - x) / (b - x)) • (q b - q x))
        (Set.Ici x) x := by
      apply Continuous.continuousWithinAt
      fun_prop
    refine hcont.congr_of_eventuallyEq ?_ (h.2 x b hxb hfree x ⟨le_rfl, hxb.le⟩)
    filter_upwards [Ico_mem_nhdsGE hxb] with y hy
    exact h.2 x b hxb hfree y ⟨hy.1, hy.2.le⟩

/-- On an interval shorter than the gap, a bound for the speed of a piecewise linear path need
only be checked on the chords that lie inside one edge. -/
theorem IsPLPath.norm_sub_le_of_edges {B : Set ℝ} {γ : ℝ} {q : ℝ → E} (h : IsPLPath B γ q)
    {C lo hi : ℝ} (hlen : hi - lo ≤ γ)
    (hedge : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → Set.Ioo a b ∩ B = ∅ → ‖q b - q a‖ ≤ C * (b - a))
    {a b : ℝ} (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) : ‖q b - q a‖ ≤ C * (b - a) := by
  by_cases hB : Set.Ioo a b ∩ B = ∅
  · exact hedge a b ha hab hb hB
  · obtain ⟨c, _, hac, hcb, h1, h2⟩ := h.exists_split (by linarith) hB
    have e : q b - q a = (q b - q c) + (q c - q a) := by abel
    rw [e]
    calc ‖(q b - q c) + (q c - q a)‖ ≤ ‖q b - q c‖ + ‖q c - q a‖ := norm_add_le _ _
      _ ≤ C * (b - c) + C * (c - a) :=
          add_le_add (hedge c b (by linarith) hcb.le hb h2) (hedge a c ha hac.le (by linarith) h1)
      _ = C * (b - a) := by ring

end Normed

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- On an interval shorter than the gap, a rate of advance of a piecewise linear path in a
direction need only be checked on the chords that lie inside one edge. -/
theorem IsPLPath.monoRate_of_edges {B : Set ℝ} {γ : ℝ} {q : ℝ → F} (h : IsPLPath B γ q)
    {w : F} {m lo hi : ℝ} (hlen : hi - lo ≤ γ)
    (hedge : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → Set.Ioo a b ∩ B = ∅ →
      m * (b - a) ≤ ⟪q b - q a, w⟫_ℝ) : MonoRate q w m lo hi := by
  intro a b ha hab hb
  by_cases hB : Set.Ioo a b ∩ B = ∅
  · exact hedge a b ha hab hb hB
  · obtain ⟨c, _, hac, hcb, h1, h2⟩ := h.exists_split (by linarith) hB
    have e : q b - q a = (q b - q c) + (q c - q a) := by abel
    rw [e, inner_add_left]
    have := hedge c b (by linarith) hcb.le hb h2
    have := hedge a c ha hac.le (by linarith) h1
    linarith

/-- **An injective piecewise linear closed path is locally directed.**  Let `q` be a piecewise
linear path of period `2π` that takes the same value at two parameters only if they differ by a
multiple of the period, with gap `γ < π` between its break points.  Then on every interval of
length `γ / 2` the path advances at a positive rate in some direction: the interval meets at most
two edges, and two consecutive edges of an injective path do not point in opposite directions. -/
theorem IsPLPath.locDir {B : Set ℝ} {γ : ℝ} {q : ℝ → F} (h : IsPLPath B γ q) (hγ : 0 < γ)
    (hγπ : γ < Real.pi) (hinj : ∀ s t, q s = q t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    LocDir q (γ / 2) := by
  have hπ := Real.pi_pos
  have hne : ∀ s t, s < t → t - s < 2 * Real.pi → q s ≠ q t := by
    intro s t hst hlt heq
    obtain ⟨k, hk⟩ := hinj s t heq
    have h1 : (k : ℝ) * (2 * Real.pi) < 0 := by rw [← hk]; linarith
    have h2 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by rw [← hk]; linarith
    have h3 : (k : ℝ) < 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    have h4 : (-1 : ℝ) < k := by
      by_contra hc
      push Not at hc
      nlinarith
    have h5 : k < 0 := by exact_mod_cast h3
    have h6 : -1 < k := by exact_mod_cast h4
    omega
  intro s
  by_cases hB : Set.Ioo s (s + γ / 2) ∩ B = ∅
  · -- the interval lies in one edge
    have he0 : q (s + γ / 2) - q s ≠ 0 :=
      sub_ne_zero.2 (hne s (s + γ / 2) (by linarith) (by linarith)).symm
    refine ⟨q (s + γ / 2) - q s, ‖q (s + γ / 2) - q s‖ ^ 2 / (γ / 2), by positivity,
      fun a b ha hab hb => ?_⟩
    have hch := h.chord (by linarith : s < s + γ / 2) hB ha hab hb
    rw [hch, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have e : s + γ / 2 - s = γ / 2 := by ring
    rw [e]
    apply le_of_eq
    field_simp
  · -- the interval contains a break point `c`, and lies in the two edges at `c`
    obtain ⟨c, ⟨hsc, hcs⟩, hcB⟩ := Set.nonempty_iff_ne_empty.2 hB
    have hfl : Set.Ioo (c - γ) c ∩ B = ∅ := h.inter_eq_empty_left hcB le_rfl
    have hfr : Set.Ioo c (c + γ) ∩ B = ∅ := h.inter_eq_empty_right hcB le_rfl
    set e₁ := q c - q (c - γ) with he₁
    set e₂ := q (c + γ) - q c with he₂
    have he₁0 : e₁ ≠ 0 := sub_ne_zero.2 (hne (c - γ) c (by linarith) (by linarith)).symm
    have he₂0 : e₂ ≠ 0 := sub_ne_zero.2 (hne c (c + γ) (by linarith) (by linarith)).symm
    have hn₁ : 0 < ‖e₁‖ := norm_pos_iff.2 he₁0
    have hn₂ : 0 < ‖e₂‖ := norm_pos_iff.2 he₂0
    have hL : ∀ u, 0 ≤ u → u ≤ 1 → q (c - u * γ) = q c - u • e₁ := by
      intro u hu0 hu1
      have hch := h.chord (by linarith : c - γ < c) hfl (by nlinarith : c - γ ≤ c - u * γ)
        (by nlinarith : c - u * γ ≤ c) le_rfl
      have e : (c - (c - u * γ)) / (c - (c - γ)) = u := by
        rw [show c - (c - u * γ) = u * γ by ring, show c - (c - γ) = γ by ring]
        exact mul_div_cancel_right₀ u hγ.ne'
      rw [e] at hch
      rw [← hch]
      abel
    have hR : ∀ u, 0 ≤ u → u ≤ 1 → q (c + u * γ) = q c + u • e₂ := by
      intro u hu0 hu1
      have hch := h.chord (by linarith : c < c + γ) hfr le_rfl (by nlinarith : c ≤ c + u * γ)
        (by nlinarith : c + u * γ ≤ c + γ)
      have e : (c + u * γ - c) / (c + γ - c) = u := by
        rw [show c + u * γ - c = u * γ by ring, show c + γ - c = γ by ring]
        exact mul_div_cancel_right₀ u hγ.ne'
      rw [e] at hch
      rw [← hch]
      abel
    have hanti : -(‖e₁‖ * ‖e₂‖) < ⟪e₁, e₂⟫_ℝ := by
      have hcs := neg_le_of_abs_le (abs_real_inner_le_norm e₁ e₂)
      rcases hcs.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hz : ‖e₂‖ • e₁ + ‖e₁‖ • e₂ = 0 := by
          rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq_real, norm_smul, norm_smul,
            real_inner_smul_left, real_inner_smul_right, ← heq]
          simp only [Real.norm_eq_abs, abs_norm]
          ring
        have hM : 0 < max ‖e₁‖ ‖e₂‖ := lt_max_of_lt_left hn₁
        have hu₁ : ‖e₂‖ / max ‖e₁‖ ‖e₂‖ ≤ 1 := (div_le_one hM).2 (le_max_right _ _)
        have hu₂ : ‖e₁‖ / max ‖e₁‖ ‖e₂‖ ≤ 1 := (div_le_one hM).2 (le_max_left _ _)
        have hp₁ : 0 < ‖e₂‖ / max ‖e₁‖ ‖e₂‖ := div_pos hn₂ hM
        have hp₂ : 0 < ‖e₁‖ / max ‖e₁‖ ‖e₂‖ := div_pos hn₁ hM
        refine hne (c - ‖e₂‖ / max ‖e₁‖ ‖e₂‖ * γ) (c + ‖e₁‖ / max ‖e₁‖ ‖e₂‖ * γ) ?_ ?_ ?_
        · nlinarith [mul_pos hp₁ hγ, mul_pos hp₂ hγ]
        · nlinarith [mul_pos hp₁ hγ, mul_pos hp₂ hγ]
        · rw [hL _ hp₁.le hu₁, hR _ hp₂.le hu₂]
          have : (‖e₂‖ / max ‖e₁‖ ‖e₂‖) • e₁ + (‖e₁‖ / max ‖e₁‖ ‖e₂‖) • e₂ = 0 := by
            rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, hz, smul_zero]
          rw [sub_eq_add_neg, add_left_cancel_iff, neg_eq_iff_add_eq_zero]
          exact this
    set w := ‖e₂‖ • e₁ + ‖e₁‖ • e₂ with hw
    have hw₁ : 0 < ⟪e₁, w⟫_ℝ := by
      rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      nlinarith
    have hw₂ : 0 < ⟪e₂, w⟫_ℝ := by
      rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm e₁ e₂]
      nlinarith
    refine ⟨w, min ⟪e₁, w⟫_ℝ ⟪e₂, w⟫_ℝ / γ, div_pos (lt_min hw₁ hw₂) hγ, ?_⟩
    refine h.monoRate_of_edges (by linarith) (fun a b ha hab hb hfree => ?_)
    have hcab : b ≤ c ∨ c ≤ a := by
      by_contra hcon
      push Not at hcon
      have hmem : c ∈ Set.Ioo a b ∩ B := ⟨⟨hcon.2, hcon.1⟩, hcB⟩
      rw [hfree] at hmem
      exact hmem
    have hba : 0 ≤ b - a := by linarith
    rcases hcab with hbc | hca
    · have hch := h.chord (by linarith : c - γ < c) hfl (by linarith : c - γ ≤ a) hab hbc
      rw [hch, real_inner_smul_left]
      have e : c - (c - γ) = γ := by ring
      rw [e, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (b - a)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hba) hγ.le
    · have hch := h.chord (by linarith : c < c + γ) hfr hca hab (by linarith : b ≤ c + γ)
      rw [hch, real_inner_smul_left]
      have e : c + γ - c = γ := by ring
      rw [e, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (b - a)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hba) hγ.le

section Axis

/-- The quarter turn about the vertical axis of `ℝ³`, followed by the projection to the horizontal
plane: the inner product of `y` with `quarterTurn x` is the angular momentum
`x 0 * y 1 - x 1 * y 0` of the velocity `y` at the position `x` about the vertical axis. -/
noncomputable def quarterTurn (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-x 1, x 0, 0]

/-- The inner product with a quarter turn is the angular momentum about the vertical axis. -/
theorem inner_quarterTurn (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪y, quarterTurn x⟫_ℝ = x 0 * y 1 - x 1 * y 0 := by
  simp [quarterTurn, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The quarter turn does not increase the norm. -/
theorem norm_quarterTurn_le (x : EuclideanSpace ℝ (Fin 3)) : ‖quarterTurn x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [quarterTurn, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [sq_nonneg (x 2)]

/-- The angular momentum about the vertical axis is bounded by the product of the norms. -/
theorem abs_angular_le (u v : EuclideanSpace ℝ (Fin 3)) :
    |u 0 * v 1 - u 1 * v 0| ≤ ‖u‖ * ‖v‖ := by
  rw [← inner_quarterTurn]
  calc |⟪v, quarterTurn u⟫_ℝ| ≤ ‖v‖ * ‖quarterTurn u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * ‖u‖ := mul_le_mul_of_nonneg_left (norm_quarterTurn_le u) (norm_nonneg _)
    _ = ‖u‖ * ‖v‖ := mul_comm _ _

/-- **A braided polygon advances counterclockwise as seen from the points near it.**  Let `q`
be a piecewise linear path in `ℝ³` all of whose edges run counterclockwise about the vertical
axis, at a rate bounded below (`μ`), with bounded speed (`C`).  Then for every point `X` close
enough to a point `q x` of the path, the path advances at the rate `μ / 2` in the direction of
the quarter turn of `X` on a short interval around `x`. -/
theorem IsPLPath.exists_monoRate_quarterTurn {B : Set ℝ} {γ : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsPLPath B γ q) (hγ : 0 < γ) {μ C : ℝ} (hμ : 0 < μ)
    (hpos : ∀ a b, a ≤ b → Set.Ioo a b ∩ B = ∅ →
      μ * (b - a) ≤ (q a) 0 * (q b) 1 - (q a) 1 * (q b) 0)
    (hlip : ∀ a b, a ≤ b → Set.Ioo a b ∩ B = ∅ → ‖q b - q a‖ ≤ C * (b - a)) :
    ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ (x : ℝ) (X : EuclideanSpace ℝ (Fin 3)), ‖X - q x‖ ≤ ε →
      MonoRate q (quarterTurn X) (μ / 2) (x - ρ) (x + ρ) := by
  set C' := |C| + 1 with hC'
  have hC'1 : 1 ≤ C' := by
    have := abs_nonneg C
    linarith
  have hC'0 : 0 < C' := by linarith
  have hlip' : ∀ a b, a ≤ b → Set.Ioo a b ∩ B = ∅ → ‖q b - q a‖ ≤ C' * (b - a) := by
    intro a b hab hfree
    refine (hlip a b hab hfree).trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hab))
    have := le_abs_self C
    linarith
  have hρ : 0 < min (γ / 4) (μ / (4 * C' ^ 2)) := lt_min (by linarith) (by positivity)
  have hε : 0 < μ / (4 * C') := by positivity
  refine ⟨min (γ / 4) (μ / (4 * C' ^ 2)), hρ, μ / (4 * C'), hε, fun x X hclose => ?_⟩
  set ρ := min (γ / 4) (μ / (4 * C' ^ 2)) with hρdef
  have hργ : ρ ≤ γ / 4 := min_le_left _ _
  have hρμ : ρ ≤ μ / (4 * C' ^ 2) := min_le_right _ _
  have hlen : x + ρ - (x - ρ) ≤ γ := by linarith
  refine h.monoRate_of_edges hlen (fun a b ha hab hb hfree => ?_)
  rw [inner_quarterTurn]
  -- the point `X` is close to `q a`
  have hxa : ‖q x - q a‖ ≤ C' * ρ := by
    rcases le_total a x with hax | hxa
    · refine (h.norm_sub_le_of_edges hlen (fun a b _ hab _ hf => hlip' a b hab hf) ha hax
        (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) hC'0.le
    · rw [norm_sub_rev]
      refine (h.norm_sub_le_of_edges hlen (fun a b _ hab _ hf => hlip' a b hab hf)
        (by linarith) hxa (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) hC'0.le
  have hu : ‖X - q a‖ ≤ μ / (4 * C') + C' * ρ := by
    have e : X - q a = (X - q x) + (q x - q a) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hclose hxa)
  have hd : ‖q b - q a‖ ≤ C' * (b - a) := hlip' a b hab hfree
  have herr := abs_angular_le (X - q a) (q b - q a)
  have hmain := hpos a b hab hfree
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hprod : ‖X - q a‖ * ‖q b - q a‖ ≤ (μ / (4 * C') + C' * ρ) * (C' * (b - a)) :=
    mul_le_mul hu hd (norm_nonneg _) (by positivity)
  have hsmall : (μ / (4 * C') + C' * ρ) * C' ≤ μ / 2 := by
    have h1 : μ / (4 * C') * C' = μ / 4 := by
      field_simp
    have h2 : C' * ρ * C' ≤ μ / 4 := by
      have : C' * ρ * C' = C' ^ 2 * ρ := by ring
      rw [this]
      calc C' ^ 2 * ρ ≤ C' ^ 2 * (μ / (4 * C' ^ 2)) :=
            mul_le_mul_of_nonneg_left hρμ (by positivity)
        _ = μ / 4 := by
            field_simp
    linarith [add_mul (μ / (4 * C')) (C' * ρ) C']
  have hexp : X 0 * (q b - q a) 1 - X 1 * (q b - q a) 0 =
      ((q a) 0 * (q b) 1 - (q a) 1 * (q b) 0) +
        ((X - q a) 0 * (q b - q a) 1 - (X - q a) 1 * (q b - q a) 0) := by
    simp only [PiLp.sub_apply]
    ring
  rw [hexp]
  have hneg := neg_le_of_abs_le herr
  have hfin : (μ / (4 * C') + C' * ρ) * (C' * (b - a)) ≤ μ / 2 * (b - a) := by
    have := mul_le_mul_of_nonneg_right hsmall hba
    linarith [mul_assoc (μ / (4 * C') + C' * ρ) C' (b - a)]
  linarith

end Axis

end Knot
