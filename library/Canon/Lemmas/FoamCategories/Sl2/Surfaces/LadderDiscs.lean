/-
Discs round drawn ladders.
-/
import Canon.Lemmas.FloerLinks.OneLine.Seams
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Levels

/-!
# Discs round drawn ladders

A ladder is drawn in rows of bricks, and its uprights go straight on for some rows above and below.
A strictly convex disc round the rows meets every upright between two grid points and nothing else
of what lies outside.  So the web in such a disc depends only on the heights in the ladder, and what
is not in the disc depends only on the heights outside.

* `FoamCat.Sl2.IsLadderDisc`, `FoamCat.Sl2.exists_isLadderDisc`: discs round a ladder.
* `FoamCat.Sl2.IsStraight`: the uprights go straight on.
* `FoamCat.Sl2.SameRows`: webs that are the same in these rows.
* `FoamCat.Sl2.IsSurrounding`: two ladders in the same surroundings.
* `FoamCat.Sl2.IsStraight.isArcEnd`, `FoamCat.Sl2.IsStraight.isClearOutside`: the segments are in
  the disc or outside.
* `FoamCat.Sl2.IsStraight.innerSegments_eq`, `FoamCat.Sl2.outerSegments_eq`: the segments in the
  disc and those outside.
* `FoamCat.Sl2.webSupport_sdiff_eq`: the points off the interior of the disc.
-/

open PresentedBicategory GlFoam GlFoam.Brick FloerLinks.OneLine
open Finsupp (single)

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m L a k : ℕ} {ℓ : Labels m} {p q : Rows m} {U : Set (ℝ × ℝ)} {H₀ H G : ℤ × ℤ →₀ ℤ}

/-- `U` is a disc round a ladder with `L` rows whose uprights go straight on for `a` rows above and
below: it is strictly convex, contains the bricks between the rungs, and meets every upright between
two grid points. -/
structure IsLadderDisc (m L a : ℕ) (U : Set (ℝ × ℝ)) : Prop where
  /-- The disc is strictly convex. -/
  strictConvex : StrictConvex ℝ U
  /-- The disc is closed. -/
  isClosed : IsClosed U
  /-- The rows of the ladder are in the disc. -/
  rows_subset : ∀ x y : ℝ, 1 ≤ x → x ≤ m → -1 ≤ y - x → y - x ≤ 2 * L → (x, y) ∈ U
  /-- The disc does not reach beyond the straight uprights. -/
  subset : ∀ x y : ℝ, (x, y) ∈ U → 0 < x ∧ x < m + 1 ∧ -2 * a ≤ y - x ∧ y - x ≤ 2 * (L + a) - 1
  /-- The disc meets every upright between two grid points. -/
  upright : ∀ i : ℤ, 1 ≤ i → i ≤ m → ∃ y y' : ℤ, ∀ t : ℝ, ((i : ℝ), t) ∈ U ↔ y ≤ t ∧ t ≤ y'

/-- The uprights of a ladder with `L` rows go straight on for `a` rows above and below, and nothing
else is attached to them there. -/
structure IsStraight (m L a : ℕ) (H : ℤ × ℤ →₀ ℤ) : Prop where
  /-- Nothing is attached to the first upright on its left. -/
  left : ∀ j : ℤ, -a ≤ j → j ≤ L + a → H (0, j) = H (0, 0)
  /-- Nothing is attached to the last upright on its right. -/
  right : ∀ j : ℤ, -a ≤ j → j ≤ L + a → H (m, j) = H (m, 0)
  /-- Nothing changes above the ladder. -/
  above : ∀ i j : ℤ, 0 ≤ i → i ≤ m → -a ≤ j → j ≤ 0 → H (i, j) = H (i, 0)
  /-- Nothing changes below the ladder. -/
  below : ∀ i j : ℤ, 0 ≤ i → i ≤ m → L ≤ j → j ≤ L + a → H (i, j) = H (i, L)

/-- The webs of `H₀` and `H` show the ladders with the rows `p` and `q` and are the same outside,
where the uprights go straight on for `a` rows above and below. -/
structure IsSurrounding (ℓ : Labels m) (p q : Rows m) (a : ℕ) (H₀ H : ℤ × ℤ →₀ ℤ) : Prop where
  /-- The lower web shows the first ladder. -/
  shows : Shows ℓ p H₀
  /-- The upper web shows the second ladder. -/
  showsTop : Shows ℓ q H
  /-- The webs are the same outside. -/
  agree : AgreeOutside m p.length H₀ H
  /-- Nothing changes above the ladder. -/
  above : ∀ i j : ℤ, 0 ≤ i → i ≤ m → -a ≤ j → j ≤ 0 → H₀ (i, j) = H₀ (i, 0)
  /-- Nothing changes below the ladder. -/
  below : ∀ i j : ℤ, 0 ≤ i → i ≤ m → p.length ≤ j → j ≤ p.length + a → H₀ (i, j) = H₀ (i, p.length)

/-- **Every ladder has a disc** round it. -/
theorem exists_isLadderDisc (m L : ℕ) : ∃ (a : ℕ) (U : Set (ℝ × ℝ)), IsLadderDisc m L a U := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, ∅, strictConvex_empty, isClosed_empty,
      fun x y h h' => absurd (h.trans h') (by norm_num), fun _ _ h => h.elim,
      fun i h h' => by omega⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- the disc lies between two parabolas
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ x, f x = (2 * L + 1) * ((x - 1) * (x - m)) := ⟨_, fun _ => rfl⟩
  have hcont : Continuous f := by
    rw [funext hf]
    fun_prop
  have hlo : Continuous fun z : ℝ × ℝ => f z.1 - 1 := by fun_prop
  have hmid : Continuous fun z : ℝ × ℝ => z.2 - z.1 := by fun_prop
  have hhi : Continuous fun z : ℝ × ℝ => 2 * L - f z.1 := by fun_prop
  have hconv : ∀ x x' r s : ℝ, r + s = 1 →
      f (r * x + s * x') = r * f x + s * f x' - (2 * L + 1) * (r * s * (x - x') ^ 2) :=
    fun x x' r s h => by
      obtain rfl : s = 1 - r := by linarith
      simp only [hf]
      ring
  refine ⟨(2 * L + 1) * m ^ 2 + 1, {z | f z.1 - 1 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ 2 * L - f z.1},
    ?_, ?_, fun x y h₁ h₂ h₃ h₄ => ?_, fun x y ⟨h₁, h₂⟩ => ?_, fun i _ _ => ?_⟩
  · rintro ⟨x, y⟩ ⟨h₁, h₂⟩ ⟨x', y'⟩ ⟨h₁', h₂'⟩ hne r s hr hs hrs
    have hsub : {z : ℝ × ℝ | f z.1 - 1 < z.2 - z.1} ∩ {z | z.2 - z.1 < 2 * L - f z.1} ⊆
        {z | f z.1 - 1 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ 2 * L - f z.1} :=
      fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    refine interior_maximal hsub ((isOpen_lt hlo hmid).inter (isOpen_lt hmid hhi)) ?_
    simp only at h₁ h₂ h₁' h₂'
    have e := hconv x x' r s hrs
    change f (r * x + s * x') - 1 < r * y + s * y' - (r * x + s * x') ∧
      r * y + s * y' - (r * x + s * x') < 2 * L - f (r * x + s * x')
    rw [e]
    have m₁ := mul_le_mul_of_nonneg_left h₁ hr.le
    have m₂ := mul_le_mul_of_nonneg_left h₂ hr.le
    have m₁' := mul_le_mul_of_nonneg_left h₁' hs.le
    have m₂' := mul_le_mul_of_nonneg_left h₂' hs.le
    by_cases hx : x = x'
    · subst hx
      have hy : y ≠ y' := fun h => hne (by rw [h])
      obtain rfl : s = 1 - r := by linarith
      rcases hy.lt_or_gt with h | h
      · have := mul_lt_mul_of_pos_left h hr
        have := mul_lt_mul_of_pos_left h hs
        constructor <;> nlinarith
      · have := mul_lt_mul_of_pos_left h hr
        have := mul_lt_mul_of_pos_left h hs
        constructor <;> nlinarith
    · have hpos : 0 < (2 * L + 1) * (r * s * (x - x') ^ 2) := by
        have := sub_ne_zero.2 hx
        positivity
      obtain rfl : s = 1 - r := by linarith
      constructor <;> linarith
  · exact (isClosed_le hlo hmid).inter (isClosed_le hmid hhi)
  · have : f x ≤ 0 := by
      rw [hf]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    exact ⟨by linarith, by linarith⟩
  · simp only at h₁ h₂
    have h₃ : (x - 1) * (x - m) ≤ 1 / 2 := by
      have : 0 < (2 * (L : ℝ) + 1) := by positivity
      have h : (2 * (L : ℝ) + 1) * ((x - 1) * (x - m)) ≤ (2 * L + 1) * (1 / 2) := by
        rw [← hf]
        linarith
      exact le_of_mul_le_mul_left h this
    have h₄ : 0 < x := by
      by_contra! h
      nlinarith
    have h₅ : x < m + 1 := by
      by_contra! h
      nlinarith
    have h₆ : -((2 * L + 1) * m ^ 2) ≤ f x := by
      rw [hf, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h₇ : 0 ≤ (2 * (L : ℝ) + 1) * m ^ 2 := by positivity
    push_cast
    exact ⟨h₄, h₅, by linarith, by linarith⟩
  · refine ⟨i + (2 * L + 1) * ((i - 1) * (i - m)) - 1,
      i + 2 * L - (2 * L + 1) * ((i - 1) * (i - m)), fun t => ?_⟩
    simp only [Set.mem_ofPred_eq, hf]
    push_cast
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- What lies outside a ladder does not see how the web continues in it. -/
theorem IsStraight.congr (h : IsStraight m L a H₀) (e : AgreeOutside m L H₀ H) :
    IsStraight m L a H where
  left j hj hj' := by rw [e 0 j (by omega), e 0 0 (by omega), h.left j hj hj']
  right j hj hj' := by rw [e m j (by omega), e m 0 (by omega), h.right j hj hj']
  above i j hi hi' hj hj' := by
    rw [e i j (by omega), e i 0 (by omega), h.above i j hi hi' hj hj']
  below i j hi hi' hj hj' := by
    rw [e i j (by omega), e i L (by omega), h.below i j hi hi' hj hj']

/-- The heights on the two sides of a ladder are constant. -/
theorem Shows.side_eq (h : Shows ℓ p H) {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ p.length) :
    H (0, j) = H (0, 0) ∧ H (m, j) = H (m, 0) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  clear hj
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h₀, h₁⟩ := ih (by omega)
    have hp : p = p.take j ++ p[j] :: p.drop (j + 1) := by simp
    have hl : (p.take j).length = j := by simp; omega
    rw [hp] at h
    have e₀ := h.sub_row (i := 0) (by simp)
    have e₁ := h.sub_row (i := m) le_rfl
    rw [hl] at e₀ e₁
    have key : ∀ i : ℕ, i = 0 ∨ i = m → (p[j].elim 0 fun r : Rung m =>
        if i = (r.step.2 : ℕ) + 1 then (r.step.1 : ℤ) * r.label else 0) = 0 := fun i hi => by
      cases p[j] with
      | none => rfl
      | some r => exact if_neg (by omega)
    rw [key _ (by simp)] at e₀ e₁
    push_cast at e₀ ⊢
    exact ⟨by omega, by omega⟩

/-- The uprights of the lower web go straight on. -/
theorem IsSurrounding.isStraight (h : IsSurrounding ℓ p q a H₀ H) :
    IsStraight m p.length a H₀ := by
  have side : ∀ j : ℤ, -a ≤ j → j ≤ p.length + a → H₀ (0, j) = H₀ (0, 0) ∧
      H₀ (m, j) = H₀ (m, 0) := fun j hj hj' => by
    rcases le_total j 0 with h0 | h0
    · exact ⟨h.above 0 j le_rfl (by simp) hj h0, h.above m j (by simp) le_rfl hj h0⟩
    rcases le_total j p.length with h1 | h1
    · exact h.shows.side_eq h0 h1
    · have e := h.shows.side_eq (j := p.length) (by simp) le_rfl
      rw [h.below 0 j le_rfl (by simp) h1 hj', h.below m j (by simp) le_rfl h1 hj']
      exact e
  exact ⟨fun j hj hj' => (side j hj hj').1, fun j hj hj' => (side j hj hj').2, h.above, h.below⟩

/-- The uprights of the upper web go straight on. -/
theorem IsSurrounding.isStraight_top (h : IsSurrounding ℓ p q a H₀ H) :
    IsStraight m p.length a H :=
  h.isStraight.congr h.agree

/-- The grid points of the ladder are in the disc. -/
theorem IsLadderDisc.point_mem (hU : IsLadderDisc m L a U) {x y : ℤ} (h₁ : 1 ≤ x) (h₂ : x ≤ m)
    (h₃ : -1 ≤ y - x) (h₄ : y - x ≤ 2 * L) : point (x, y) ∈ U :=
  hU.rows_subset x y (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃)
    (by exact_mod_cast h₄)

/-- The grid points between two other grid points of the ladder are inside the disc. -/
theorem IsLadderDisc.point_mem_interior (hU : IsLadderDisc m L a U) {x y : ℤ} (h₁ : 1 ≤ x)
    (h₂ : x ≤ m) (h₃ : 0 ≤ y - x) (h₄ : y - x ≤ 2 * L - 1) : point (x, y) ∈ interior U := by
  have := hU.strictConvex (hU.point_mem h₁ h₂ (y := y - 1) (by omega) (by omega))
    (hU.point_mem h₁ h₂ (y := y + 1) (by omega) (by omega))
    (fun e => absurd (point_injective e) (by simp; omega)) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  convert this
  ext <;> simp [point] <;> ring

/-- The bounds of the disc at grid points. -/
theorem IsLadderDisc.bounds (hU : IsLadderDisc m L a U) {x y : ℤ} (h : point (x, y) ∈ U) :
    0 < x ∧ x < m + 1 ∧ -2 * a ≤ y - x ∧ y - x ≤ 2 * (L + a) - 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hU.subset x y h
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃, by exact_mod_cast h₄⟩

/-- Each side of a brick of the ladder is inside the disc. -/
theorem IsLadderDisc.mem_of_brick (hU : IsLadderDisc m L a U) {s : Segment} {b : ℤ × ℤ}
    (hb : leftBrick s = b ∨ rightBrick s = b) (h : 0 < b.1 ∧ b.1 < m ∧ 0 < b.2 ∧ b.2 < L) :
    point (start s) ∈ interior U ∧ point (finish s) ∈ interior U := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  match k, hb with
  | 0, hb | 1, hb | 2, hb =>
    constructor <;> rcases hb with rfl | rfl <;> simp only [leftBrick, rightBrick] at h <;>
      apply hU.point_mem_interior <;> omega

/-- A horizontal segment of the web is a rung of the ladder or off the disc. -/
theorem IsStraight.cases (h : IsStraight m L a H) {i j : ℤ} (hs : jump H ((i, j), 0) ≠ 0) :
    (1 ≤ i ∧ i + 1 ≤ m ∧ 1 ≤ j ∧ j ≤ L) ∨ i < 0 ∨ m < i ∨ j ≤ -a ∨ L + a < j := by
  by_contra! hc
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hc
  refine hs (sub_eq_zero.2 ?_)
  simp only [leftBrick, rightBrick]
  rcases le_or_gt j 0 with hj | hj
  · rw [h.above i j h₂ h₃ h₄.le hj, h.above i (j - 1) h₂ h₃ (by omega) (by omega)]
  rcases lt_or_ge (L : ℤ) j with hj' | hj'
  · rw [h.below i j h₂ h₃ hj'.le h₅, h.below i (j - 1) h₂ h₃ (by omega) (by omega)]
  obtain rfl | rfl : i = 0 ∨ i = m := by omega
  · rw [h.left j (by omega) (by omega), h.left (j - 1) (by omega) (by omega)]
  · rw [h.right j (by omega) (by omega), h.right (j - 1) (by omega) (by omega)]

/-- Each segment of the web is in the disc, or misses its interior with its middle or both ends off
the disc. -/
theorem IsStraight.dichotomy (hU : IsLadderDisc m L a U) (h : IsStraight m L a H) {s : Segment}
    (hs : jump H s ≠ 0) : (point (start s) ∈ U ∧ point (finish s) ∈ U) ∨
      (segment ℝ (point (start s)) (point (finish s)) ∩ interior U = ∅ ∧
        ((1 / 2 : ℝ) • (point (start s) + point (finish s)) ∉ U ∨
          point (start s) ∉ U ∧ point (finish s) ∉ U)) := by
  have off : (∀ z ∈ segment ℝ (point (start s)) (point (finish s)), z ∉ U) →
      (segment ℝ (point (start s)) (point (finish s)) ∩ interior U = ∅ ∧
        ((1 / 2 : ℝ) • (point (start s) + point (finish s)) ∉ U ∨
          point (start s) ∉ U ∧ point (finish s) ∉ U)) := fun e =>
    ⟨Set.eq_empty_of_forall_notMem fun z hz => e z hz.1 (interior_subset hz.2),
      Or.inr ⟨e _ (left_mem_segment ℝ _ _), e _ (right_mem_segment ℝ _ _)⟩⟩
  have up : ∀ i t : ℤ, start s = (i, t) → finish s = (i, t + 1) →
      (point (start s) ∈ U ∧ point (finish s) ∈ U) ∨
      (segment ℝ (point (start s)) (point (finish s)) ∩ interior U = ∅ ∧
        ((1 / 2 : ℝ) • (point (start s) + point (finish s)) ∉ U ∨
          point (start s) ∉ U ∧ point (finish s) ∉ U)) := fun i t h₀ h₁ => by
    have hb := fun z (hz : z ∈ segment ℝ (point (start s)) (point (finish s))) =>
      mem_segment_bounds hz
    simp only [h₀, h₁] at hb off ⊢
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · obtain ⟨y, y', hy⟩ := hU.upright i hi.1 hi.2
      have hy' : ∀ k : ℤ, point (i, k) ∈ U ↔ y ≤ k ∧ k ≤ y' := fun k =>
        (hy k).trans (and_congr Int.cast_le Int.cast_le)
      rw [hy', hy']
      by_cases hin : (y ≤ t ∧ t ≤ y') ∧ y ≤ t + 1 ∧ t + 1 ≤ y'
      · exact Or.inl hin
      have hout : t + 1 ≤ y ∨ y' ≤ t := by omega
      have hout' : (t : ℝ) + 1 ≤ y ∨ (y' : ℝ) ≤ t := by exact_mod_cast hout
      refine Or.inr ⟨Set.eq_empty_of_forall_notMem fun ⟨x, s⟩ ⟨hz, hz'⟩ => ?_, Or.inl fun hz => ?_⟩
      · obtain ⟨⟨h₂, h₃⟩, h₄, h₅⟩ := hb _ hz
        obtain rfl : x = i := le_antisymm h₃ h₂
        push_cast at h₅
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hz'
        have mem : ∀ δ : ℝ, |δ| < ε → y ≤ s + δ ∧ s + δ ≤ y' := fun δ hδ =>
          (hy _).1 (interior_subset (hball (by simpa [Prod.dist_eq, hε] using hδ)))
        have m₁ := mem (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
        have m₂ := mem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
        rcases hout' with h | h <;> linarith
      · have e : (1 / 2 : ℝ) • (point (i, t) + point (i, t + 1)) = ((i : ℝ), (t : ℝ) + 1 / 2) := by
          ext <;> simp [point] <;> ring
        rw [e, hy] at hz
        rcases hout' with h | h <;> linarith
    · refine Or.inr (off fun z hz hz' => hi ?_)
      obtain ⟨⟨h₁, h₂⟩, -⟩ := hb z hz
      obtain ⟨b₁, b₂, -⟩ := hU.subset z.1 z.2 hz'
      have e₁ : (0 : ℝ) < i := b₁.trans_le h₂
      have e₂ : (i : ℝ) < m + 1 := h₁.trans_lt b₂
      exact ⟨by exact_mod_cast e₁, by have : i < m + 1 := by exact_mod_cast e₂
                                      omega⟩
  obtain ⟨⟨i, j⟩, k⟩ := s
  match k, hs, off, up with
  | 0, hs, off, up =>
    rcases h.cases hs with h' | h'
    · exact Or.inl ⟨hU.point_mem (by omega) (by omega) (by omega) (by omega),
        hU.point_mem (by omega) (by omega) (by omega) (by omega)⟩
    · refine Or.inr (off fun z hz hz' => ?_)
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_segment_bounds hz
      obtain ⟨b₁, b₂, b₃, b₄⟩ := hU.subset z.1 z.2 hz'
      simp only [start, finish] at h₁ h₂ h₃ h₄
      push_cast at h₁ h₂ h₃ h₄
      rcases h' with h' | h' | h' | h'
      · have : (i : ℝ) + 1 ≤ 0 := by exact_mod_cast h'
        linarith
      · have : (m : ℝ) + 1 ≤ i := by exact_mod_cast h'
        linarith
      · have : (j : ℝ) ≤ -a := by exact_mod_cast h'
        linarith
      · have : (L : ℝ) + a + 1 ≤ j := by exact_mod_cast h'
        linarith
  | 1, hs, off, up => exact up i (i + 2 * j - 1) rfl (by simp [finish])
  | 2, hs, off, up => exact up i (i + 2 * j) rfl rfl

/-- The ends of a segment of the web. -/
theorem tail_head_eq (H : ℤ × ℤ →₀ ℤ) (e : Fin (web H).numEdges) :
    (web H).tail e = point (start (segmentOf H e)) ∧
        (web H).head e = point (finish (segmentOf H e)) ∨
      (web H).tail e = point (finish (segmentOf H e)) ∧
        (web H).head e = point (start (segmentOf H e)) := by
  change point (source H _) = _ ∧ point (target H _) = _ ∨
    point (source H _) = _ ∧ point (target H _) = _
  unfold source target
  split_ifs
  exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

/-- The ends of a segment of a web are in a set if those of the segment of the grid are. -/
theorem tail_head_mem {e : Fin (web H).numEdges} : ((web H).tail e ∈ U ∧ (web H).head e ∈ U) ↔
    (point (start (segmentOf H e)) ∈ U ∧ point (finish (segmentOf H e)) ∈ U) := by
  rcases tail_head_eq H e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
  exact and_comm

/-- **The segments are in the disc or outside.** -/
theorem IsStraight.isClearOutside (hU : IsLadderDisc m L a U) (h : IsStraight m L a H) :
    IsClearOutside U (web H) := fun e => by
  have h' := h.dichotomy hU (jump_segmentOf_ne H e)
  rcases tail_head_eq H e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rwa [h₁, h₂]
  · rw [h₁, h₂, segment_symm, add_comm, and_comm, and_comm (a := point (finish _) ∉ U)]
    exact h'

/-- **No vertex is on the rim** of the disc. -/
theorem IsStraight.isArcEnd (hU : IsLadderDisc m L a U) (h : IsStraight m L a H) :
    IsArcEnd U (web H) := by
  refine ⟨fun e => (h.isClearOutside hU e).imp id And.left, fun p hp hp' hv => hp' ?_⟩
  obtain ⟨S, hS, hmem⟩ : ∃ S : Finset (Fin (web H).numEdges), S.card = 3 ∧
      ∀ e ∈ S, (web H).tail e = p ∨ (web H).head e = p :=
    ⟨_, hv, fun e he => (Finset.mem_filter.1 he).2⟩
  obtain ⟨e₀, he₀⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨⟨x, y⟩, rfl⟩ : ∃ c, p = point c := by
    rcases hmem e₀ he₀ with rfl | rfl <;> exact ⟨_, rfl⟩
  have hall : ∀ s ∈ segmentsAt (x, y), jump H s ≠ 0 := fun s hs => by
    have hinj : Function.Injective fun e : Fin (web H).numEdges => segmentOf H e :=
      segmentOf_injective H
    have hsub : S.image (fun e => segmentOf H e) ⊆ segmentsAt (x, y) := fun t ht => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht
      exact source_or_target.1 ((hmem e he).imp (fun h => point_injective h)
        fun h => point_injective h)
    have hcard : (segmentsAt (x, y)).card ≤ 3 := by
      unfold segmentsAt
      split_ifs <;> exact Finset.card_le_three
    have heq := Finset.eq_of_subset_of_card_le hsub
      (hcard.trans ((Finset.card_image_of_injective _ hinj).trans hS).ge)
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (heq ▸ hs)
    exact jump_segmentOf_ne H e
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hU.bounds hp
  have hin : 1 ≤ x ∧ x ≤ m ∧ 0 ≤ y - x ∧ y - x ≤ 2 * L - 1 := by
    unfold segmentsAt at hall
    split_ifs at hall with hd
    · have := h.cases (hall ((x - 1, (y - x) / 2 + 1), 0) (by simp))
      simp only at hd
      omega
    · have := h.cases (hall ((x, (y - x + 1) / 2), 0) (by simp))
      simp only at hd
      omega
  exact hU.point_mem_interior hin.1 hin.2.1 hin.2.2.1 hin.2.2.2

/-- A segment across which two heights jump alike is in both webs. -/
theorem exists_segment_eq {e : Fin (web H).numEdges}
    (h : jump G (segmentOf H e) = jump H (segmentOf H e)) : ∃ e' : Fin (web G).numEdges,
      segmentOf G e' = segmentOf H e ∧ (web G).tail e' = (web H).tail e ∧
        (web G).head e' = (web H).head e ∧ (web G).thickness e' = (web H).thickness e := by
  obtain ⟨e', he'⟩ := exists_segmentOf_eq (H := G) (h ▸ jump_segmentOf_ne H e)
  refine ⟨e', he', ?_, ?_, ?_⟩
  · change point (source G (segmentOf G e')) = point (source H (segmentOf H e))
    rw [he', source, source, h]
  · change point (target G (segmentOf G e')) = point (target H (segmentOf H e))
    rw [he', target, target, h]
  · change (jump G (segmentOf G e')).natAbs = (jump H (segmentOf H e)).natAbs
    rw [he', h]

/-- Heights that are the same outside the ladder jump alike across a segment that is not inside the
disc. -/
theorem AgreeOutside.jump_eq_of_notMem (hU : IsLadderDisc m L a U) (h : AgreeOutside m L H₀ H)
    {s : Segment} (hs : ¬ (point (start s) ∈ interior U ∧ point (finish s) ∈ interior U)) :
    jump H s = jump H₀ s := by
  have hout : ∀ b, leftBrick s = b ∨ rightBrick s = b → H b = H₀ b := fun b hb =>
    h b.1 b.2 fun hin => hs (hU.mem_of_brick hb hin)
  rw [jump, jump, hout _ (Or.inl rfl), hout _ (Or.inr rfl)]

/-- Heights that are the same outside the ladder jump alike across a segment with an end off the
disc. -/
theorem AgreeOutside.jump_eq (hU : IsLadderDisc m L a U) (h : AgreeOutside m L H₀ H) {s : Segment}
    (hs : point (start s) ∉ U ∨ point (finish s) ∉ U) : jump H s = jump H₀ s :=
  h.jump_eq_of_notMem hU fun hs' =>
    not_and_or.2 hs ⟨interior_subset hs'.1, interior_subset hs'.2⟩

/-- **What is not in the disc** depends only on the heights outside the ladder. -/
theorem outerSegments_eq (hU : IsLadderDisc m L a U) (h : AgreeOutside m L H₀ H) :
    outerSegments U (web H₀) = outerSegments U (web H) := by
  have key : ∀ {H₀ H : ℤ × ℤ →₀ ℤ}, AgreeOutside m L H₀ H →
      outerSegments U (web H₀) ⊆ outerSegments U (web H) := by
    rintro H₀ H h _ ⟨e, he, rfl⟩
    obtain ⟨e', -, h₁, h₂, -⟩ := exists_segment_eq (G := H) (e := e) (h.jump_eq hU
      (not_and_or.1 fun hs => not_and_or.2 he (tail_head_mem.2 hs)))
    exact ⟨e', by rwa [h₁, h₂], by rw [h₁, h₂]⟩
  exact (key h).antisymm (key fun i j hij => (h i j hij).symm)

/-- Off the interior of the disc the points of the web depend only on the heights outside the
ladder. -/
theorem webSupport_sdiff_eq (hU : IsLadderDisc m L a U) (h : AgreeOutside m L H₀ H) :
    webSupport (web H) \ interior U = webSupport (web H₀) \ interior U := by
  have key : ∀ {H₀ H : ℤ × ℤ →₀ ℤ}, AgreeOutside m L H₀ H →
      webSupport (web H₀) \ interior U ⊆ webSupport (web H) \ interior U := by
    rintro H₀ H h x ⟨hx, hi⟩
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx
    obtain ⟨e', -, h₁, h₂, -⟩ := exists_segment_eq (G := H) (e := e) (h.jump_eq_of_notMem hU
      fun hs => hi (hU.strictConvex.convex.interior.segment_subset (tail_head_mem.2 hs).1
        (tail_head_mem.2 hs).2 he))
    exact ⟨Set.mem_iUnion.2 ⟨e', by rwa [h₁, h₂]⟩, hi⟩
  exact (key fun i j hij => (h i j hij).symm).antisymm (key h)

/-- Heights that go straight on and are the same in the ladder up to a constant jump alike across a
segment in the disc. -/
theorem IsStraight.jump_eq (hU : IsLadderDisc m L a U) (h : IsStraight m L a H)
    (h' : IsStraight m L a G) (e : ∀ i j : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ L →
      H (i, j) - H (0, 0) = G (i, j) - G (0, 0)) {s : Segment} (hs : point (start s) ∈ U)
    (hs' : point (finish s) ∈ U) : jump H s = jump G s := by
  have hrow : ∀ i j : ℤ, 0 ≤ i → i ≤ m → -a ≤ j → j ≤ L + a →
      H (i, j) - H (0, 0) = G (i, j) - G (0, 0) := fun i j hi hi' hj hj' => by
    rcases le_or_gt j 0 with h0 | h0
    · rw [h.above i j hi hi' hj h0, h'.above i j hi hi' hj h0, e i 0 hi hi' le_rfl (by simp)]
    rcases le_or_gt (L : ℤ) j with h1 | h1
    · rw [h.below i j hi hi' h1 hj', h'.below i j hi hi' h1 hj', e i L hi hi' (by simp) le_rfl]
    · exact e i j hi hi' h0.le h1.le
  have key : ∀ b b' : ℤ × ℤ, 0 ≤ b.1 → b.1 ≤ m → -a ≤ b.2 → b.2 ≤ L + a → 0 ≤ b'.1 →
      b'.1 ≤ m → -a ≤ b'.2 → b'.2 ≤ L + a → H b - H b' = G b - G b' :=
    fun b b' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
      linarith [hrow b.1 b.2 h₁ h₂ h₃ h₄, hrow b'.1 b'.2 h₅ h₆ h₇ h₈]
  obtain ⟨⟨i, j⟩, k⟩ := s
  match k, hs, hs' with
  | 0, hs, hs' | 1, hs, hs' | 2, hs, hs' =>
    have b₁ := hU.bounds hs
    have b₂ := hU.bounds hs'
    apply key <;> simp only [leftBrick, rightBrick] <;> omega

/-- A web has the segments of another one inside if its height jumps alike there. -/
theorem innerSegments_subset
    (h : ∀ s, point (start s) ∈ U → point (finish s) ∈ U → jump H s = jump G s) :
    innerSegments U (web H) ⊆ innerSegments U (web G) := by
  rintro _ ⟨s, h₁, h₂, rfl⟩
  obtain ⟨hs, hs'⟩ := tail_head_mem.1 ⟨h₁, h₂⟩
  obtain ⟨s', -, e₁, e₂, e₃⟩ := exists_segment_eq (h _ hs hs').symm
  exact ⟨s', by rwa [e₁], by rwa [e₂], by rw [e₁, e₂, e₃]⟩

/-- **What is in the disc** depends only on the heights in the ladder, up to a constant. -/
theorem IsStraight.innerSegments_eq (hU : IsLadderDisc m L a U) (h : IsStraight m L a H)
    (h' : IsStraight m L a G) (e : ∀ i j : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ L →
      H (i, j) - H (0, 0) = G (i, j) - G (0, 0)) :
    innerSegments U (web H) = innerSegments U (web G) :=
  (innerSegments_subset fun _ hs hs' => h.jump_eq hU h' e hs hs').antisymm
    (innerSegments_subset fun _ hs hs' => (h.jump_eq hU h' e hs hs').symm)

/-- Webs that show the same ladder have the same heights in it up to a constant. -/
theorem Shows.sub_eq (h : Shows ℓ p H) (h' : Shows ℓ p G) {i j : ℤ} (hi : 0 ≤ i) (hi' : i ≤ m)
    (hj : 0 ≤ j) (hj' : j ≤ p.length) : H (i, j) - H (0, 0) = G (i, j) - G (0, 0) := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  obtain ⟨ℓ₁, e₁, h₁⟩ := h j (by omega)
  obtain ⟨ℓ₂, e₂, h₂⟩ := h' j (by omega)
  obtain rfl := Option.some_injective _ (e₁.symm.trans e₂)
  rw [h₁ i (by omega), h₂ i (by omega), add_sub_cancel_left, add_sub_cancel_left]

/-- The webs of `H` and `G` are the same in `L` rows, between uprights that go straight on for `a`
rows above and below. -/
structure SameRows (m L a : ℕ) (H G : ℤ × ℤ →₀ ℤ) : Prop where
  /-- The uprights of the first web go straight on. -/
  straight : IsStraight m L a H
  /-- The uprights of the second web go straight on. -/
  straight' : IsStraight m L a G
  /-- The heights in the rows differ by a constant. -/
  sub_eq : ∀ i j : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ L → H (i, j) - H (0, 0) = G (i, j) - G (0, 0)

namespace SameRows

/-- Changing both heights in the same way at a brick of the ladder. -/
theorem add_single (h : SameRows m L a H G) (r : Step m) (hk : k + 1 < L) (d : ℤ) :
    SameRows m L a (H + single (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) d)
      (G + single (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) d) := by
  refine ⟨h.straight.congr (agreeOutside_single H r hk d),
    h.straight'.congr (agreeOutside_single G r hk d), fun i j h₀ h₁ h₂ h₃ => ?_⟩
  have := h.sub_eq i j h₀ h₁ h₂ h₃
  simp only [Finsupp.add_apply]
  omega

/-- Both heights show the same ladders. -/
theorem shows (h : SameRows m L a H G) {w : Rows m} (hw : w.length ≤ L) (hH : Shows ℓ w H) :
    Shows ℓ w G := fun j hj => by
  obtain ⟨ℓ', h₁, h₂⟩ := hH j hj
  refine ⟨ℓ', h₁, fun i hi => ?_⟩
  linarith [h₂ i hi, h.sub_eq i j (by omega) (by omega) (by omega) (by omega)]

/-- The webs have the same segments in the disc. -/
theorem innerSegments_eq (h : SameRows m L a H G) (hU : IsLadderDisc m L a U) :
    innerSegments U (web H) = innerSegments U (web G) :=
  h.straight.innerSegments_eq hU h.straight' h.sub_eq

end SameRows

/-- Two surroundings of two ladders show the same rows. -/
theorem IsSurrounding.sameRows (hpq : p.length = q.length) (h : IsSurrounding ℓ p q a H₀ H)
    {G₀ : ℤ × ℤ →₀ ℤ} (h' : IsSurrounding ℓ p q a G₀ G) :
    SameRows m p.length a H₀ G₀ ∧ SameRows m p.length a H G :=
  ⟨⟨h.isStraight, h'.isStraight, fun _ _ => h.shows.sub_eq h'.shows⟩, h.isStraight_top,
    h'.isStraight_top, fun _ _ hi hi' hj hj' => h.showsTop.sub_eq h'.showsTop hi hi' hj (hpq ▸ hj')⟩

end FoamCat.Sl2
