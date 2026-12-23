/-
Lemmas only: the flattening of the sheet of one square.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.SquareModel
import Mathlib.Analysis.Convex.Star

/-!
# The flattened sheet of one square

Where the level is positive only one bend is felt, and the zero set of the sheet height is a graph
over the plane of the square with the bends straightened: the straightened distance from a bent
side is `y k - ε k * z`.  In the plane the part of positive level that ends one sixth past the
inner sides is star shaped about the middle of the square, and its parts at the sides are convex.

## Main definitions

* `FloerLinks.GrigsbyNi.flatSide`: the straightened distances.
* `FloerLinks.GrigsbyNi.bentSide`, `bentHeight`: the point over straightened distances.

## Main results

* `FloerLinks.GrigsbyNi.flatSide_spec`, `bentSide_spec`: each undoes the other.
* `FloerLinks.GrigsbyNi.starConvex_flatSheet`, `convex_flatBand`.
-/

noncomputable section

open Set

namespace FloerLinks.GrigsbyNi

/-- How far a bend moves the distance from its side. -/
def sideShift (δ : ℝ) (A : Fin 4 → Bool) (ε w : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  bif A k then ε k ^ 2 * bendProfile δ (w k) else 0

/-- The distances from the sides with the bends straightened. -/
def flatSide (δ : ℝ) (A : Fin 4 → Bool) (ε y : Fin 4 → ℝ) (z : ℝ) (k : Fin 4) : ℝ :=
  y k - sideShift δ A ε (fun i => y i - ε i * z) k +
    sideShift δ A ε (fun i => y i - ε i * z) (k + 2)

/-- The distances from the sides of the point over straightened ones. -/
def bentSide (δ : ℝ) (A : Fin 4 → Bool) (ε c : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  c k + sideShift δ A ε c k - sideShift δ A ε c (k + 2)

/-- The height of the point over straightened distances. -/
def bentHeight (δ : ℝ) (A : Fin 4 → Bool) (ε c : Fin 4 → ℝ) : ℝ :=
  ∑ k, bif A k then ε k * bendProfile δ (c k) else 0

/-- The distances from the sides of a point of the plane of a square. -/
def planeDist (q : ℝ × ℝ) : Fin 4 → ℝ := ![q.2, 3 - q.1, 3 - q.2, q.1]

/-- The distances of a point of the plane add up to three. -/
theorem isSideDistances_planeDist (q : ℝ × ℝ) : IsSideDistances (planeDist q) := fun k => by
  fin_cases k <;> simp [planeDist, show (2 : Fin 4) + 2 = 0 from rfl,
    show (3 : Fin 4) + 2 = 1 from rfl, show (1 : Fin 4) + 2 = 3 from rfl]

/-- Two neighbouring distances give all four. -/
theorem IsSideDistances.ext {y c : Fin 4 → ℝ} (hy : IsSideDistances y) (hc : IsSideDistances c)
    (h₀ : y 0 = c 0) (h₃ : y 3 = c 3) : y = c := by
  have e₂ : y 2 = c 2 := by rw [← zero_add (2 : Fin 4), hy, hc, h₀]
  have e₁ : y 1 = c 1 := by rw [show (1 : Fin 4) = 3 + 2 from rfl, hy, hc, h₃]
  funext k
  fin_cases k
  exacts [h₀, e₁, e₂, h₃]

variable {δ : ℝ} {A : Fin 4 → Bool} {ε y c : Fin 4 → ℝ} {z : ℝ}

/-- **Near a side where the level is positive** it is inner, the place along it is between one and
two, and the other sides are far. -/
theorem side_of_pos_level (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hy : IsSideDistances y) {k : Fin 4}
    (hg : 0 < sheetLevel δ A y) (hk : y k ≤ 1 / 2) :
    A k = true ∧ (1 < y (k + 3) ∧ y (k + 3) < 2) ∧ (∀ i, i ≠ k → 1 < y i) ∧
      sheetLevel δ A y = levelCap (min (y (k + 3) - 1) (2 - y (k + 3))) := by
  obtain ⟨hA, -, -⟩ :=
    side_of_level hδ hδ' hy (show -(1 / 8) ≤ sheetLevel δ A y by linarith) hk
  obtain ⟨e₁, -, -, -, -, -, -, -⟩ := fin_four_add k
  obtain ⟨h₁, h₂⟩ := hy.around k
  have hpos : ∀ {B : Bool} {p q : ℝ}, 0 < levelCap (cornerValue δ true B p q) → q ≤ -(1 / 2) →
      0 < p := fun {B p q} h hq => by
    have h' := h.trans_le (levelCap_le _)
    by_contra hp
    have := (cornerValue_bounds hδ true B p q).1
    have : max p q ≤ 0 := max_le (not_lt.1 hp) (by linarith)
    rcases le_or_gt (q + δ) p with hqp | hqp
    · rw [cornerValue_true_of_add_le hδ B hqp] at h'
      exact hp h'
    · have : max p q ≤ q + δ := max_le hqp.le (by linarith)
      linarith
  have ha : 1 < y (k + 3) ∧ y (k + 3) < 2 := by
    rcases le_total (y (k + 3)) (3 / 2) with ha | ha
    · rw [sheetLevel_eq hδ hδ' hy ha (by linarith), hA] at hg
      exact ⟨by linarith [hpos hg (by linarith)], by linarith⟩
    · rw [sheetLevel_eq hδ hδ' hy (k := k + 1) (by rw [e₁]; linarith) (by linarith), e₁,
        cornerValue_comm, hA] at hg
      exact ⟨by linarith, by linarith [hpos hg (by linarith)]⟩
  refine ⟨hA, ha, fun i hi => ?_,
    sheetLevel_eq_side hδ hδ' hy hA hk (by linarith [ha.1]) (by linarith [ha.2])⟩
  obtain rfl | rfl | rfl | rfl := fin_four_cases k i <;> first | exact absurd rfl hi | linarith

/-- Sheets with equal distances along near sides have equal levels. -/
theorem sheetLevel_congr_side (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hy : IsSideDistances y)
    (hc : IsSideDistances c) {k : Fin 4} (hg : 0 < sheetLevel δ A y) (hk : y k ≤ 1 / 2)
    (hk' : c k ≤ 1 / 2) (h : c (k + 3) = y (k + 3)) :
    sheetLevel δ A c = sheetLevel δ A y := by
  obtain ⟨hA, ⟨h₁, h₂⟩, -, e⟩ := side_of_pos_level hδ hδ' hy hg hk
  rw [e, sheetLevel_eq_side hδ hδ' hc hA hk' (by linarith) (by linarith), h]

/-- A bend is not felt from the width on. -/
theorem sideShift_of_le (hδ : 0 < δ) {w : Fin 4 → ℝ} {k : Fin 4} (h : A k = true → δ ≤ w k) :
    sideShift δ A ε w k = 0 := by
  cases hA : A k
  · simp [sideShift, hA]
  · simp [sideShift, hA, bendProfile_of_le hδ (h hA)]

/-- With all bends but one not felt the height is that of one bend. -/
theorem bentHeight_eq_single (hδ : 0 < δ) {k : Fin 4} (hA : A k = true)
    (h : ∀ i, i ≠ k → A i = true → δ ≤ c i) :
    bentHeight δ A ε c = ε k * bendProfile δ (c k) := by
  rw [bentHeight, Finset.sum_eq_single k _ fun hk => absurd (Finset.mem_univ k) hk, hA, cond_true]
  intro i _ hi
  cases hAi : A i
  · rfl
  · simp [bendProfile_of_le hδ (h i hi hAi)]

/-- With no bend felt the height is zero. -/
theorem bentHeight_eq_zero (hδ : 0 < δ) (h : ∀ i, A i = true → δ ≤ c i) :
    bentHeight δ A ε c = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  cases hAi : A i
  · rfl
  · simp [bendProfile_of_le hδ (h i hAi)]

/-- The height function is the height less that of the bends. -/
theorem sheetHeight_eq_sub (δ : ℝ) (A : Fin 4 → Bool) (ε y : Fin 4 → ℝ) (z : ℝ) :
    sheetHeight δ A ε y z = z - bentHeight δ A ε fun i => y i - ε i * z := rfl

/-- Where the height is small, a side half a step away feels no bend. -/
theorem le_sub_mul (hε : ∀ i, |ε i| ≤ 1) (hδ' : δ ≤ 1 / 32)
    (hz : |z| < 1 / 3) {i : Fin 4} (hi : 1 / 2 ≤ y i) : δ ≤ y i - ε i * z := by
  have h : |ε i| ≤ 1 := hε i
  have : |ε i * z| ≤ 1 / 3 := by
    rw [abs_mul]
    exact (mul_le_mul h hz.le (abs_nonneg _) zero_le_one).trans (by norm_num)
  linarith [(abs_le.1 this).2]

/-- **Straightening the bends** of a point of the sheet. -/
theorem flatSide_spec (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hy : IsSideDistances y)
    (hε : ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) (hz : |z| < 1 / 3)
    (hh : sheetHeight δ A ε y z = 0) (hg : 0 < sheetLevel δ A y) :
    IsSideDistances (flatSide δ A ε y z) ∧
      sheetLevel δ A (flatSide δ A ε y z) = sheetLevel δ A y ∧
      bentSide δ A ε (flatSide δ A ε y z) = y ∧ bentHeight δ A ε (flatSide δ A ε y z) = z ∧
      (∀ i, y i ≤ 1 / 2 → flatSide δ A ε y z i = y i - ε i * z) ∧
      ∀ i, 1 / 2 < y i → -(1 / 6) < flatSide δ A ε y z i := by
  set w := fun i => y i - ε i * z
  set c := flatSide δ A ε y z with hc
  have hε' : ∀ i, |ε i| ≤ 1 := fun i => by rcases hε i with h | h | h <;> simp [h]
  have hcd : IsSideDistances c := fun k => by
    simp only [hc, flatSide, (fin_four_add k).2.2.2.2.2.1, hy k]
    ring
  rw [sheetHeight_eq_sub] at hh
  refine ⟨hcd, ?_⟩
  by_cases hex : ∃ k, y k ≤ 1 / 2
  · obtain ⟨k, hk⟩ := hex
    obtain ⟨hA, ha, hfar, -⟩ := side_of_pos_level hδ hδ' hy hg hk
    have hS : ∀ i, i ≠ k → sideShift δ A ε w i = 0 := fun i hi =>
      sideShift_of_le hδ fun _ => le_sub_mul hε' hδ' hz (by linarith [hfar i hi])
    have hne : k + 2 ≠ k := by fin_cases k <;> decide
    have hzk : z = ε k * bendProfile δ (w k) := by
      rw [bentHeight_eq_single hδ hA fun i hi _ =>
        le_sub_mul hε' hδ' hz (by linarith [hfar i hi])] at hh
      linarith
    have hck : c k = w k := by
      show y k - sideShift δ A ε w k + sideShift δ A ε w (k + 2) = y k - ε k * z
      rw [hS _ hne]
      conv_rhs => rw [hzk]
      simp [sideShift, hA]
      ring
    have hwk : w k ≤ 1 / 2 := by
      show y k - ε k * z ≤ 1 / 2
      rw [hzk]
      nlinarith [(bendProfile_bounds hδ (w k)).1, sq_nonneg (ε k)]
    have hci : ∀ i, i ≠ k → i ≠ k + 2 → c i = y i := fun i hi hi' => by
      have : i + 2 ≠ k := fun e => hi' (by rw [← e, (fin_four_add i).2.2.2.2.2.1])
      show y i - sideShift δ A ε w i + sideShift δ A ε w (i + 2) = y i
      rw [hS i hi, hS _ this]
      ring
    have h3 : k + 3 ≠ k ∧ k + 3 ≠ k + 2 := by fin_cases k <;> decide
    have hlev := sheetLevel_congr_side hδ hδ' hy hcd hg hk (hck ▸ hwk) (hci _ h3.1 h3.2)
    have hcfar := (side_of_pos_level hδ hδ' hcd (k := k) (hlev ▸ hg) (hck ▸ hwk)).2.2.1
    have hS' : ∀ i, i ≠ k → sideShift δ A ε c i = 0 := fun i hi =>
      sideShift_of_le hδ fun _ => by linarith [hcfar i hi]
    have hSk : sideShift δ A ε c k = ε k * z := by
      simp only [sideShift, hA, cond_true, hck]
      conv_rhs => rw [hzk]
      ring
    refine ⟨hlev, funext fun i => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have hbd : IsSideDistances (bentSide δ A ε c) := fun j => by
        simp only [bentSide, (fin_four_add j).2.2.2.2.2.1, hcd j]
        ring
      have hbk : bentSide δ A ε c k = y k := by
        rw [bentSide, hS' _ hne, hSk, hck]
        ring
      rcases eq_or_ne i k with rfl | hik
      · exact hbk
      rcases eq_or_ne i (k + 2) with rfl | hik'
      · rw [hbd, hy, hbk]
      · have : i + 2 ≠ k := fun e => hik' (by rw [← e, (fin_four_add i).2.2.2.2.2.1])
        rw [bentSide, hS' i hik, hS' _ this, hci i hik hik']
        ring
    · rw [bentHeight_eq_single hδ hA fun i hi _ => by linarith [hcfar i hi], hck]
      exact hzk.symm
    · rcases eq_or_ne i k with rfl | hik
      · exact hck
      · linarith [hfar i hik]
    · have hik : i ≠ k := fun e => by subst e; linarith
      linarith [hcfar i hik]
  · push Not at hex
    have hS : ∀ i, sideShift δ A ε w i = 0 := fun i =>
      sideShift_of_le hδ fun _ => le_sub_mul hε' hδ' hz (hex i).le
    have hcy : c = y := funext fun i => by
      show y i - sideShift δ A ε w i + sideShift δ A ε w (i + 2) = y i
      rw [hS, hS]
      ring
    rw [bentHeight_eq_zero hδ fun i _ => le_sub_mul hε' hδ' hz (hex i).le, sub_zero] at hh
    have hS' : ∀ i, sideShift δ A ε y i = 0 := fun i =>
      sideShift_of_le hδ fun _ => by linarith [hex i]
    rw [hcy]
    refine ⟨rfl, funext fun i => by rw [bentSide, hS', hS']; ring, ?_,
      fun i hi => absurd (hex i) hi.not_gt, fun i hi => by linarith⟩
    rw [bentHeight_eq_zero hδ fun i _ => by linarith [hex i], hh]

/-- **The point over straightened distances** lies on the sheet. -/
theorem bentSide_spec (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hc : IsSideDistances c)
    (hε : ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) (hlow : ∀ i, A i = true → -(1 / 6) < c i)
    (hg : 0 < sheetLevel δ A c) :
    let y := bentSide δ A ε c
    let z := bentHeight δ A ε c
    IsSideDistances y ∧ (∀ i, -(1 / 3) < y i) ∧ |z| < 1 / 3 ∧ sheetHeight δ A ε y z = 0 ∧
      sheetLevel δ A y = sheetLevel δ A c ∧ flatSide δ A ε y z = c ∧
      (∀ i, A i = true → -(1 / 6) < y i - ε i * z) ∧
      ∀ i, c i < 1 / 6 → y i - ε i * z = c i ∧ y i < 1 / 2 := by
  intro y z
  have hyd : IsSideDistances y := fun k => by
    simp only [y, bentSide, (fin_four_add k).2.2.2.2.2.1, hc k]
    ring
  refine ⟨hyd, ?_⟩
  by_cases hex : ∃ k, c k ≤ 1 / 2
  · obtain ⟨k, hk⟩ := hex
    obtain ⟨hA, ha, hfar, -⟩ := side_of_pos_level hδ hδ' hc hg hk
    have hS : ∀ i, i ≠ k → sideShift δ A ε c i = 0 := fun i hi =>
      sideShift_of_le hδ fun _ => by linarith [hfar i hi]
    have hne : k + 2 ≠ k := by fin_cases k <;> decide
    have hz : z = ε k * bendProfile δ (c k) :=
      bentHeight_eq_single hδ hA fun i hi _ => by linarith [hfar i hi]
    set b := bendProfile δ (c k) with hb
    have hyk : y k = c k + ε k ^ 2 * b := by
      show c k + sideShift δ A ε c k - sideShift δ A ε c (k + 2) = _
      rw [hS _ hne]
      simp [sideShift, hA, hb]
    have hyi : ∀ i, i ≠ k → i ≠ k + 2 → y i = c i := fun i hi hi' => by
      have : i + 2 ≠ k := fun e => hi' (by rw [← e, (fin_four_add i).2.2.2.2.2.1])
      show c i + sideShift δ A ε c i - sideShift δ A ε c (i + 2) = c i
      rw [hS i hi, hS _ this]
      ring
    have hw : y k - ε k * z = c k := by rw [hyk, hz]; ring
    have h3 : k + 3 ≠ k ∧ k + 3 ≠ k + 2 := by fin_cases k <;> decide
    obtain ⟨hb₀, hb₁, hb₂⟩ := bendProfile_bounds hδ (c k)
    have hsmall : y k ≤ 1 / 2 ∧ -(1 / 3) < y k ∧ |z| < 1 / 3 ∧ (c k < 1 / 6 → y k < 1 / 2) := by
      have hlow' := hlow k hA
      have hb3 : b ≤ 1 / 6 + 1 / 32 := by
        rcases le_or_gt δ (c k) with h | h
        · rw [hb, bendProfile_of_le hδ h]; norm_num
        · rcases abs_cases (c k) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hb₂ <;> linarith
      have hb4 : c k + b ≤ 1 / 2 ∧ (c k < 1 / 6 → c k + b < 1 / 2) := by
        rcases le_or_gt δ (c k) with h | h
        · rw [hb, bendProfile_of_le hδ h]; exact ⟨by linarith, fun _ => by linarith⟩
        · rcases abs_cases (c k) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hb₂ <;>
            exact ⟨by linarith, fun _ => by linarith⟩
      rw [hyk, hz, abs_lt]
      rcases hε k with e | e | e <;> rw [e] <;>
        refine ⟨?_, ?_, ⟨?_, ?_⟩, fun h => ?_⟩ <;> nlinarith [hb4.1, hb4.2]
    have hlev := sheetLevel_congr_side hδ hδ' hc hyd hg hk hsmall.1 (hyi _ h3.1 h3.2)
    have hyfar := (side_of_pos_level hδ hδ' hyd (k := k) (hlev ▸ hg) hsmall.1).2.2.1
    have hε' : ∀ i, |ε i| ≤ 1 := fun i => by rcases hε i with h | h | h <;> simp [h]
    have hSw : ∀ i, i ≠ k → sideShift δ A ε (fun j => y j - ε j * z) i = 0 := fun i hi =>
      sideShift_of_le hδ fun _ => le_sub_mul hε' hδ' hsmall.2.2.1 (by linarith [hyfar i hi])
    refine ⟨fun i => ?_, hsmall.2.2.1, ?_, hlev, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rcases eq_or_ne i k with rfl | hik
      exacts [hsmall.2.1, by linarith [hyfar i hik]]
    · rw [sheetHeight_eq_sub, bentHeight_eq_single hδ hA fun i hi _ =>
        le_sub_mul hε' hδ' hsmall.2.2.1 (by linarith [hyfar i hi]), hw]
      linarith
    · have hcd : IsSideDistances (flatSide δ A ε y z) := fun j => by
        simp only [flatSide, (fin_four_add j).2.2.2.2.2.1, hyd j]
        ring
      have hfk : flatSide δ A ε y z k = c k := by
        rw [flatSide, hSw _ hne]
        simp only [sideShift, hA, cond_true, hw]
        rw [hyk]
        ring
      funext i
      rcases eq_or_ne i k with rfl | hik
      · exact hfk
      rcases eq_or_ne i (k + 2) with rfl | hik'
      · rw [hcd, hc, hfk]
      · have : i + 2 ≠ k := fun e => hik' (by rw [← e, (fin_four_add i).2.2.2.2.2.1])
        rw [flatSide, hSw i hik, hSw _ this, hyi i hik hik']
        ring
    · rcases eq_or_ne i k with rfl | hik
      · rw [hw]; exact hlow i hi
      · linarith [le_sub_mul (δ := δ) hε' hδ' hsmall.2.2.1 (y := y) (i := i)
          (by linarith [hyfar i hik])]
    · rcases eq_or_ne i k with rfl | hik
      exacts [⟨hw, hsmall.2.2.2 hi⟩, by linarith [hfar i hik]]
  · push Not at hex
    have hS : ∀ i, sideShift δ A ε c i = 0 := fun i =>
      sideShift_of_le hδ fun _ => by linarith [hex i]
    have hz : z = 0 := bentHeight_eq_zero hδ fun i _ => by linarith [hex i]
    have hy : y = c := funext fun i => by
      show c i + sideShift δ A ε c i - sideShift δ A ε c (i + 2) = c i
      rw [hS, hS]
      ring
    rw [hy, hz]
    refine ⟨fun i => by linarith [hex i], by norm_num, ?_, rfl, funext fun i => ?_,
      fun i _ => by linarith [hex i], fun i hi => absurd hi (by linarith [hex i])⟩
    · exact sheetHeight_eq_self hδ fun i _ => by linarith [hex i]
    · simp only [flatSide, mul_zero, sub_zero, hS]
      ring

/-- **The flattened sheet is star shaped** about the middle of the square. -/
theorem starConvex_flatSheet (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (A : Fin 4 → Bool) (r : ℝ) :
    StarConvex ℝ ((3 / 2, 3 / 2) : ℝ × ℝ) {q | r ≤ sheetLevel δ A (planeDist q) ∧
      ∀ i, A i = true → -(1 / 6) < planeDist q i} := by
  intro q hq a b ha hb hab
  set p : ℝ × ℝ := a • (3 / 2, 3 / 2) + b • q
  have hp : ∀ i, planeDist p i = a * (3 / 2) + b * planeDist q i := fun i => by
    fin_cases i <;> simp [p, planeDist] <;> linear_combination (-3 : ℝ) * hab
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨k, h₁, h₂⟩ := (isSideDistances_planeDist q).exists_corner
    have key : ∀ i, planeDist q i ≤ 3 / 2 →
        planeDist q i ≤ planeDist p i ∧ planeDist p i ≤ 3 / 2 := fun i hi => by
      rw [hp, show a = 1 - b by linarith]
      constructor <;> nlinarith
    refine hq.1.trans ?_
    rw [sheetLevel_eq hδ hδ' (isSideDistances_planeDist q) h₁ h₂,
      sheetLevel_eq hδ hδ' (isSideDistances_planeDist p) (key _ h₁).2 (key _ h₂).2]
    exact levelCap_mono (cornerValue_mono hδ _ _ (by linarith [(key _ h₁).1])
      (by linarith [(key _ h₂).1]))
  · rw [hp]
    rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [show a = 1 by linarith]; norm_num
    · nlinarith [hq.2 i hi]

/-- The middle of the square is on the flattened sheet. -/
theorem middle_mem_flatSheet (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (A : Fin 4 → Bool) {r : ℝ}
    (hr : r ≤ 1 / 4) : ((3 / 2, 3 / 2) : ℝ × ℝ) ∈ {q | r ≤ sheetLevel δ A (planeDist q) ∧
      ∀ i, A i = true → -(1 / 6) < planeDist q i} := by
  have hm : ∀ i, planeDist (3 / 2, 3 / 2) i = 3 / 2 := fun i => by
    fin_cases i <;> norm_num [planeDist]
  refine ⟨?_, fun i _ => by rw [hm]; norm_num⟩
  rw [sheetLevel_eq hδ hδ' (isSideDistances_planeDist _) (k := 0) (hm _).le (hm _).le, hm, hm,
    levelCap_of_ge]
  · exact hr
  · have := (cornerValue_bounds hδ (A 0) (A (0 + 3)) (3 / 2 - 1) (3 / 2 - 1)).2
    rw [min_self] at this
    linarith

/-- **The flattened sheet at an inner side is convex.** -/
theorem convex_flatBand (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {k : Fin 4} (hA : A k = true) {r : ℝ}
    (hr : 0 < r) : Convex ℝ {q : ℝ × ℝ | r ≤ sheetLevel δ A (planeDist q) ∧
      |planeDist q k| < 1 / 6} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  have hp : ∀ i, planeDist (a • q₁ + b • q₂) i = a * planeDist q₁ i + b * planeDist q₂ i :=
    fun i => by fin_cases i <;> simp [planeDist] <;> linear_combination (-3 : ℝ) * hab
  have hk₁ := abs_lt.1 hq₁.2
  have hk₂ := abs_lt.1 hq₂.2
  obtain ⟨-, ⟨m₁, m₁'⟩, -, e₁⟩ := side_of_pos_level hδ hδ' (isSideDistances_planeDist q₁) (A := A)
    (k := k) (hr.trans_le hq₁.1) (by linarith)
  obtain ⟨-, ⟨m₂, m₂'⟩, -, e₂⟩ := side_of_pos_level hδ hδ' (isSideDistances_planeDist q₂) (A := A)
    (k := k) (hr.trans_le hq₂.1) (by linarith)
  have hkp : |planeDist (a • q₁ + b • q₂) k| < 1 / 6 := by
    have hc := convex_Ioo (-(1 / 6) : ℝ) (1 / 6) hk₁ hk₂ ha hb hab
    simp only [smul_eq_mul] at hc
    rw [hp, abs_lt]
    exact hc
  refine ⟨?_, hkp⟩
  set x₁ := planeDist q₁ (k + 3)
  set x₂ := planeDist q₂ (k + 3)
  have hb₁ : b = 1 - a := by linarith
  rw [sheetLevel_eq_side hδ hδ' (isSideDistances_planeDist _) hA (by linarith [(abs_lt.1 hkp).2])
    (by rw [hp, hb₁]; nlinarith) (by rw [hp, hb₁]; nlinarith), hp]
  have hge : min (min (x₁ - 1) (2 - x₁)) (min (x₂ - 1) (2 - x₂)) ≤
      min (a * x₁ + b * x₂ - 1) (2 - (a * x₁ + b * x₂)) := by
    obtain ⟨u₁, u₂⟩ := le_min_iff.1 (le_refl (min (x₁ - 1) (2 - x₁)))
    obtain ⟨v₁, v₂⟩ := le_min_iff.1 (le_refl (min (x₂ - 1) (2 - x₂)))
    set n := min (min (x₁ - 1) (2 - x₁)) (min (x₂ - 1) (2 - x₂))
    have n₁ : n ≤ min (x₁ - 1) (2 - x₁) := min_le_left _ _
    have n₂ : n ≤ min (x₂ - 1) (2 - x₂) := min_le_right _ _
    rw [hb₁]
    exact le_min (by nlinarith) (by nlinarith)
  refine le_trans ?_ (levelCap_mono hge)
  rcases min_choice (min (x₁ - 1) (2 - x₁)) (min (x₂ - 1) (2 - x₂)) with e | e <;> rw [e]
  exacts [e₁ ▸ hq₁.1, e₂ ▸ hq₂.1]

/-- The middle of an inner side is in the flattened sheet at it. -/
theorem nonempty_flatBand (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {k : Fin 4} (hA : A k = true) {r : ℝ}
    (hr : r ≤ 3 / 16) : {q : ℝ × ℝ | r ≤ sheetLevel δ A (planeDist q) ∧
      |planeDist q k| < 1 / 6}.Nonempty := by
  obtain ⟨q, h₁, h₂⟩ : ∃ q, planeDist q k = 0 ∧ planeDist q (k + 3) = 3 / 2 := by
    fin_cases k
    · exact ⟨(3 / 2, 0), rfl, rfl⟩
    · exact ⟨(3, 3 / 2), by norm_num [planeDist], rfl⟩
    · exact ⟨(3 / 2, 3), by norm_num [planeDist], by
        show (3 : ℝ) - 3 / 2 = 3 / 2
        norm_num⟩
    · exact ⟨(0, 3 / 2), rfl, by
        show (3 : ℝ) - 3 / 2 = 3 / 2
        norm_num⟩
  refine ⟨q, ?_, by rw [h₁]; norm_num⟩
  rw [sheetLevel_eq_side hδ hδ' (isSideDistances_planeDist q) hA (by linarith) (by linarith)
    (by linarith), h₂, show min ((3 : ℝ) / 2 - 1) (2 - 3 / 2) = 1 / 2 by norm_num,
    levelCap_of_ge (by norm_num)]
  linarith

/-- A point of the flattened sheet of each level up to three sixteenths. -/
theorem exists_flatSheet_level_eq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (A : Fin 4 → Bool) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 3 / 16) : ∃ q, sheetLevel δ A (planeDist q) = r ∧
      ∀ i, A i = true → -(1 / 6) < planeDist q i := by
  set v := cornerValue δ (A 0) (A 3) 0 0 with hv
  obtain ⟨h₁, h₂⟩ := cornerValue_bounds hδ (A 0) (A 3) 0 0
  rw [← hv, max_self] at h₁
  rw [← hv, min_self] at h₂
  refine ⟨(1 + (r - v), 1 + (r - v)), ?_, fun i _ => ?_⟩
  · rw [sheetLevel_eq hδ hδ' (isSideDistances_planeDist _) (k := 0) (show 1 + (r - v) ≤ _ by
        linarith) (show 1 + (r - v) ≤ _ by linarith)]
    show levelCap (cornerValue δ (A 0) (A 3) (1 + (r - v) - 1) (1 + (r - v) - 1)) = r
    rw [show 1 + (r - v) - 1 = 0 + (r - v) by ring, cornerValue_add, ← hv, add_sub_cancel,
      levelCap_of_le hr']
  · fin_cases i <;> simp [planeDist] <;> linarith

end FloerLinks.GrigsbyNi

end
