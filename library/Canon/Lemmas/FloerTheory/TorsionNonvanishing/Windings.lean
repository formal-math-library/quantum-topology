/-
The circles of a winding in band coordinates.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Translate

/-!
# The circles of a winding

The band of each circle of a winding stays in the band of the upper circle with the same index
and in the dual band of that index, so the circles are disjoint and miss the base point.  In a
dual band a wound circle is the graph of its wound angle.  The points of the turning height on
the two sides and the points of the tip radius at a level other than zero are off all circles.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.isCurveFamily_family`: the circles are a curve family.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.dual_mem_family_iff`: a wound circle
  in its dual band.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.tipPoint_notMem`: the tips are off
  the circles, and so are the two turning points and the base point.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- Each angle has a translate by periods in the first period. -/
theorem exists_add_mem_Ico (x : ℝ) : ∃ m : ℤ, x + m * (2 * π) ∈ Ico 0 (2 * π) :=
  ⟨-⌊x / (2 * π)⌋, by
    have h₁ := Int.floor_le (x / (2 * π))
    have h₂ := Int.lt_floor_add_one (x / (2 * π))
    rw [le_div_iff₀ Real.two_pi_pos] at h₁
    rw [div_lt_iff₀ Real.two_pi_pos] at h₂
    push_cast
    exact ⟨by linarith, by linarith⟩⟩

/-- Two angles of the first period which differ by periods are equal. -/
theorem eq_of_mem_Ico {x y : ℝ} {m : ℤ} (hx : x ∈ Ico 0 (2 * π)) (hy : y ∈ Ico 0 (2 * π))
    (h : x - y = m * (2 * π)) : x = y := by
  have hlt : |x - y| < 2 * π := abs_lt.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  rw [h, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
  have hm : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [hm, Int.cast_zero, zero_mul, sub_eq_zero] at h
  exact h

namespace Piece

/-- The heights of the pieces are disjoint. -/
theorem eq_of_mem_heights {P Q : Piece} {t : ℝ} (h : t ∈ P.heights) (h' : t ∈ Q.heights) :
    P = Q := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := h'
  cases P <;> cases Q <;> simp only [lo, hi] at h₁ h₂ h₃ h₄ <;> first | rfl | linarith

/-- The pieces are outside the middle. -/
theorem lt_abs_of_mem_heights {P : Piece} {t : ℝ} (h : t ∈ P.heights) : 13 / 20 < |t| := by
  obtain ⟨h₁, h₂⟩ := h
  cases P <;> simp only [lo, hi] at h₁ h₂ <;> rw [lt_abs] <;>
    first
      | exact Or.inl (by linarith)
      | exact Or.inr (by linarith)

end Piece

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)
  {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- The twist in the coordinates of its band. -/
theorem twist_dual (n : ℤ) (i : Fin k) {q : ℝ × ℝ} (hq : |q.2| < 1) :
    F.twist n i (F.dual i q) = F.dual i (q.1 + turnShift n q.2, q.2) :=
  (F.isBand_dual i).bandShift_apply _ hq

/-- The twist fixes the points outside the windings. -/
theorem twist_eq_self (n : ℤ) (i : Fin k) {x : X}
    (hx : ∀ q : ℝ × ℝ, |q.2| < 19 / 20 → F.dual i q ≠ x) : F.twist n i x = x :=
  (F.isBand_dual i).bandShift_eq_self (isShift_turnShift n) hx

/-- The twist is injective. -/
theorem twist_injective (n : ℤ) (i : Fin k) : Injective (F.twist n i) :=
  Function.LeftInverse.injective (g := bandShift (F.dual i) (-turnShift n))
    ((F.isBand_dual i).bandShift_neg (turnShift n))

/-- The twist fixes the middle of the dual band. -/
theorem twist_dual_middle (n : ℤ) (i : Fin k) {q : ℝ × ℝ} (hq : |q.2| ≤ 13 / 20) :
    F.twist n i (F.dual i q) = F.dual i q := by
  rw [F.twist_dual n i (hq.trans_lt (by norm_num)), turnShift,
    turns_middle (by linarith [(abs_le.1 hq).1]) (abs_le.1 hq).2,
    show q.1 + 2 * π * n = q.1 + n * (2 * π) by ring, (F.isBand_dual i).periodic_int]

/-- A band of a winding runs in the band of the same index or in the dual band of that index. -/
theorem windBand_mem (A : Finset (Fin k)) (n : ℤ) (j : Fin d) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    (∃ q : ℝ × ℝ, |q.2| < 1 ∧ F.windBand A n j p = F.band j q) ∨
      ∃ i, F.idx i = j ∧ ∃ q : ℝ × ℝ, |q.2| < 1 ∧ F.windBand A n j p = F.dual i q := by
  by_cases hj : j ∈ range F.idx
  · obtain ⟨i, rfl⟩ := hj
    by_cases hi : i ∈ A
    · rw [F.windBand_of_mem n hi, comp_apply]
      by_cases hq : ∀ q : ℝ × ℝ, |q.2| < 19 / 20 → F.dual i q ≠ F.band (F.idx i) p
      · exact Or.inl ⟨p, hp, F.twist_eq_self n i hq⟩
      · push Not at hq
        obtain ⟨q, hq, he⟩ := hq
        have hq1 : |q.2| < 1 := hq.trans (by norm_num)
        exact Or.inr ⟨i, rfl, (q.1 + turnShift n q.2, q.2), hq1,
          by rw [← he, F.twist_dual n i hq1]⟩
    · rw [F.windBand_of_notMem n hi]
      exact Or.inr ⟨i, rfl, _, abs_subBand_lt (by norm_num) (by norm_num) hp, rfl⟩
  · rw [F.windBand_of_notMem_range A n hj]
    exact Or.inl ⟨p, hp, rfl⟩

/-- The bands of a winding are disjoint. -/
theorem windBand_disjoint (A : Finset (Fin k)) (n : ℤ) {j j' : Fin d} {p q : ℝ × ℝ}
    (hp : |p.2| < 1) (hq : |q.2| < 1) (h : F.windBand A n j p = F.windBand A n j' q) : j = j' := by
  rcases F.windBand_mem A n j hp with ⟨u, hu, e⟩ | ⟨i, rfl, u, hu, e⟩ <;>
    rcases F.windBand_mem A n j' hq with ⟨v, hv, e'⟩ | ⟨i', rfl, v, hv, e'⟩ <;>
    rw [e, e'] at h
  · exact F.band_disjoint _ _ u v hu hv h
  · exact (F.band_dual i' j u v hu hv h).1
  · exact (F.band_dual i j' v u hv hu h.symm).1.symm
  · rw [F.dual_disjoint i i' u v hu hv h]

/-- A band of a winding meets a dual band only for the same index. -/
theorem eq_idx_of_windBand_eq_dual {j : Fin d} {p q : ℝ × ℝ} {i : Fin k} (hp : |p.2| < 1)
    (hq : |q.2| < 1) (h : F.windBand A n j p = F.dual i q) : j = F.idx i := by
  rcases F.windBand_mem A n j hp with ⟨u, hu, e⟩ | ⟨i', rfl, u, hu, e⟩ <;> rw [e] at h
  · exact (F.band_dual i j u q hu hq h).1
  · rw [F.dual_disjoint i' i u q hu hq h]

/-- The bands of a winding miss the base point. -/
theorem windBand_ne_z (A : Finset (Fin k)) (n : ℤ) (j : Fin d) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.windBand A n j p ≠ F.z := by
  rcases F.windBand_mem A n j hp with ⟨u, hu, e⟩ | ⟨i, -, u, hu, e⟩ <;> rw [e]
  · exact F.z_notMem_band j u hu
  · exact F.z_notMem_dual i u hu

/-- The band of a wound circle at a level of a lower circle is the band of the upper circle. -/
theorem windBand_eq_band_of_mem_level {i : Fin k} (hi : i ∈ A) {a : Fin d} {s y : ℝ}
    (hs : s ∈ F.level (F.idx i) a) (hy : |y| < 1) :
    F.windBand A n (F.idx i) (s, y) = F.band (F.idx i) (s, y) := by
  obtain ⟨p, hp, he⟩ := F.level_middle i a s hs y hy
  rw [F.windBand_of_mem n hi, comp_apply, he, F.twist_dual_middle n i (hp.le.trans (by norm_num))]

/-- A point of a winding circle in its band. -/
theorem family_exp [RiemannSurface X] (A : Finset (Fin k)) (n : ℤ) {j : Fin d}
    (hper : Periodic (h j) (2 * π)) (s : ℝ) :
    F.family A n h j (Circle.exp s) = F.windBand A n j (s, h j s) :=
  Manifold.circleDescent_exp ((F.isBand_windBand A n j).periodic_graph hper) s

/-- A wound circle is the image of the translate under the twist. -/
theorem family_idx_of_mem {i : Fin k} (hi : i ∈ A) (u : Circle) :
    F.family A n h (F.idx i) u = F.twist n i (graphCircle (F.band (F.idx i)) (h (F.idx i)) u) := by
  rw [family, F.windBand_of_mem n hi]
  rfl

/-- The base point is off the circles of a winding. -/
theorem z_notMem_family (hlt : ∀ j s, |h j s| < 1) : F.z ∉ circleSet (F.family A n h) := by
  intro hz
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hz
  exact F.windBand_ne_z A n j (hlt j _) hu

/-- The circles of a winding are smoothly embedded. -/
theorem isSmoothEmbedding_family [RiemannSurface X] (A : Finset (Fin k)) (n : ℤ) {j : Fin d}
    (hd : ContDiff ℝ ∞ (h j)) (hper : Periodic (h j) (2 * π)) (hlt : ∀ s, |h j s| < 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.family A n h j) :=
  (F.isBand_windBand A n j).isSmoothEmbedding_graph hd hper hlt

/-- The circles of a winding are disjoint. -/
theorem disjoint_family (A : Finset (Fin k)) (n : ℤ) (hlt : ∀ j s, |h j s| < 1) :
    Pairwise fun j j' => Disjoint (range (F.family A n h j)) (range (F.family A n h j')) :=
  fun j j' hjj' => disjoint_left.2 <| by
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hjj' (F.windBand_disjoint A n (hlt j _) (hlt j' _) hv.symm)

/-- **The circles of a winding are a curve family.** -/
theorem isCurveFamily_family [RiemannSurface X] (A : Finset (Fin k)) (n : ℤ)
    (hd : ∀ j, ContDiff ℝ ∞ (h j)) (hper : ∀ j, Periodic (h j) (2 * π))
    (hlt : ∀ j s, |h j s| < 1) : CurveFamily.IsCurveFamily (F.family A n h) :=
  TorusChart.isCurveFamily (fun j => F.isSmoothEmbedding_family A n (hd j) (hper j) (hlt j))
    (F.disjoint_family A n hlt)

/-- The lower circles are a curve family. -/
theorem isCurveFamily_lower [RiemannSurface X] : CurveFamily.IsCurveFamily F.lower :=
  TorusChart.isCurveFamily F.lower_isSmoothEmbedding F.lower_disjoint

/-- The point of a dual band at a height of the near part and an angle off the lower circles is
off the lower circles. -/
theorem dual_near_notMem_lower {i : Fin k} {x t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) (-1 / 2))
    (hx : ∀ a, x ∉ F.nearLevel i a) : F.dual i (x, t) ∉ circleSet F.lower := by
  intro hmem
  obtain ⟨a, ha⟩ := mem_iUnion.1 hmem
  have hu : |4 * t + 3| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine hx a (((F.isRadial_near i).mem_iff a (x, 4 * t + 3) hu).1 ?_)
  rw [subBand, show (1 / 4 : ℝ) * (4 * t + 3) + -3 / 4 = t by ring]
  exact ha

namespace IsSmallTranslate

variable {F} (hh : F.IsSmallTranslate n h) {i : Fin k}

include hh

/-- The circles are a curve family. -/
theorem isCurveFamily [RiemannSurface X] (A : Finset (Fin k)) :
    CurveFamily.IsCurveFamily (F.family A n h) :=
  F.isCurveFamily_family A n hh.contDiff hh.periodic hh.abs_lt

/-- The base point is off the circles. -/
theorem z_notMem (A : Finset (Fin k)) : F.z ∉ circleSet F.lower ∪ circleSet (F.family A n h) :=
  fun hz => hz.elim F.z_notMem_lower (F.z_notMem_family hh.abs_lt)

/-- **A wound circle in its dual band** is the graph of its wound angle. -/
theorem dual_mem_family_iff (hi : i ∈ A) {p : ℝ × ℝ} (hp : |p.2| < 39 / 40) :
    F.dual i p ∈ range (F.family A n h (F.idx i)) ↔
      ∃ l : ℤ, p.1 = F.windAngle n h i p.2 + l * (2 * π) := by
  have hp1 : |p.2| < 1 := hp.trans (by norm_num)
  have e : F.twist n i (F.dual i (p.1 - turnShift n p.2, p.2)) = F.dual i p := by
    rw [F.twist_dual n i (q := (p.1 - turnShift n p.2, p.2)) hp1, sub_add_cancel]
  constructor
  · rintro ⟨u, hu⟩
    rw [F.family_idx_of_mem hi, ← e] at hu
    obtain ⟨l, hl⟩ := hh.eq_radius i (p.1 - turnShift n p.2, p.2) hp
      ⟨u, F.twist_injective n i hu⟩
    exact ⟨l, by rw [windAngle]; linarith [show p.1 - turnShift n p.2 =
      F.translateRadius h i p.2 + l * (2 * π) from hl]⟩
  · rintro ⟨l, hl⟩
    obtain ⟨u, hu⟩ := (hh.radius_mem i p.2 hp).2
    refine ⟨u, ?_⟩
    rw [F.family_idx_of_mem hi, hu, F.twist_dual n i (q := (F.translateRadius h i p.2, p.2)) hp1,
      ← (F.isBand_dual i).periodic_int l, ← windAngle, ← hl]

/-- A point of a dual band at an angle is off a winding if it is off the wound angle, for the
indices of the winding, and off the translate of the dual circle, for the others. -/
theorem dual_notMem_family {x t : ℝ} (ht : |t| < 39 / 40)
    (hA : i ∈ A → ∀ l : ℤ, x ≠ F.windAngle n h i t + l * (2 * π))
    (hN : i ∉ A → ∀ s, t ≠ -3 / 4 + h (F.idx i) s / 4) :
    F.dual i (x, t) ∉ circleSet (F.family A n h) := by
  intro hmem
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hmem
  have hu' : F.windBand A n j (Complex.arg u, h j (Complex.arg u)) = F.dual i (x, t) := hu
  obtain rfl := F.eq_idx_of_windBand_eq_dual (q := (x, t)) (hh.abs_lt j _)
    (ht.trans (by norm_num)) hu'
  by_cases hi : i ∈ A
  · obtain ⟨l, hl⟩ := (hh.dual_mem_family_iff hi (p := (x, t)) ht).1 ⟨u, hu⟩
    exact hA hi l hl
  · rw [F.windBand_of_notMem n hi] at hu'
    refine hN hi (Complex.arg u) ?_
    have := ((F.isBand_dual i).injective (Complex.arg u, _) (x, t)
      (abs_subBand_lt (by norm_num) (by norm_num) (hh.abs_lt _ _)) (ht.trans (by norm_num)) hu').1
    simp only at this
    linarith

/-- **The tips are off all circles** at the levels other than zero, at level zero if the circle
is wound. -/
theorem tipPoint_notMem {l : ℤ} (hl : |l| ≤ |n|) (h0 : i ∈ A ∨ l ≠ 0) :
    F.tipPoint n l i ∉ circleSet F.lower ∪ circleSet (F.family A n h) := by
  obtain ⟨ht, htl⟩ := turns_riseHeight hl
  have ht' : |riseHeight n l| < 39 / 40 := _root_.abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rintro (hmem | hmem)
  · exact F.dual_near_notMem_lower ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (fun a => F.tip_notMem i a) hmem
  refine hh.dual_notMem_family ht' (fun _ m hm => ?_) (fun hi s hs => ?_) hmem
  · have hw := hh.abs_windAngle_sub_lt (i := i) ht'
    have hg := F.tip_gap i (l + m)
    rw [turnShift, htl] at hw
    push_cast at hg
    rw [hm, show F.windAngle n h i (riseHeight n l) + m * (2 * π) - (l + m) * (2 * π) =
      F.windAngle n h i (riseHeight n l) - 2 * π * l by ring] at hg
    exact absurd hg hw.le.not_gt
  · have hlt := hh.abs_turns i s
    rw [← hs, htl] at hlt
    have : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs (h0.resolve_left hi)
    linarith

/-- The two turning points of an index are off all circles. -/
theorem turn_notMem (hn : n ≠ 0) {x : ℝ} (hx : |x| = F.gap) :
    F.dual i (x, -17 / 20) ∉ circleSet F.lower ∪ circleSet (F.family A n h) := by
  rintro (hmem | hmem)
  · refine F.dual_near_notMem_lower ⟨by norm_num, by norm_num⟩ (fun a ha => ?_) hmem
    simpa [hx] using F.near_gap i a x ha 0
  refine hh.dual_notMem_family (by norm_num) (fun _ m hm => ?_) (fun _ s hs => ?_) hmem
  · have hw := hh.abs_windAngle_sub_lt (i := i) (t := -17 / 20) (by norm_num)
    rw [turnShift, turns_turn] at hw
    have e : F.windAngle n h i (-17 / 20) - 2 * π * ((-n : ℤ) : ℝ) =
        x - ((m - n : ℤ) : ℝ) * (2 * π) := by rw [hm]; push_cast; ring
    rw [show (-n : ℝ) = ((-n : ℤ) : ℝ) by push_cast; rfl, e] at hw
    rcases eq_or_ne (m - n) 0 with h0 | h0
    · simp [h0, hx] at hw
    · have h1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h2 := abs_sub_abs_le_abs_sub (((m - n : ℤ) : ℝ) * (2 * π)) x
      rw [abs_sub_comm _ x, hx, abs_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith [F.gap_lt, Real.two_pi_pos]
  · have hlt := hh.abs_turns i s
    rw [← hs, turns_turn, abs_neg] at hlt
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    linarith

end IsSmallTranslate

end WindFrame

end FloerTheory.TorsionNonvanishing
