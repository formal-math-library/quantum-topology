import Canon.Lemmas.FurtherTheory.OrthoschemeSplitting.Column

/-!
# Segments in a column

The straight segment between two profiles of a column is cut where some place crosses an integer.
Between two such crossings it stays in one simplex, so two points of a column are no further apart
than their profiles are.

## Main results

* `FurtherTheory.OrthoschemeSplitting.edist_le_dev`: the bound.
-/

open Finset Braid

namespace FurtherTheory.OrthoschemeSplitting

variable {n : ℕ}

/-- The integers strictly between two real numbers. -/
noncomputable def cross (a b : ℝ) : Finset ℤ := Finset.Ioo ⌊min a b⌋ ⌈max a b⌉

/-- Membership in `cross a b`. -/
theorem mem_cross {a b : ℝ} {z : ℤ} : z ∈ cross a b ↔ min a b < z ∧ (z : ℝ) < max a b := by
  rw [cross, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]

/-- Translating by an integer creates no crossing. -/
theorem not_cross_add_int {a b : ℝ} (h : ∀ z : ℤ, ¬ (min a b < z ∧ (z : ℝ) < max a b)) (k : ℤ)
    (z : ℤ) : ¬ (min (a - k) (b - k) < z ∧ (z : ℝ) < max (a - k) (b - k)) := by
  intro hz
  refine h (z + k) ⟨?_, ?_⟩
  · have := hz.1
    rw [min_sub_sub_right] at this
    push_cast
    linarith
  · have := hz.2
    rw [max_sub_sub_right] at this
    push_cast
    linarith

/-- Two profiles without a crossing lie, after clamping, in one window of one period. -/
theorem exists_common_window (hn : 2 ≤ n) {T U : ℤ → ℝ} (hT : IsProfile n T) (hU : IsProfile n U)
    (h : ∀ i ∈ Finset.Ico 0 (width n), cross (T i) (U i) = ∅) :
    ∃ lo, (∀ i, i < lo → 1 ≤ T i ∧ 1 ≤ U i) ∧
      ∀ i, lo + width n ≤ i → T i ≤ 0 ∧ U i ≤ 0 := by
  have hw := width_pos hn
  have hall : ∀ i z : ℤ, ¬ (min (T i) (U i) < z ∧ (z : ℝ) < max (T i) (U i)) := fun i => by
    have hmem : i % width n ∈ Finset.Ico 0 (width n) :=
      Finset.mem_Ico.2 ⟨Int.emod_nonneg i hw.ne', Int.emod_lt_of_pos i hw⟩
    have h0 : ∀ z : ℤ, ¬ (min (T (i % width n)) (U (i % width n)) < z ∧
        (z : ℝ) < max (T (i % width n)) (U (i % width n))) := fun z hz => by
      have := mem_cross.2 hz
      rw [h _ hmem] at this
      exact Finset.notMem_empty z this
    have e : i % width n + i / width n * width n = i := by
      rw [mul_comm]; exact Int.emod_add_mul_ediv i (width n)
    have e1 := hT.shift_mul (i % width n) (i / width n)
    have e2 := hU.shift_mul (i % width n) (i / width n)
    rw [e] at e1 e2
    rw [e1, e2]
    exact not_cross_add_int h0 (i / width n)
  set k : ℤ → ℤ := fun i => ⌈max (T i) (U i)⌉ - 1 with hk
  have hlow : ∀ i, (k i : ℝ) ≤ min (T i) (U i) := fun i => by
    by_contra hlt
    push Not at hlt
    refine hall i (k i) ⟨hlt, ?_⟩
    simp only [hk, Int.cast_sub, Int.cast_one]
    linarith [Int.ceil_lt_add_one (max (T i) (U i))]
  have hhigh : ∀ i, max (T i) (U i) ≤ (k i : ℝ) + 1 := fun i => by
    simp only [hk, Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact Int.le_ceil _
  obtain ⟨lo, hlo, hmin⟩ := Int.exists_least_of_bdd (P := fun i => k i ≤ 0)
    (by
      obtain ⟨l, hl, -⟩ := hT.exists_window
      refine ⟨l - width n, fun z hz => ?_⟩
      by_contra hlt
      have h1 := hl (z + width n) (by omega)
      rw [hT.shift] at h1
      have h2 : (k z : ℝ) ≤ 0 := by exact_mod_cast hz
      linarith [hhigh z, le_max_left (T z) (U z)])
    (by
      obtain ⟨l, -, hl⟩ := hT.exists_window
      obtain ⟨l', -, hl'⟩ := hU.exists_window
      refine ⟨max l l' + width n, ?_⟩
      have h0 : max (T (max l l' + width n)) (U (max l l' + width n)) ≤ ((0 : ℤ) : ℝ) := by
        push_cast
        exact max_le (hl _ (by omega)) (hl' _ (by omega))
      have := Int.ceil_le.2 h0
      simp only [hk]
      omega)
  refine ⟨lo, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 : (1 : ℝ) ≤ (k i : ℝ) := by
      have : ¬ k i ≤ 0 := fun h => (hmin i h).not_gt hi
      exact_mod_cast (show 1 ≤ k i by omega)
    exact ⟨h1.trans ((hlow i).trans (min_le_left _ _)),
      h1.trans ((hlow i).trans (min_le_right _ _))⟩
  · have h1 := hhigh lo
    have h2 : (k lo : ℝ) ≤ 0 := by exact_mod_cast hlo
    have a1 := hT.antitone hi
    have a2 := hU.antitone hi
    rw [hT.shift] at a1
    rw [hU.shift] at a2
    constructor <;> linarith [le_max_left (T lo) (U lo), le_max_right (T lo) (U lo)]

/-- The distance of profiles is non-negative. -/
theorem dev_nonneg (T U : ℤ → ℝ) : 0 ≤ dev n T U := Real.sqrt_nonneg _

/-- The square of the distance of profiles is the sum of squares over one period. -/
theorem sq_dev (T U : ℤ → ℝ) :
    dev n T U ^ 2 = ∑ i ∈ Finset.Ico 0 (width n), (T i - U i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The distance of profiles is homogeneous in their difference. -/
theorem dev_eq_mul {T U A B : ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, A i - B i = c * (T i - U i)) : dev n A B = c * dev n T U := by
  simp only [dev, h, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Two points of a column are no further apart than their profiles. -/
theorem edist_le_dev (hn : 2 ≤ n) {S : Set (BraidGroup n)} (hS : IsColumn S)
    {p q : OrthoschemeComplex n} (hp : (p.weight.support : Set (BraidGroup n)) ⊆ S)
    (hq : (q.weight.support : Set (BraidGroup n)) ⊆ S) :
    edist p q ≤ ENNReal.ofReal (dev n (profile p) (profile q)) := by
  classical
  suffices ∀ (M : ℕ) (p q : OrthoschemeComplex n),
      (p.weight.support : Set (BraidGroup n)) ⊆ S → (q.weight.support : Set (BraidGroup n)) ⊆ S →
      (∑ i ∈ Finset.Ico 0 (width n), (cross (profile p i) (profile q i)).card) = M →
      edist p q ≤ ENNReal.ofReal (dev n (profile p) (profile q)) from this _ p q hp hq rfl
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro p q hp hq hM
    set T := profile p
    set U := profile q
    have hT : IsProfile n T := isProfile_profile hn p
    have hU : IsProfile n U := isProfile_profile hn q
    by_cases hex : ∀ i ∈ Finset.Ico 0 (width n), cross (T i) (U i) = ∅
    · obtain ⟨lo, hlow, hhigh⟩ := exists_common_window hn hT hU hex
      have hb : ∀ (r : OrthoschemeComplex n), (r.weight.support : Set (BraidGroup n)) ⊆ S →
          (∀ i, i < lo → 1 ≤ profile r i) → (∀ i, lo + width n ≤ i → profile r i ≤ 0) →
          ∀ v ∈ r.weight.support, lo ≤ dualRank v ∧ dualRank v ≤ lo + width n :=
        fun r hr h1 h2 v hv => by
          have hne := Finsupp.mem_support_iff.1 hv
          rw [weight_eq hn hS hr (hr hv)] at hne
          constructor <;> by_contra hc <;> apply hne
          · rw [clamp_of_one_le (h1 _ (by omega)), clamp_of_one_le (h1 _ (by omega)), sub_self]
          · rw [clamp_of_nonpos (h2 _ (by omega)), clamp_of_nonpos (h2 _ (by omega)), sub_self]
      have hbp := hb p hp (fun i hi => (hlow i hi).1) fun i hi => (hhigh i hi).1
      have hbq := hb q hq (fun i hi => (hlow i hi).2) fun i hi => (hhigh i hi).2
      have hface : p.weight.support ∪ q.weight.support ∈ (dualComplex n).faces := by
        refine hS.mem_faces
          (((dualComplex n).isRelLowerSet_faces p.support_mem).1.mono Finset.subset_union_left)
          (by rw [Finset.coe_union]; exact Set.union_subset hp hq) fun x hx y hy => ?_
        have hb' : ∀ v ∈ p.weight.support ∪ q.weight.support,
            lo ≤ dualRank v ∧ dualRank v ≤ lo + width n := fun v hv =>
          (Finset.mem_union.1 hv).elim (hbp v) (hbq v)
        have := hb' x hx
        have := hb' y hy
        omega
      exact (Geometry.OrthoschemeComplex.edist_le_coordDist hface Finset.subset_union_left
        Finset.subset_union_right).trans_eq (congrArg _ (coordDist_eq_dev hn hbp hbq))
    · push Not at hex
      obtain ⟨i₀, hi₀, hne⟩ := hex
      obtain ⟨z, hz⟩ := hne
      have hz' := mem_cross.1 hz
      have hd : U i₀ - T i₀ ≠ 0 := fun e => by
        rw [sub_eq_zero] at e
        rw [e, min_self, max_self] at hz'
        linarith [hz'.1, hz'.2]
      set θ : ℝ := (z - T i₀) / (U i₀ - T i₀)
      have hθ : 0 < θ ∧ θ < 1 := by
        rcases lt_or_gt_of_ne hd with hlt | hgt
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hz'
          exact ⟨div_pos_of_neg_of_neg (by linarith) hlt,
            (div_lt_one_of_neg hlt).2 (by linarith)⟩
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hz'
          exact ⟨div_pos (by linarith) hgt, (div_lt_one hgt).2 (by linarith)⟩
      set W : ℤ → ℝ := fun i => T i + θ * (U i - T i) with hW
      have hWP : IsProfile n W :=
        ⟨fun i => by simp only [hW, hT.shift, hU.shift]; ring, fun i j hij => by
          have h1 := hT.antitone hij
          have h2 := hU.antitone hij
          simp only [hW]
          nlinarith [mul_le_mul_of_nonneg_left h2 hθ.1.le,
            mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - θ by linarith [hθ.2])]⟩
      have hWc : Compatible S W := fun r hr => by
        by_cases e : T (r - 1) = T r
        · exact compatible_profile hn hS hq r fun e' => hr (by
            show T (r - 1) + θ * (U (r - 1) - T (r - 1)) = T r + θ * (U r - T r)
            rw [show U (r - 1) = U r from e', e])
        · exact compatible_profile hn hS hp r e
      obtain ⟨m, hm, hmW⟩ := exists_point hn hS hWP hWc
      have hWz : W i₀ = z := by
        simp only [hW, θ]
        field_simp
        ring
      have hbtw : ∀ i, min (T i) (U i) ≤ W i ∧ W i ≤ max (T i) (U i) := fun i => by
        simp only [hW]
        rcases le_total (T i) (U i) with h | h
        · rw [min_eq_left h, max_eq_right h]
          constructor <;> nlinarith [hθ.1, hθ.2]
        · rw [min_eq_right h, max_eq_left h]
          constructor <;> nlinarith [hθ.1, hθ.2]
      have sub₁ : ∀ i, cross (T i) (W i) ⊆ cross (T i) (U i) := fun i y hy => by
        rw [mem_cross] at hy ⊢
        exact ⟨(le_min (min_le_left _ _) (hbtw i).1).trans_lt hy.1,
          hy.2.trans_le (max_le (le_max_left _ _) (hbtw i).2)⟩
      have sub₂ : ∀ i, cross (W i) (U i) ⊆ cross (T i) (U i) := fun i y hy => by
        rw [mem_cross] at hy ⊢
        exact ⟨(le_min (hbtw i).1 (min_le_right _ _)).trans_lt hy.1,
          hy.2.trans_le (max_le (hbtw i).2 (le_max_right _ _))⟩
      have out₁ : z ∉ cross (T i₀) (W i₀) := by
        rw [mem_cross, hWz]
        rintro ⟨h1, h2⟩
        rcases le_total (T i₀) z with h | h
        · rw [max_eq_right h] at h2; exact lt_irrefl _ h2
        · rw [min_eq_right h] at h1; exact lt_irrefl _ h1
      have out₂ : z ∉ cross (W i₀) (U i₀) := by
        rw [mem_cross, hWz]
        rintro ⟨h1, h2⟩
        rcases le_total (U i₀) z with h | h
        · rw [max_eq_left h] at h2; exact lt_irrefl _ h2
        · rw [min_eq_left h] at h1; exact lt_irrefl _ h1
      have lt₁ : ∑ i ∈ Finset.Ico 0 (width n), (cross (T i) (W i)).card < M := by
        rw [← hM]
        exact Finset.sum_lt_sum (fun i _ => Finset.card_le_card (sub₁ i))
          ⟨i₀, hi₀, Finset.card_lt_card ((Finset.ssubset_iff_of_subset (sub₁ i₀)).2 ⟨z, hz, out₁⟩)⟩
      have lt₂ : ∑ i ∈ Finset.Ico 0 (width n), (cross (W i) (U i)).card < M := by
        rw [← hM]
        exact Finset.sum_lt_sum (fun i _ => Finset.card_le_card (sub₂ i))
          ⟨i₀, hi₀, Finset.card_lt_card ((Finset.ssubset_iff_of_subset (sub₂ i₀)).2 ⟨z, hz, out₂⟩)⟩
      have e1 := ih _ lt₁ p m hp hm (by rw [hmW])
      have e2 := ih _ lt₂ m q hm hq (by rw [hmW])
      rw [hmW] at e1 e2
      refine (edist_triangle p m q).trans ((add_le_add e1 e2).trans_eq ?_)
      rw [← ENNReal.ofReal_add (dev_nonneg _ _) (dev_nonneg _ _)]
      have d1 : dev n T W = θ * dev n T U :=
        dev_eq_mul hθ.1.le fun i => by simp only [hW]; ring
      have d2 : dev n W U = (1 - θ) * dev n T U :=
        dev_eq_mul (sub_nonneg.2 hθ.2.le) fun i => by simp only [hW]; ring
      show ENNReal.ofReal (dev n T W + dev n W U) = _
      rw [d1, d2]
      congr 1
      ring

end FurtherTheory.OrthoschemeSplitting
