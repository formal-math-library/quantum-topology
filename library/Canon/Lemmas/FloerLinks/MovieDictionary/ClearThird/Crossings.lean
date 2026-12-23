/-
Crossings of a fingered strand.
-/
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Clean

/-!
# Crossings of a finger

A finger of the first of three strands crosses the two others far from their common point, once
upwards and once downwards, transversally and at different places.  So it makes no triple point,
neither in the end nor on the way.

## Main definitions

* `FloerLinks.ClearThird.IsReach`: the profile of the finger and its cutoff.
* `FloerLinks.ClearThird.IsNearOne`: the slopes of the strands.

## Main results

* `FloerLinks.ClearThird.IsPicture.isClean_fingerLink`: the new crossings are transversal.
* `FloerLinks.ClearThird.IsPicture.isTriple_of_fingerLink`: there are no new triple points.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Diagram (planeDet SameParam vertProj)
open Knot (Link)

namespace FloerLinks.ClearThird

variable {n : ℕ}

/-- The profile `f` of a finger that ends at `N` and its cutoff `C`, all bounded by `K`. -/
structure IsReach (N K : ℝ) (f C : ℝ → ℝ) : Prop where
  cut : IsCutProfile f C
  rise : IsRise N f
  le_bound : N ≤ K
  apply_le : ∀ y, f y ≤ K
  eq_one : ∀ y, |y| ≤ 1 → C y = 1
  abs_le : ∀ y, C y ≠ 0 → |y| ≤ K

/-- There are fingers of any length with a cutoff. -/
theorem exists_isReach (Λ : ℝ) : ∃ N K f C, Λ + 1 / 2 ≤ N ∧ IsReach N K f C := by
  let N := max (Λ + 1 / 2) (5 / 2)
  have hN : 5 / 2 ≤ N := le_max_right _ _
  obtain ⟨f, hf⟩ := exists_isRise hN
  obtain ⟨C, M, hC, hC', h1, hM, hslow⟩ := exists_cutoff 1 (2 * exp 4 * N) (by positivity)
  refine ⟨N, max N (max (2 * exp 4 * N) M), f, C, le_max_left _ _,
    ⟨hf.contDiff, hf.nonneg, hC, hC', fun y z t =>
      (mul_le_mul_of_nonneg_right (hf.le y) (abs_nonneg _)).trans (hslow z t)⟩, hf, le_max_left _ _,
    fun y => (hf.le y).trans ((le_max_left _ _).trans (le_max_right _ _)), h1,
    fun y hy => (hM y hy).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The first slope is zero and the two others are near `1` and different, all up to a small error
`ε`, also on the scale `K`. -/
structure IsNearOne (σ : Fin 3 → ℝ) (ε K : ℝ) : Prop where
  zero : σ 0 = 0
  mem_Icc : ∀ b, b ≠ 0 → σ b ∈ Icc (3 / 4) (5 / 4)
  pos : 0 < ε
  le : ε ≤ 1 / 16
  mul_le : ε * (K + 1) ≤ 1
  lt_abs : 4 * ε < |σ 1 - σ 2|

variable {A : Axes} {x : EuclideanSpace ℝ (Fin 2)} {σ : Fin 3 → ℝ} {ε B N K : ℝ} {χ f C : ℝ → ℝ}
  {on : Fin 3 → Fin n → ℝ → Prop}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The amount is bounded. -/
theorem amount_le {K : ℝ} (h : IsCutProfile f C) (hf : ∀ y, f y ≤ K) (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ amount A x f C χ p ∧ amount A x f C χ p ≤ K := by
  have h1 := h.mem_Icc (A.snd x p)
  have h2 := hχ (p 2)
  have h3 := h.nonneg (A.fst x p)
  refine ⟨mul_nonneg (mul_nonneg h3 h1.1) h2.1, ?_⟩
  calc f (A.fst x p) * C (A.snd x p) * χ (p 2) ≤ f (A.fst x p) * C (A.snd x p) :=
        mul_le_of_le_one_right (mul_nonneg h3 h1.1) h2.2
    _ ≤ f (A.fst x p) := mul_le_of_le_one_right h3 h1.2
    _ ≤ K := hf _

namespace IsPicture

/-- The two other strands are not pushed. -/
theorem amount_eq_zero (hP : IsPicture A x σ ε B χ on L) {b : Fin 3} (hb : b ≠ 0) {l : Fin n}
    {τ : ℝ} (h : on b l τ) : amount A x f C χ (L l τ) = 0 := by
  rw [amount, hP.eq_zero b l τ hb h, mul_zero]

/-- Two strands with different slopes meet only near the point `x`. -/
theorem abs_fst_le (hP : IsPicture A x σ ε B χ on L) (hσ : IsNearOne σ ε K) {l l' : Fin n}
    {τ τ' : ℝ} {b b' : Fin 3} (hb : b ≠ 0) (hb' : b' ≠ 0) (hne : b ≠ b') (h : on b l τ)
    (h' : on b' l' τ') (h₁ : A.fst x (L l τ) = A.fst x (L l' τ'))
    (h₂ : A.snd x (L l τ) = A.snd x (L l' τ')) : |A.fst x (L l τ)| < 1 := by
  have hd : 4 * ε < |σ b - σ b'| := by
    have h12 := hσ.lt_abs
    fin_cases b <;> fin_cases b' <;> first
      | exact absurd rfl hb
      | exact absurd rfl hb'
      | exact absurd rfl hne
      | exact h12
      | exact abs_sub_comm (σ 1) (σ 2) ▸ h12
  have a1 := hP.abs_snd_sub_le b l τ h
  have a2 := hP.abs_snd_sub_le b' l' τ' h'
  rw [← h₁, ← h₂] at a2
  generalize A.fst x (L l τ) = y at a1 a2 ⊢
  generalize A.snd x (L l τ) = z at a1 a2
  have a3 : |σ b - σ b'| * |y| ≤ 2 * ε * (|y| + 1) := by
    rw [← abs_mul, show (σ b - σ b') * y = z - σ b' * y - (z - σ b * y) by ring]
    linarith [abs_sub (z - σ b' * y) (z - σ b * y)]
  by_contra! h1
  nlinarith [hσ.pos, mul_lt_mul_of_pos_right hd (show 0 < |y| by linarith)]

variable (hP : IsPicture A x σ ε B χ on L) (hR : IsReach N K f C) (hσ : IsNearOne σ ε K)
  (hB : 3 * K ≤ B)

include hP hR hσ in
/-- The finger on the first strand. -/
theorem amount_eq {l : Fin n} {τ : ℝ} (h : on 0 l τ) :
    amount A x f C χ (L l τ) = f (A.fst x (L l τ)) := by
  rw [amount, hP.eq_one l τ h, mul_one]
  by_cases h0 : f (A.fst x (L l τ)) = 0
  · rw [h0, zero_mul]
  rw [hR.eq_one, mul_one]
  have h1 := hP.abs_snd_sub_le 0 l τ h
  obtain ⟨h2, h3⟩ := hR.rise.mem_Ioo _ h0
  rw [hσ.zero, zero_mul, sub_zero, abs_of_pos (show 0 < A.fst x (L l τ) by linarith)] at h1
  refine h1.trans (le_trans ?_ hσ.mul_le)
  exact mul_le_mul_of_nonneg_left (by linarith [hR.le_bound]) hσ.pos.le

include hP hR hB in
/-- Only the first strand is pushed. -/
theorem on_of_amount_ne_zero {l : Fin n} {τ : ℝ} (h : amount A x f C χ (L l τ) ≠ 0) :
    on 0 l τ ∧ 1 < A.fst x (L l τ) ∧ A.fst x (L l τ) < N ∧ |A.snd x (L l τ)| ≤ K := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h1, h3⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨h4, h5⟩ := hR.rise.mem_Ioo _ h1
  have h6 := hR.abs_le _ h3
  have hK : 0 ≤ K := (abs_nonneg _).trans h6
  obtain ⟨b, hb⟩ := hP.exists_on l τ
    (by rw [abs_of_pos (by linarith)]; linarith [hR.le_bound]) (by linarith)
  obtain rfl : b = 0 := by
    by_contra h0
    exact h2 (hP.eq_zero b l τ h0 hb)
  exact ⟨hb, h4, h5, h6⟩

include hP hR hB in
/-- A pushed point meets one of the two other strands. -/
theorem exists_on_of_amount_ne_zero (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) {l l' : Fin n} {τ τ' : ℝ} (h : amount A x f C χ (L l τ) ≠ 0)
    (hne : ¬SameParam l l' τ τ') (h₁ : A.fst x (L l τ) = A.fst x (L l' τ'))
    (h₂ : A.snd x (L l τ) + a * amount A x f C χ (L l τ) =
      A.snd x (L l' τ') + a * amount A x f C χ (L l' τ')) : ∃ b, b ≠ 0 ∧ on b l' τ' := by
  obtain ⟨h3, h4, h5, h6⟩ := hP.on_of_amount_ne_zero hR hB h
  obtain ⟨a1, a2⟩ := amount_le (A := A) (x := x) hR.cut hR.apply_le hχ (L l τ)
  obtain ⟨a3, a4⟩ := amount_le (A := A) (x := x) hR.cut hR.apply_le hχ (L l' τ')
  have a5 : a * amount A x f C χ (L l τ) ≤ K := (mul_le_of_le_one_left a1 ha.2).trans a2
  have a6 : a * amount A x f C χ (L l' τ') ≤ K := (mul_le_of_le_one_left a3 ha.2).trans a4
  have a7 := mul_nonneg ha.1 a1
  have a8 := mul_nonneg ha.1 a3
  have hK : 0 ≤ K := a1.trans a2
  obtain ⟨b, hb⟩ := hP.exists_on l' τ'
    (by rw [← h₁, abs_of_pos (by linarith)]; linarith [hR.le_bound]) (by
      obtain ⟨h7, h8⟩ := abs_le.1 h6
      rw [abs_le]
      constructor <;> linarith)
  refine ⟨b, ?_, hb⟩
  rintro rfl
  exact hne (hP.sameParam 0 l l' τ τ' h3 hb h₁)

include hP hR hσ hB in
/-- **No new triple points.**  Where three points of the pushed link lie over one point of the
plane, none of them has been pushed. -/
theorem amount_eq_zero_of_triple (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {l l' l'' : Fin n} {τ τ' τ'' : ℝ} (hne : ¬SameParam l l' τ τ') (hne' : ¬SameParam l l'' τ τ'')
    (hne'' : ¬SameParam l' l'' τ' τ'') (h₁ : A.fst x (L l τ) = A.fst x (L l' τ'))
    (h₂ : A.snd x (L l τ) + a * amount A x f C χ (L l τ) =
      A.snd x (L l' τ') + a * amount A x f C χ (L l' τ'))
    (h₁' : A.fst x (L l τ) = A.fst x (L l'' τ''))
    (h₂' : A.snd x (L l τ) + a * amount A x f C χ (L l τ) =
      A.snd x (L l'' τ'') + a * amount A x f C χ (L l'' τ'')) :
    amount A x f C χ (L l τ) = 0 := by
  by_contra h0
  obtain ⟨b, hb, hb'⟩ := hP.exists_on_of_amount_ne_zero hR hB hχ ha h0 hne h₁ h₂
  obtain ⟨c, hc, hc'⟩ := hP.exists_on_of_amount_ne_zero hR hB hχ ha h0 hne' h₁' h₂'
  obtain ⟨-, h1, -⟩ := hP.on_of_amount_ne_zero hR hB h0
  rw [hP.amount_eq_zero hb hb', mul_zero, add_zero] at h₂
  rw [hP.amount_eq_zero hc hc', mul_zero, add_zero] at h₂'
  by_cases hbc : b = c
  · subst hbc
    exact hne'' (hP.sameParam b l' l'' τ' τ'' hb' hc' (h₁.symm.trans h₁'))
  · have h2 := hP.abs_fst_le hσ hb hc hbc hb' hc' (h₁.symm.trans h₁') (h₂.symm.trans h₂')
    rw [← h₁] at h2
    linarith [le_abs_self (A.fst x (L l τ))]

include hP hR hB in
/-- The projection of the pushed link is immersed where that of the link is. -/
theorem vertProj_deriv_fingerLink_ne_zero (h : IsSlow (amount A x f C χ) A.lift)
    (a : Icc (0 : ℝ) 1) {l : Fin n} {τ : ℝ} (h0 : vertProj (deriv (L l) τ) ≠ 0) :
    vertProj (deriv (fingerLink h a L l) τ) ≠ 0 := by
  by_cases h1 : amount A x f C χ (L l τ) = 0
  · rwa [deriv_fingerLink_of_eq_zero h a h1]
  · intro h2
    refine (hP.velocity 0 l τ (hP.on_of_amount_ne_zero hR hB h1).1).1 ?_
    rw [← along_deriv_fingerLink h a, h2, map_zero]

include hP hR hσ hB in
/-- The crossing of a pushed point is transversal. -/
theorem planeDet_ne_zero_of_amount_ne_zero (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (h : IsSlow (amount A x f C χ) A.lift) {l l' : Fin n} {τ τ' : ℝ}
    (h0 : amount A x f C χ (L l τ) ≠ 0) (hne : ¬SameParam l l' τ τ')
    (h₁ : A.fst x (L l τ) = A.fst x (L l' τ'))
    (h₂ : A.snd x (L l τ) + amount A x f C χ (L l τ) =
      A.snd x (L l' τ') + amount A x f C χ (L l' τ')) :
    planeDet (vertProj (deriv (fingerLink h 1 L l) τ))
      (vertProj (deriv (fingerLink h 1 L l') τ')) ≠ 0 := by
  obtain ⟨b, hb, hb'⟩ := hP.exists_on_of_amount_ne_zero hR hB hχ' (a := 1) ⟨zero_le_one, le_rfl⟩ h0
    hne h₁ (by rw [one_mul, one_mul]; exact h₂)
  obtain ⟨h3, h4, h5, -⟩ := hP.on_of_amount_ne_zero hR hB h0
  have hC : C (A.snd x (L l τ)) = 1 := by
    refine hR.eq_one _ ?_
    have h1 := hP.abs_snd_sub_le 0 l τ h3
    rw [hσ.zero, zero_mul, sub_zero, abs_of_pos (show 0 < A.fst x (L l τ) by linarith)] at h1
    refine h1.trans (le_trans ?_ hσ.mul_le)
    exact mul_le_mul_of_nonneg_left (by linarith [hR.le_bound]) hσ.pos.le
  rw [hP.amount_eq hR hσ h3, hP.amount_eq_zero hb hb', add_zero] at h₂
  obtain ⟨v1, v2⟩ := hP.velocity 0 l τ h3
  obtain ⟨v3, v4⟩ := hP.velocity b l' τ' hb'
  have p1 := hP.abs_snd_sub_le 0 l τ h3
  have p2 := hP.abs_snd_sub_le b l' τ' hb'
  refine A.planeDet_ne_zero ?_
  rw [deriv_fingerLink_of_eq_zero h 1 (hP.amount_eq_zero hb hb'), along_deriv_fingerLink h 1 l τ,
    across_deriv_fingerLink h 1 l τ, hR.cut.deriv_amount hχ hχ' hC (hP.eq_one l τ h3), Icc.coe_one,
    one_mul]
  obtain ⟨s1, s2⟩ := hσ.mem_Icc b hb
  have hd := hR.rise.deriv (A.fst x (L l τ))
  rw [hσ.zero, zero_mul, sub_zero] at v2 p1
  rw [← h₁, ← h₂] at p2
  have hε := hσ.pos
  have hε' := hσ.le
  generalize A.fst x (L l τ) = y at *
  generalize A.snd x (L l τ) = z at *
  generalize A.along (vertProj (deriv (L l) τ)) = α at *
  generalize A.across (vertProj (deriv (L l) τ)) = β at *
  generalize A.along (vertProj (deriv (L l') τ')) = α' at *
  generalize A.across (vertProj (deriv (L l') τ')) = β' at *
  generalize deriv f y = d at *
  have hy : |f y - σ b * y| ≤ y / 4 := by
    rw [abs_of_pos (show 0 < y by linarith)] at p1 p2
    have h1 := abs_sub (z + f y - σ b * y) z
    rw [show z + f y - σ b * y - z = f y - σ b * y by ring] at h1
    nlinarith
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  have hd' : 3 / 4 ≤ |d - σ b| := by
    rcases hd (by nlinarith) (by nlinarith) h4 with h1 | h1
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  intro he
  have h1 : (d - σ b) * (α * α') = α * (β' - σ b * α') - β * α' := by linarith
  have h2 : |d - σ b| * (|α| * |α'|) ≤ |α| * (ε * |α'|) + ε * |α| * |α'| := by
    rw [← abs_mul α, ← abs_mul, h1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left v4 (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right v2 (abs_nonneg _)
  have h3 : 0 < |α| * |α'| := mul_pos (abs_pos.2 v1) (abs_pos.2 v3)
  nlinarith

include hP hR hσ hB in
/-- **Fingers keep clean projections.** -/
theorem isClean_fingerLink (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (h : IsSlow (amount A x f C χ) A.lift) (hL : IsClean L) : IsClean (fingerLink h 1 L) :=
  ClearThird.isClean_fingerLink hL h 1
    (fun l τ _ => hP.vertProj_deriv_fingerLink_ne_zero hR hB h 1 (hL.velocity l τ))
    fun l m τ σ h0 he hne => by
      obtain ⟨h₁, h₂⟩ := coords_eq (x := x) h he
      rw [Icc.coe_one, one_mul, one_mul] at h₂
      exact hP.planeDet_ne_zero_of_amount_ne_zero hR hσ hB hχ hχ' h h0 hne h₁ h₂

include hP hR hσ hB in
/-- **Fingers make no triple points.** -/
theorem isTriple_of_fingerLink (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (h : IsSlow (amount A x f C χ) A.lift) {a : Icc (0 : ℝ) 1} {l m o : Fin n} {τ τ' τ'' : ℝ}
    (ht : IsTriple (fingerLink h a L) l m o τ τ' τ'') :
    IsTriple L l m o τ τ' τ'' ∧ amount A x f C χ (L l τ) = 0 := by
  obtain ⟨h₁, h₂⟩ := coords_eq (x := x) h ht.eq₁₂
  obtain ⟨h₃, h₄⟩ := coords_eq (x := x) h ht.eq₂₃
  have n₁ := ht.not_sameParam₁₂
  have n₂ := ht.not_sameParam₁₃
  have n₃ := ht.not_sameParam₂₃
  have a₁ := hP.amount_eq_zero_of_triple hR hσ hB hχ a.2 n₁ n₂ n₃ h₁ h₂ (h₁.trans h₃) (h₂.trans h₄)
  have a₂ := hP.amount_eq_zero_of_triple hR hσ hB hχ a.2 (mt SameParam.symm n₁) n₃ n₂ h₁.symm
    h₂.symm h₃ h₄
  have a₃ := hP.amount_eq_zero_of_triple hR hσ hB hχ a.2 (mt SameParam.symm n₂)
    (mt SameParam.symm n₃) n₁ (h₁.trans h₃).symm (h₂.trans h₄).symm h₃.symm h₄.symm
  exact ⟨ht.of_fingerLink h a₁ a₂ a₃, a₁⟩

end IsPicture

end FloerLinks.ClearThird

end
