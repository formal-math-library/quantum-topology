/-
The cone of a product interval as the product of the cones of its factors.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.Levels
import Canon.Lemmas.Geometry.OrthoschemeCone.SliceMetric

/-!
# Cones of product intervals

Let the interval from `a` to `b` be ordered as the product of two intervals, the ranks above the
bottom elements adding up. Pushing the weights along the two projections is an isometry of the
cone onto the product of the two cones with the `L²` distance. Its inverse lays the weights of
each factor out as consecutive intervals of levels and gives a pair of elements the length on
which their intervals overlap.

## Main results

* `Geometry.OrthoschemeCone.IsProduct.sq_dist_eq`: the distance is that of the product.
* `Geometry.OrthoschemeCone.isCATZeroSet_univ_of_prod`: the cone of an interval isomorphic to a
  product is CAT(0) when the cones of both factors are.
-/

open Set Function Metric

namespace Geometry.OrthoschemeCone

variable {P P₁ P₂ : Type*} [PartialOrder P] [PartialOrder P₁] [PartialOrder P₂]
  {N N₁ N₂ : ℕ} {r : P → ℕ} {r₁ : P₁ → ℕ} {r₂ : P₂ → ℕ} {a b : P} {a₁ b₁ : P₁} {a₂ b₂ : P₂}
  {f₁ : P → P₁} {f₂ : P → P₂}

/-- The maps `f₁`, `f₂` present the interval from `a` to `b` as the product of two intervals of
positive length, the ranks above the bottom elements adding up. -/
structure IsProduct (r : P → ℕ) (r₁ : P₁ → ℕ) (r₂ : P₂ → ℕ) (a b : P) (a₁ b₁ : P₁)
    (a₂ b₂ : P₂) (f₁ : P → P₁) (f₂ : P → P₂) : Prop where
  le : a ≤ b
  fst_lt : a₁ < b₁
  snd_lt : a₂ < b₂
  fst_mem : ∀ x ∈ Icc a b, f₁ x ∈ Icc a₁ b₁
  snd_mem : ∀ x ∈ Icc a b, f₂ x ∈ Icc a₂ b₂
  le_iff : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y ↔ f₁ x ≤ f₁ y ∧ f₂ x ≤ f₂ y
  exists_eq : ∀ x₁ ∈ Icc a₁ b₁, ∀ x₂ ∈ Icc a₂ b₂, ∃ x ∈ Icc a b, f₁ x = x₁ ∧ f₂ x = x₂
  rank : ∀ x ∈ Icc a b, r x + r₁ a₁ + r₂ a₂ = r₁ (f₁ x) + r₂ (f₂ x) + r a

namespace IsProduct

theorem symm (h : IsProduct r r₁ r₂ a b a₁ b₁ a₂ b₂ f₁ f₂) :
    IsProduct r r₂ r₁ a b a₂ b₂ a₁ b₁ f₂ f₁ where
  le := h.le
  fst_lt := h.snd_lt
  snd_lt := h.fst_lt
  fst_mem := h.snd_mem
  snd_mem := h.fst_mem
  le_iff x hx y hy := (h.le_iff x hx y hy).trans and_comm
  exists_eq x₁ h₁ x₂ h₂ := (h.exists_eq x₂ h₂ x₁ h₁).imp fun _ e => ⟨e.1, e.2.symm⟩
  rank x hx := by have := h.rank x hx; omega

variable (h : IsProduct r r₁ r₂ a b a₁ b₁ a₂ b₂ f₁ f₂)
include h

theorem map_bot : f₁ a = a₁ := by
  obtain ⟨x, hx, e, -⟩ := h.exists_eq a₁ ⟨le_rfl, h.fst_lt.le⟩ a₂ ⟨le_rfl, h.snd_lt.le⟩
  exact le_antisymm (e ▸ ((h.le_iff a ⟨le_rfl, h.le⟩ x hx).1 hx.1).1)
    (h.fst_mem a ⟨le_rfl, h.le⟩).1

theorem map_top : f₁ b = b₁ := by
  obtain ⟨x, hx, e, -⟩ := h.exists_eq b₁ ⟨h.fst_lt.le, le_rfl⟩ b₂ ⟨h.snd_lt.le, le_rfl⟩
  exact le_antisymm (h.fst_mem b ⟨h.le, le_rfl⟩).2
    (e ▸ ((h.le_iff x hx b ⟨h.le, le_rfl⟩).1 hx.2).1)

theorem lt : a < b :=
  h.le.lt_of_ne fun e => h.fst_lt.ne (h.map_bot ▸ h.map_top ▸ congrArg f₁ e)

theorem mono {x y : P} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) : f₁ x ≤ f₁ y :=
  ((h.le_iff x hx y hy).1 hxy).1

theorem isChain_image {T : Set P} (hT : IsChain (· ≤ ·) T) (hI : T ⊆ Icc a b) :
    IsChain (· ≤ ·) (f₁ '' T) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
  exact (hT.total hx hy).imp (h.mono (hI hx) (hI hy)) (h.mono (hI hy) (hI hx))

variable [Fintype P]

open Classical in
/-- The projection to the cone of the first factor. -/
noncomputable def proj (p : OrthoschemeCone N r a b) : OrthoschemeCone N₁ r₁ a₁ b₁ where
  weight x₁ := if a₁ < x₁ ∧ x₁ ≤ b₁ then ∑ z, if f₁ z = x₁ then p.weight z else 0 else 0
  mem x₁ hx := of_not_not fun hn => hx (if_neg hn)
  chain := (h.isChain_image p.chain fun _ hx => Icc_of_weight_ne_zero hx).mono fun x₁ hx => by
    simp only [mem_support, ne_eq, ite_eq_right_iff, not_forall] at hx
    exact mem_image_support_of_sum_ne_zero hx.2
  nonneg x₁ hx := by
    split_ifs with hm
    · refine Finset.sum_nonneg fun z _ => ?_
      split_ifs with hz
      · exact p.nonneg z fun e => hx (by rw [← hz, e, h.map_top])
      · exact le_rfl
    · exact le_rfl

variable [Fintype P₁]

/-- A function vanishing at the bottom sums against the projection as against the point. -/
theorem sum_proj_mul (p : OrthoschemeCone N r a b) (G : P₁ → ℝ) (hG : G a₁ = 0) :
    ∑ x₁, (h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁).weight x₁ * G x₁ =
      ∑ z, p.weight z * G (f₁ z) := by
  classical
  have e : ∀ x₁, (h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁).weight x₁ * G x₁ =
      ∑ z, if f₁ z = x₁ then p.weight z * G x₁ else 0 := fun x₁ => by
    by_cases hm : a₁ < x₁ ∧ x₁ ≤ b₁
    · simp only [proj, if_pos hm, Finset.sum_mul, ite_mul, zero_mul]
    · simp only [proj, if_neg hm, zero_mul]
      refine (Finset.sum_eq_zero fun z _ => ?_).symm
      split_ifs with hz
      · by_cases hw : p.weight z = 0
        · rw [hw, zero_mul]
        · obtain ⟨h₁, h₂⟩ := h.fst_mem z (Icc_of_weight_ne_zero hw)
          rw [hz] at h₁ h₂
          rw [show x₁ = a₁ from by_contra fun hne => hm ⟨h₁.lt_of_ne (Ne.symm hne), h₂⟩, hG,
            mul_zero]
      · rfl
  simp only [e]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by simp

open Classical in
/-- The weight from an element of the factor on. -/
theorem upSum_proj (p : OrthoschemeCone N r a b) {x₁ : P₁} (hx : a₁ < x₁) :
    upSum x₁ (h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁).weight =
      ∑ z, if x₁ ≤ f₁ z then p.weight z else 0 := by
  have := h.sum_proj_mul (N₁ := N₁) p (fun y => if x₁ ≤ y then (1 : ℝ) else 0)
    (if_neg fun hc => (hx.trans_le hc).false)
  simpa [upSum, mul_ite] using this

omit [Fintype P₁] in
/-- Projections keep points in one chamber. -/
theorem joined_proj {p q : OrthoschemeCone N r a b} (hj : Joined p q) :
    Joined (h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁) (h.proj q) := by
  classical
  refine (h.isChain_image hj fun _ hx =>
    hx.elim Icc_of_weight_ne_zero Icc_of_weight_ne_zero).mono fun x₁ hx => ?_
  rw [image_union]
  refine hx.imp (fun hx => ?_) (fun hx => ?_) <;>
    (simp only [mem_support, proj, ne_eq, ite_eq_right_iff, not_forall] at hx
     exact mem_image_support_of_sum_ne_zero hx.2)

theorem sum_weight_sub_proj_mul (p q : OrthoschemeCone N r a b) (G : P₁ → ℝ) (hG : G a₁ = 0) :
    ∑ x₁, ((h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁).weight x₁ - (h.proj q :
        OrthoschemeCone N₁ r₁ a₁ b₁).weight x₁) * G x₁ =
      ∑ z, (p.weight z - q.weight z) * G (f₁ z) := by
  simp only [sub_mul, Finset.sum_sub_distrib, h.sum_proj_mul _ G hG]

/-- The squared distance of the coordinates of two projections. -/
theorem sq_norm_vec_proj_sub (hN₁ : ∀ z, r₁ z ≤ N₁) (p q : OrthoschemeCone N r a b) :
    ‖vec (h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁) - vec (h.proj q)‖ ^ 2 =
      ∑ z, ∑ y, (p.weight z - q.weight z) * (p.weight y - q.weight y) *
        ((min (r₁ (f₁ z)) (r₁ (f₁ y)) - r₁ a₁ : ℕ) : ℝ) := by
  rw [sq_norm_vec_sub_eq_sum hN₁]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [h.sum_weight_sub_proj_mul p q _ (Finset.sum_eq_zero fun y _ => by simp)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [h.sum_weight_sub_proj_mul p q (fun y => ((min (r₁ (f₁ z)) (r₁ y) - r₁ a₁ : ℕ) : ℝ)) (by simp)]

variable [Fintype P₂]

/-- In a chamber the squared distances of the factors add up. -/
theorem sq_norm_vec_sub (hr : StrictMono r) (hr₁ : StrictMono r₁) (hr₂ : StrictMono r₂)
    (hN : ∀ z, r z ≤ N) (hN₁ : ∀ z, r₁ z ≤ N₁) (hN₂ : ∀ z, r₂ z ≤ N₂)
    {p q : OrthoschemeCone N r a b} (hj : Joined p q) :
    ‖vec p - vec q‖ ^ 2 =
      ‖vec (h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁) - vec (h.proj q)‖ ^ 2 +
        ‖vec (h.symm.proj p : OrthoschemeCone N₂ r₂ a₂ b₂) - vec (h.symm.proj q)‖ ^ 2 := by
  rw [h.sq_norm_vec_proj_sub hN₁, h.symm.sq_norm_vec_proj_sub hN₂, sq_norm_vec_sub_eq_sum hN,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : p.weight z - q.weight z = 0 ∨ p.weight y - q.weight y = 0
  · rcases h0 with h0 | h0 <;> simp [h0]
  push Not at h0
  have hmem : ∀ {x}, p.weight x - q.weight x ≠ 0 →
      x ∈ support p.weight ∪ support q.weight := fun {x} hx => by
    by_contra hc
    simp_all
  have hIcc : ∀ {x}, x ∈ support p.weight ∪ support q.weight → x ∈ Icc a b := fun hx =>
    hx.elim Icc_of_weight_ne_zero Icc_of_weight_ne_zero
  have key : ∀ {x x' : P}, x ∈ Icc a b → x' ∈ Icc a b → x ≤ x' →
      min (r x) (r x') - r a =
        (min (r₁ (f₁ x)) (r₁ (f₁ x')) - r₁ a₁) + (min (r₂ (f₂ x)) (r₂ (f₂ x')) - r₂ a₂) := by
    intro x x' hx hx' hle
    obtain ⟨e₁, e₂⟩ := (h.le_iff x hx x' hx').1 hle
    rw [min_eq_left (hr.monotone hle), min_eq_left (hr₁.monotone e₁),
      min_eq_left (hr₂.monotone e₂)]
    have := h.rank x hx
    have := hr₁.monotone (h.fst_mem x hx).1
    have := hr₂.monotone (h.snd_mem x hx).1
    have := hr.monotone hx.1
    omega
  rw [← mul_add, ← Nat.cast_add]
  congr 2
  rcases hj.total (hmem h0.1) (hmem h0.2) with hle | hle
  · exact key (hIcc (hmem h0.1)) (hIcc (hmem h0.2)) hle
  · simpa only [min_comm] using key (hIcc (hmem h0.2)) (hIcc (hmem h0.1)) hle

/-- Two points with the same projections are equal. -/
theorem eq_of_proj_eq {p q : OrthoschemeCone N r a b}
    (h₁ : (h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁) = h.proj q)
    (h₂ : (h.symm.proj p : OrthoschemeCone N₂ r₂ a₂ b₂) = h.symm.proj q) : p = q := by
  classical
  refine eq_of_forall_upSum_eq fun x hax hxb => ?_
  have hx : x ∈ Icc a b := ⟨hax.le, hxb⟩
  have hsplit : ∀ o : OrthoschemeCone N r a b, upSum x o.weight =
      ∑ z, if f₁ x ≤ f₁ z ∧ f₂ x ≤ f₂ z then o.weight z else 0 := fun o =>
    Finset.sum_congr rfl fun z _ => by
      by_cases hz : o.weight z = 0
      · simp [hz]
      · simp only [h.le_iff x hx z (Icc_of_weight_ne_zero hz)]
  have hfst : ∀ o : OrthoschemeCone N r a b, f₁ x = a₁ →
      upSum x o.weight = upSum (f₂ x) (h.symm.proj o : OrthoschemeCone N₂ r₂ a₂ b₂).weight := by
    intro o he
    have hlt : a₂ < f₂ x := (h.snd_mem x hx).1.lt_of_ne fun e' => hax.ne
      (le_antisymm hax.le ((h.le_iff x hx a ⟨le_rfl, h.le⟩).2
        ⟨by rw [h.map_bot, he], by rw [h.symm.map_bot, ← e']⟩))
    rw [hsplit, h.symm.upSum_proj o hlt]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : o.weight z = 0
    · simp [hz]
    · simp [he, (h.fst_mem z (Icc_of_weight_ne_zero hz)).1]
  rcases eq_or_ne (f₁ x) a₁ with he | he
  · rw [hfst p he, hfst q he, h₂]
  have hlt₁ : a₁ < f₁ x := (h.fst_mem x hx).1.lt_of_ne (Ne.symm he)
  rcases eq_or_ne (f₂ x) a₂ with he₂ | he₂
  · have hsnd : ∀ o : OrthoschemeCone N r a b, upSum x o.weight =
        upSum (f₁ x) (h.proj o : OrthoschemeCone N₁ r₁ a₁ b₁).weight := by
      intro o
      rw [hsplit, h.upSum_proj o hlt₁]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : o.weight z = 0
      · simp [hz]
      · simp [he₂, (h.snd_mem z (Icc_of_weight_ne_zero hz)).1]
    rw [hsnd, hsnd, h₁]
  have hlt₂ : a₂ < f₂ x := (h.snd_mem x hx).1.lt_of_ne (Ne.symm he₂)
  have hb : b ∈ Icc a b := ⟨h.le, le_rfl⟩
  have hmin : ∀ o : OrthoschemeCone N r a b, upSum x o.weight =
      min (upSum (f₁ x) (h.proj o : OrthoschemeCone N₁ r₁ a₁ b₁).weight)
        (upSum (f₂ x) (h.symm.proj o : OrthoschemeCone N₂ r₂ a₂ b₂).weight) := by
    intro o
    rw [hsplit, h.upSum_proj o hlt₁, h.symm.upSum_proj o hlt₂]
    exact sum_ite_and_eq_min o (fun z hz y hy hzy e => e.trans (h.mono hz hy hzy))
      (fun z hz y hy hzy e => e.trans (h.symm.mono hz hy hzy)) (h.mono hx hb hxb)
      (h.symm.mono hx hb hxb)
  rw [hmin, hmin, h₁, h₂]

end IsProduct

/-- The highest level of a pair of points: the larger total. -/
noncomputable def topLevel [Fintype P₁] [Fintype P₂] (p₁ : OrthoschemeCone N₁ r₁ a₁ b₁)
    (p₂ : OrthoschemeCone N₂ r₂ a₂ b₂) : ℝ :=
  max (∑ z, p₁.weight z) (∑ z, p₂.weight z)

open Classical in
/-- The weights of a pair of points: overlaps of their intervals of levels. -/
noncomputable def pairWeight [Fintype P₁] [Fintype P₂] (a b : P) (f₁ : P → P₁) (f₂ : P → P₂)
    (p₁ : OrthoschemeCone N₁ r₁ a₁ b₁) (p₂ : OrthoschemeCone N₂ r₂ a₂ b₂) (x : P) : ℝ :=
  (if x ∈ Icc a b then
    max 0 (min (upperLevel p₁ (topLevel p₁ p₂) (f₁ x)) (upperLevel p₂ (topLevel p₁ p₂) (f₂ x)) -
      max (lowerLevel p₁ (min (p₁.weight b₁) (p₂.weight b₂)) (f₁ x))
        (lowerLevel p₂ (min (p₁.weight b₁) (p₂.weight b₂)) (f₂ x)))
    else 0) + if x = b then min (p₁.weight b₁) (p₂.weight b₂) else 0

theorem pairWeight_comm [Fintype P₁] [Fintype P₂] (p₁ : OrthoschemeCone N₁ r₁ a₁ b₁)
    (p₂ : OrthoschemeCone N₂ r₂ a₂ b₂) (x : P) :
    pairWeight a b f₂ f₁ p₂ p₁ x = pairWeight a b f₁ f₂ p₁ p₂ x := by
  simp only [pairWeight, topLevel, max_comm, min_comm]

/-- Away from the top a non-zero weight is an overlap. -/
theorem overlap_of_pairWeight_ne_zero [Fintype P₁] [Fintype P₂] {p₁ : OrthoschemeCone N₁ r₁ a₁ b₁}
    {p₂ : OrthoschemeCone N₂ r₂ a₂ b₂} {x : P} (hx : pairWeight a b f₁ f₂ p₁ p₂ x ≠ 0)
    (hb : x ≠ b) : x ∈ Icc a b ∧
      max (lowerLevel p₁ (min (p₁.weight b₁) (p₂.weight b₂)) (f₁ x))
          (lowerLevel p₂ (min (p₁.weight b₁) (p₂.weight b₂)) (f₂ x)) <
        min (upperLevel p₁ (topLevel p₁ p₂) (f₁ x)) (upperLevel p₂ (topLevel p₁ p₂) (f₂ x)) := by
  classical
  rw [pairWeight, if_neg hb, add_zero] at hx
  split_ifs at hx with hI
  · refine ⟨hI, lt_of_not_ge fun hle => hx (max_eq_left (by linarith))⟩
  · exact absurd rfl hx

namespace IsProduct

variable [Fintype P₁] [Fintype P₂] (h : IsProduct r r₁ r₂ a b a₁ b₁ a₂ b₂ f₁ f₂)
include h

open Classical in
/-- The point with given projections. -/
noncomputable def pair (p₁ : OrthoschemeCone N₁ r₁ a₁ b₁) (p₂ : OrthoschemeCone N₂ r₂ a₂ b₂) :
    OrthoschemeCone N r a b where
  weight := pairWeight a b f₁ f₂ p₁ p₂
  mem x hx := by
    rcases eq_or_ne x b with rfl | hb
    · exact ⟨h.lt, le_rfl⟩
    obtain ⟨hI, hlt⟩ := overlap_of_pairWeight_ne_zero hx hb
    refine ⟨hI.1.lt_of_ne fun e => ?_, hI.2⟩
    subst e
    rw [h.map_bot, h.symm.map_bot, upperLevel, upperLevel, lowerLevel, lowerLevel, if_pos rfl,
      if_pos rfl, if_neg h.fst_lt.ne, if_neg h.snd_lt.ne, weight_bot, weight_bot, sub_zero,
      sub_zero, upSum_bot, upSum_bot, min_self] at hlt
    exact hlt.false
  chain x hx y hy _ := by
    rcases eq_or_ne x b with rfl | hxb
    · by_cases hyb : y = x
      · exact .inl hyb.ge
      · exact .inr (overlap_of_pairWeight_ne_zero hy hyb).1.2
    rcases eq_or_ne y b with rfl | hyb
    · exact .inl (overlap_of_pairWeight_ne_zero hx hxb).1.2
    obtain ⟨hxI, hx⟩ := overlap_of_pairWeight_ne_zero hx hxb
    obtain ⟨hyI, hy⟩ := overlap_of_pairWeight_ne_zero hy hyb
    simp only [max_lt_iff, lt_min_iff] at hx hy
    have key : ∀ {u v : P}, u ∈ Icc a b → v ∈ Icc a b → f₁ u < f₁ v → f₂ v < f₂ u →
        lowerLevel p₁ (min (p₁.weight b₁) (p₂.weight b₂)) (f₁ u) <
          upperLevel p₂ (topLevel p₁ p₂) (f₂ u) →
        lowerLevel p₂ (min (p₁.weight b₁) (p₂.weight b₂)) (f₂ v) <
          upperLevel p₁ (topLevel p₁ p₂) (f₁ v) → False :=
      fun {u v} hu hv h₁ h₂ hlu hlv => lt_irrefl _ <|
        ((upperLevel_le_lowerLevel (h.fst_mem u hu).1 h₁ (h.fst_mem v hv).2).trans_lt hlu).trans_le
          ((upperLevel_le_lowerLevel (h.snd_mem v hv).1 h₂ (h.snd_mem u hu).2).trans hlv.le)
    rcases le_or_le_of_overlap p₁ (h.fst_mem x hxI) (h.fst_mem y hyI) hx.1.1 hy.1.1 with
      h₁ | h₁ <;>
    rcases le_or_le_of_overlap p₂ (h.snd_mem x hxI) (h.snd_mem y hyI) hx.2.2 hy.2.2 with
      h₂ | h₂
    · exact .inl ((h.le_iff x hxI y hyI).2 ⟨h₁, h₂⟩)
    · rcases h₁.eq_or_lt with e | h₁'
      · exact .inr ((h.le_iff y hyI x hxI).2 ⟨e.ge, h₂⟩)
      · rcases h₂.eq_or_lt with e | h₂'
        · exact .inl ((h.le_iff x hxI y hyI).2 ⟨h₁, e.ge⟩)
        · exact (key hxI hyI h₁' h₂' hx.2.1 hy.1.2).elim
    · rcases h₁.eq_or_lt with e | h₁'
      · exact .inl ((h.le_iff x hxI y hyI).2 ⟨e.ge, h₂⟩)
      · rcases h₂.eq_or_lt with e | h₂'
        · exact .inr ((h.le_iff y hyI x hxI).2 ⟨h₁, e.ge⟩)
        · exact (key hyI hxI h₁' h₂' hy.2.1 hx.1.2).elim
    · exact .inr ((h.le_iff y hyI x hxI).2 ⟨h₁, h₂⟩)
  nonneg x hx := by
    rw [pairWeight, if_neg hx, add_zero]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem pair_symm (p₁ : OrthoschemeCone N₁ r₁ a₁ b₁) (p₂ : OrthoschemeCone N₂ r₂ a₂ b₂) :
    (h.symm.pair p₂ p₁ : OrthoschemeCone N r a b) = h.pair p₁ p₂ :=
  OrthoschemeCone.ext (funext fun x => pairWeight_comm p₁ p₂ x)

variable [Fintype P]

/-- The first projection of a pair. -/
theorem proj_pair (p₁ : OrthoschemeCone N₁ r₁ a₁ b₁) (p₂ : OrthoschemeCone N₂ r₂ a₂ b₂) :
    h.proj (h.pair p₁ p₂ : OrthoschemeCone N r a b) = p₁ := by
  classical
  refine OrthoschemeCone.ext (funext fun x₁ => ?_)
  by_cases hm : a₁ < x₁ ∧ x₁ ≤ b₁
  swap
  · simp only [proj, if_neg hm]
    exact (of_not_not fun hne => hm (p₁.mem x₁ hne)).symm
  set m := min (p₁.weight b₁) (p₂.weight b₂) with hmdef
  set M := topLevel p₁ p₂
  set u := upperLevel p₁ M x₁
  set d := lowerLevel p₁ m x₁
  have hx₁ : x₁ ∈ Icc a₁ b₁ := ⟨hm.1.le, hm.2⟩
  have hM : ∑ z, p₁.weight z ≤ M := le_max_left _ _
  have hdu : d ≤ u := lowerLevel_le_upperLevel h.fst_lt.ne hM (min_le_left _ _) hx₁
  have hbtop : (∑ z, if f₁ z = x₁ then (if z = b then m else 0) else 0) =
      if x₁ = b₁ then m else 0 := by
    rw [Finset.sum_eq_single b (fun z _ hz => by simp [hz]) (by simp), if_pos rfl, h.map_top]
    simp only [eq_comm]
  have hfib : (∑ z, if f₁ z = x₁ then
      (if z ∈ Icc a b then max 0 (min u (upperLevel p₂ M (f₂ z)) -
        max d (lowerLevel p₂ m (f₂ z))) else 0) else 0) = u - d := by
    have e : (∑ z, if f₁ z = x₁ then
        (if z ∈ Icc a b then max 0 (min u (upperLevel p₂ M (f₂ z)) -
          max d (lowerLevel p₂ m (f₂ z))) else 0) else 0) =
        ∑ y ∈ lowInterval a₂ b₂,
          max 0 (min u (upperLevel p₂ M y) - max d (lowerLevel p₂ m y)) := by
      simp only [← ite_and, ← Finset.sum_filter]
      refine Finset.sum_nbij f₂ (fun z hz => ?_) (fun z hz y hy e => ?_) (fun y hy => ?_)
        fun z _ => rfl
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simpa [lowInterval] using h.snd_mem z hz.2
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hz hy
        exact le_antisymm ((h.le_iff z hz.2 y hy.2).2 ⟨(hz.1.trans hy.1.symm).le, e.le⟩)
          ((h.le_iff y hy.2 z hz.2).2 ⟨(hy.1.trans hz.1.symm).le, e.ge⟩)
      · simp only [lowInterval, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hy
        obtain ⟨z, hz, e₁, e₂⟩ := h.exists_eq x₁ hx₁ y hy
        exact ⟨z, by simp [e₁, hz.1, hz.2], e₂⟩
    rw [e, Finset.sum_congr rfl fun y hy => max_zero_min_sub_max hdu
      (lowerLevel_le_upperLevel (o := p₂) (x := y) (M := M) (m := m) h.snd_lt.ne
        (le_max_right _ _) (min_le_right _ _) (by simpa [lowInterval] using hy)),
      sum_upperLevel_sub_lowerLevel p₂ h.snd_lt (fun s => max d (min u s)),
      min_eq_left (upperLevel_le hM hm.2), max_eq_right hdu,
      min_eq_right ((le_lowerLevel (min_le_left _ _) hm.2).trans hdu),
      max_eq_left (le_lowerLevel (min_le_left _ _) hm.2)]
  have e : ∀ z, (if f₁ z = x₁ then pairWeight a b f₁ f₂ p₁ p₂ z else 0) =
      (if f₁ z = x₁ then (if z ∈ Icc a b then max 0 (min u (upperLevel p₂ M (f₂ z)) -
        max d (lowerLevel p₂ m (f₂ z))) else 0) else 0) +
        if f₁ z = x₁ then (if z = b then m else 0) else 0 := fun z => by
    split_ifs with hz <;> simp_all [pairWeight, u, d, M]
  simp only [proj, if_pos hm, pair, e, Finset.sum_add_distrib, hfib, hbtop]
  simp only [u, d, upperLevel, lowerLevel, if_neg hm.1.ne']
  rcases eq_or_ne x₁ b₁ with rfl | hb
  · simp [upSum_top]
  · simp [hb]

variable (hr : StrictMono r) (hr₁ : StrictMono r₁) (hr₂ : StrictMono r₂) (hN : ∀ z, r z ≤ N)
  (hN₁ : ∀ z, r₁ z ≤ N₁) (hN₂ : ∀ z, r₂ z ≤ N₂)
include hr hr₁ hr₂ hN hN₁ hN₂

/-- The product distance is at most the distance. -/
theorem sqrt_sq_dist_proj_le (p q : OrthoschemeCone N r a b) :
    √(dist (h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁) (h.proj q) ^ 2 +
      dist (h.symm.proj p : OrthoschemeCone N₂ r₂ a₂ b₂) (h.symm.proj q) ^ 2) ≤ dist p q := by
  refine le_dist_of_forall_broken fun L hL => ?_
  induction hL with
  | refl => simp
  | @step x y L _ hj ih =>
    refine le_trans ?_ (add_le_add ih ((congrArg Real.sqrt
      (h.sq_norm_vec_sub hr hr₁ hr₂ hN hN₁ hN₂ hj)).ge.trans (Real.sqrt_sq (norm_nonneg _)).le))
    rw [← dist_eq_of_joined (h.joined_proj hj), ← dist_eq_of_joined (h.symm.joined_proj hj)]
    refine le_trans (Real.sqrt_le_sqrt (add_le_add ?_ ?_)) (sqrt_sq_add_sq_triangle _ _ _ _) <;>
      exact pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2

/-- Pairs are no further apart than in the product. -/
theorem dist_pair_le (p₁ q₁ : OrthoschemeCone N₁ r₁ a₁ b₁)
    (p₂ q₂ : OrthoschemeCone N₂ r₂ a₂ b₂) :
    dist (h.pair p₁ p₂ : OrthoschemeCone N r a b) (h.pair q₁ q₂) ≤
      √(dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2) := by
  classical
  obtain ⟨η, hη0, hη1, hη⟩ := hasGeodesics (a := a₁) (b := b₁) hr₁ hN₁ p₁ q₁
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := hasGeodesics (a := a₂) (b := b₂) hr₂ hN₂ p₂ q₂
  set H : ℝ → OrthoschemeCone N r a b := fun t => h.pair (η t) (θ t)
  rw [show h.pair p₁ p₂ = H 0 by simp [H, hη0, hθ0],
    show h.pair q₁ q₂ = H 1 by simp [H, hη1, hθ1]]
  have hηc : ∀ z, ContinuousOn (fun t => (η t).weight z) (Icc 0 1) := fun z =>
    (continuous_weight hr₁ hN₁ z).comp_continuousOn
      (LipschitzOnWith.of_dist_le_mul (K := ⟨dist p₁ q₁, dist_nonneg⟩) fun u hu t ht => by
        rw [hη u hu t ht, Real.dist_eq]; rfl).continuousOn
  have hθc : ∀ z, ContinuousOn (fun t => (θ t).weight z) (Icc 0 1) := fun z =>
    (continuous_weight hr₂ hN₂ z).comp_continuousOn
      (LipschitzOnWith.of_dist_le_mul (K := ⟨dist p₂ q₂, dist_nonneg⟩) fun u hu t ht => by
        rw [hθ u hu t ht, Real.dist_eq]; rfl).continuousOn
  have hH : ∀ z, ContinuousOn (fun t => (H t).weight z) (Icc 0 1) := fun z => by
    have hM : ContinuousOn (fun t => topLevel (η t) (θ t)) (Icc 0 1) :=
      (continuousOn_finsetSum _ fun z _ => hηc z).sup (continuousOn_finsetSum _ fun z _ => hθc z)
    have hm : ContinuousOn (fun t => min ((η t).weight b₁) ((θ t).weight b₂)) (Icc 0 1) :=
      (hηc b₁).inf (hθc b₂)
    have hU₁ : ∀ x, ContinuousOn (fun t => upSum x (η t).weight) (Icc 0 1) := fun x =>
      continuousOn_finsetSum _ fun z _ => by
        split_ifs <;> [exact hηc z; exact continuousOn_const]
    have hU₂ : ∀ x, ContinuousOn (fun t => upSum x (θ t).weight) (Icc 0 1) := fun x =>
      continuousOn_finsetSum _ fun z _ => by
        split_ifs <;> [exact hθc z; exact continuousOn_const]
    simp only [H, pair, pairWeight, upperLevel, lowerLevel]
    refine ContinuousOn.add ?_ ?_
    · by_cases hz : z ∈ Icc a b
      · simp only [if_pos hz]
        refine continuousOn_const.sup ((ContinuousOn.inf ?_ ?_).sub (ContinuousOn.sup ?_ ?_)) <;>
          split_ifs
        exacts [hM, hU₁ _, hM, hU₂ _, hm, (hU₁ _).sub (hηc _), hm, (hU₂ _).sub (hθc _)]
      · simp only [if_neg hz]
        exact continuousOn_const
    · split_ifs
      exacts [hm, continuousOn_const]
  set A : Finset P → Set ℝ := fun C => {t | t ∈ Icc (0 : ℝ) 1 ∧ ∀ z ∉ C, (H t).weight z = 0}
  have := dist_le_of_finite_closed_cover (γ := H) (v := √(dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2))
    (Finset.univ.filter fun C : Finset P => IsChain (· ≤ ·) (C : Set P)) A ?_ ?_ zero_le_one ?_
  · simpa using this
  · intro C _
    have : A C = Icc 0 1 ∩ ⋂ z, {t | t ∈ Icc (0 : ℝ) 1 ∧ (z ∉ C → (H t).weight z = 0)} := by
      ext t
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.1, fun z => ⟨h.1, h.2 z⟩⟩, fun h => ⟨h.1, fun z => (h.2 z).2⟩⟩
    rw [this]
    refine isClosed_Icc.inter (isClosed_iInter fun z => ?_)
    by_cases hz : z ∈ C
    · simpa [hz, Icc_def] using isClosed_Icc (a := (0 : ℝ)) (b := 1)
    · simpa [hz, inter_def] using (hH z).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : ℝ)))
  · intro C hC u hu t ht hut
    have hj : Joined (H u) (H t) := (Finset.mem_filter.1 hC).2.mono (union_subset
      (fun z hz => by_contra fun h => hz (hu.2 z h))
      (fun z hz => by_contra fun h => hz (ht.2 z h)))
    have e₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_vec_sub_le_dist (η u) (η t)) 2
    have e₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_vec_sub_le_dist (θ u) (θ t)) 2
    rw [hη u hu.1 t ht.1, mul_pow, sq_abs] at e₁
    rw [hθ u hu.1 t ht.1, mul_pow, sq_abs] at e₂
    have e := h.sq_norm_vec_sub hr hr₁ hr₂ hN hN₁ hN₂ hj
    simp only [H, ← h.pair_symm (η _) (θ _), h.symm.proj_pair] at e
    simp only [h.pair_symm, h.proj_pair] at e
    rw [dist_eq_of_joined hj, ← Real.sqrt_sq (norm_nonneg _), e, ← abs_of_nonneg
      (sub_nonneg.2 hut), ← Real.sqrt_sq_eq_abs (t - u), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    linarith
  · intro t ht
    refine ⟨Finset.univ.filter fun z => (H t).weight z ≠ 0, ?_, ht, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter]
    exact (H t).chain

/-- **The cone of a product interval is the product of the cones.** -/
theorem sq_dist_eq (p q : OrthoschemeCone N r a b) :
    dist p q ^ 2 = dist (h.proj p : OrthoschemeCone N₁ r₁ a₁ b₁) (h.proj q) ^ 2 +
      dist (h.symm.proj p : OrthoschemeCone N₂ r₂ a₂ b₂) (h.symm.proj q) ^ 2 := by
  have e : ∀ o : OrthoschemeCone N r a b, (h.pair (h.proj o : OrthoschemeCone N₁ r₁ a₁ b₁)
      (h.symm.proj o : OrthoschemeCone N₂ r₂ a₂ b₂) : OrthoschemeCone N r a b) = o := fun o =>
    h.eq_of_proj_eq (N₁ := N₁) (N₂ := N₂) (h.proj_pair _ _)
      (by rw [← h.pair_symm, h.symm.proj_pair])
  have h₁ := h.dist_pair_le hr hr₁ hr₂ hN hN₁ hN₂ (h.proj p) (h.proj q) (h.symm.proj p)
    (h.symm.proj q)
  rw [e, e] at h₁
  rw [le_antisymm h₁ (h.sqrt_sq_dist_proj_le hr hr₁ hr₂ hN hN₁ hN₂ p q),
    Real.sq_sqrt (by positivity)]

/-- The cone of a product interval is CAT(0) when both factors are. -/
theorem isCATZeroSet_univ (h₁ : IsCATZeroSet (univ : Set (OrthoschemeCone N₁ r₁ a₁ b₁)))
    (h₂ : IsCATZeroSet (univ : Set (OrthoschemeCone N₂ r₂ a₂ b₂))) :
    IsCATZeroSet (univ : Set (OrthoschemeCone N r a b)) :=
  h₁.of_sq_dist_eq h₂ (f := h.proj) (g := h.symm.proj)
    (fun p _ q _ => h.sq_dist_eq hr hr₁ hr₂ hN hN₁ hN₂ p q) (fun _ _ => ⟨trivial, trivial⟩)
    fun p₁ _ p₂ _ => ⟨h.pair p₁ p₂, trivial, h.proj_pair p₁ p₂, by
      rw [← h.pair_symm, h.symm.proj_pair]⟩

end IsProduct

variable [Fintype P] [Fintype P₁] [Fintype P₂]

/-- **An interval isomorphic to a product has a CAT(0) cone** when the cones of the factors are
CAT(0). -/
theorem isCATZeroSet_univ_of_prod (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (hr₁ : StrictMono r₁)
    (hN₁ : ∀ z, r₁ z ≤ N₁) (hr₂ : StrictMono r₂) (hN₂ : ∀ z, r₂ z ≤ N₂) (hab : a ≤ b)
    (f : Icc a b ≃ Icc a₁ b₁ × Icc a₂ b₂) (hf : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (hrank : ∀ x : Icc a b, r x + r₁ a₁ + r₂ a₂ = r₁ (f x).1 + r₂ (f x).2 + r a)
    (h₁ : IsCATZeroSet (univ : Set (OrthoschemeCone N₁ r₁ a₁ b₁)))
    (h₂ : IsCATZeroSet (univ : Set (OrthoschemeCone N₂ r₂ a₂ b₂))) :
    IsCATZeroSet (univ : Set (OrthoschemeCone N r a b)) := by
  classical
  set A : Icc a b := ⟨a, le_rfl, hab⟩
  have hle₁ : a₁ ≤ b₁ := (f A).1.2.1.trans (f A).1.2.2
  have hle₂ : a₂ ≤ b₂ := (f A).2.2.1.trans (f A).2.2.2
  rcases hle₁.eq_or_lt with e | hlt₁
  · -- the first factor is a point
    subst e
    have hs : ∀ u : Icc a₁ a₁, (u : P₁) = a₁ := fun u => le_antisymm u.2.2 u.2.1
    have : Unique (Icc a₁ a₁) := ⟨⟨⟨a₁, le_rfl, le_rfl⟩⟩, fun u => Subtype.ext (hs u)⟩
    obtain ⟨e⟩ := nonempty_isometryEquiv_of_le_iff hN hN₂ hab
      (f.trans (Equiv.uniqueProd (Icc a₂ b₂) (Icc a₁ a₁))) (fun x y => by
        refine Iff.trans ?_ (hf x y)
        simp only [Equiv.trans_apply, Equiv.uniqueProd_apply, Prod.le_def, ← Subtype.coe_le_coe,
          hs, le_refl, true_and]) (fun x => by
        have := hrank x
        simp only [hs, Equiv.trans_apply, Equiv.uniqueProd_apply] at this ⊢
        omega)
    exact h₂.univ_of_isometryEquiv e.symm
  rcases hle₂.eq_or_lt with e | hlt₂
  · -- the second factor is a point
    subst e
    have hs : ∀ u : Icc a₂ a₂, (u : P₂) = a₂ := fun u => le_antisymm u.2.2 u.2.1
    have : Unique (Icc a₂ a₂) := ⟨⟨⟨a₂, le_rfl, le_rfl⟩⟩, fun u => Subtype.ext (hs u)⟩
    obtain ⟨e⟩ := nonempty_isometryEquiv_of_le_iff hN hN₁ hab
      (f.trans (Equiv.prodUnique (Icc a₁ b₁) (Icc a₂ a₂))) (fun x y => by
        refine Iff.trans ?_ (hf x y)
        simp only [Equiv.trans_apply, Equiv.prodUnique_apply, Prod.le_def, ← Subtype.coe_le_coe,
          hs, le_refl, and_true]) (fun x => by
        have := hrank x
        simp only [hs, Equiv.trans_apply, Equiv.prodUnique_apply] at this ⊢
        omega)
    exact h₁.univ_of_isometryEquiv e.symm
  have hp : IsProduct r r₁ r₂ a b a₁ b₁ a₂ b₂
      (fun x => if hx : x ∈ Icc a b then ((f ⟨x, hx⟩).1 : P₁) else a₁)
      (fun x => if hx : x ∈ Icc a b then ((f ⟨x, hx⟩).2 : P₂) else a₂) :=
    { le := hab
      fst_lt := hlt₁
      snd_lt := hlt₂
      fst_mem := fun x hx => by simp only [dif_pos hx]; exact (f _).1.2
      snd_mem := fun x hx => by simp only [dif_pos hx]; exact (f _).2.2
      le_iff := fun x hx y hy => by
        simp only [dif_pos hx, dif_pos hy]
        exact (hf ⟨x, hx⟩ ⟨y, hy⟩).symm
      exists_eq := fun x₁ hx₁ x₂ hx₂ => by
        refine ⟨_, (f.symm (⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩)).2, ?_⟩
        simp
      rank := fun x hx => by simpa only [dif_pos hx] using hrank ⟨x, hx⟩ }
  exact hp.isCATZeroSet_univ hr hr₁ hr₂ hN hN₁ hN₂ h₁ h₂

end Geometry.OrthoschemeCone
