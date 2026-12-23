/-
The sign of a pinch: a step with two thick sides there and back.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CircleSign
import Canon.Lemmas.FoamCategories.Reidemeister.StepCrossings
import Canon.Lemmas.FoamCategories.Reidemeister.StepDual

/-!
# The sign of a pinch

A membrane of thickness two along whose cycle the second web is thick on two sides brings two
strands together.  The weights of such a step and of the step back have the product minus one if
the strands have different pigments.  If both have the pigment `a` and `e` is the other pigment of
the membrane, it is minus the quotient of `∏ (x_a - x_j)` by `∏ (x_e - x_j)` over the pigments `j`
outside the membrane.

* `FoamCat.turnFlow_of_runs`: where the pigments leave the cycle.
* `FoamCat.transferWeight_of_runs`: **the product of the two weights.**
-/

open GlFoam Triangulation LinkPoly.FoamEvaluation

namespace FoamCat

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {left : Bool}

/-- Among the pairs of pigments one is made of two given ones. -/
theorem card_pair_eq_one {a b : Fin N} (hab : a ≠ b) :
    ∑ p ∈ pigmentPairs N, (if p.1 = a ∧ p.2 = b ∨ p.1 = b ∧ p.2 = a then (1 : ℤ) else 0) = 1 := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [Finset.sum_eq_single (a, b)]
    · simp
    · rintro ⟨i, j⟩ hp hne
      have hlt := (Finset.mem_filter.1 hp).2
      refine if_neg ?_
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [hne rfl, lt_asymm h hlt]
    · exact fun hp => absurd (by simpa [pigmentPairs] using h) hp
  · rw [Finset.sum_eq_single (b, a)]
    · simp
    · rintro ⟨i, j⟩ hp hne
      have hlt := (Finset.mem_filter.1 hp).2
      refine if_neg ?_
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [lt_asymm h hlt, hne rfl]
    · exact fun hp => absurd (by simpa [pigmentPairs] using h) hp

section Two

variable (h : IsCycleStep Γ Γ' 2 P left) {u v : Fin n}
  (hflow : ∀ k, Γ'.netFlow (P k) (P (k + 1)) = if k = u ∨ k = v then 2 else 1)
  (huv : u ≠ v) (hu : u + 1 ≠ v) (hv : v + 1 ≠ u)
include h hflow huv hu hv

/-- **Where the pigments leave the cycle**: the pigment `a` of the first run comes in before `u` and
leaves after `v`, the pigment `b` of the second comes in before `v` and leaves after `u`. -/
theorem turnFlow_of_runs {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) {a b : Fin N}
    (ha : ∀ i, Γ.pigmentFlow γ i (P (u - 1)) (P u) = -if i = a then 1 else 0)
    (hb : ∀ i, Γ.pigmentFlow γ i (P (u + 1)) (P (u + 1 + 1)) = -if i = b then 1 else 0)
    (x : Fin N) (k : Fin n) :
    turnFlow Γ γ P x k = (if k = u + 1 ∧ x = b ∨ k = v + 1 ∧ x = a then 1 else 0) -
      if k = u ∧ x = a ∨ k = v ∧ x = b then 1 else 0 := by
  obtain ⟨a', b', ha', hb', hvb, hva, -⟩ := h.exists_runs hflow rfl huv hu hv hγ
  obtain rfl : a = a' := by simpa [ha'] using ha a
  obtain rfl : b = b' := by simpa [hb'] using hb b
  have hne : ∀ w : Fin n, w + 1 ≠ w := fun w => (fin_succ_ne h.three_le w).1
  have hz : ∀ w, w = u ∨ w = v → ∀ x, Γ.pigmentFlow γ x (P w) (P (w + 1)) = 0 := fun w hw x =>
    pigmentFlow_eq_zero_of_netFlow hγ (by
      have := h.netFlow_side w
      rw [hflow w, if_pos hw] at this
      omega) x
  by_cases h₁ : k = u
  · subst h₁
    rw [turnFlow, ha', hz k (.inl rfl)]
    simp [(hne _).symm, hv.symm, huv]
  by_cases h₂ : k = u + 1
  · subst h₂
    rw [turnFlow, add_sub_cancel_right, hb', hz u (.inl rfl)]
    simp [hne, hu, huv]
  by_cases h₃ : k = v
  · subst h₃
    rw [turnFlow, hvb, hz k (.inr rfl)]
    simp [(hne _).symm, hu.symm, huv.symm]
  by_cases h₄ : k = v + 1
  · subst h₄
    rw [turnFlow, add_sub_cancel_right, hva, hz v (.inr rfl)]
    simp [hne, hv, huv.symm]
  simp only [h₁, h₂, h₃, h₄, false_and, or_self, if_false, sub_zero]
  refine turnFlow_eq_zero h.injective h.three_le hγ h.valence h.joins_side ?_ x
  have e₀ := h.netFlow_side (k - 1)
  have e₁ := h.netFlow_side k
  have hk : ¬ (k - 1 = u ∨ k - 1 = v) := by
    rintro (e | e) <;> rw [sub_eq_iff_eq_add] at e
    exacts [h₂ e, h₄ e]
  rw [hflow, if_neg hk, sub_add_cancel] at e₀
  rw [hflow, if_neg (by tauto)] at e₁
  omega

variable (D D' : MvPolynomial.symmetricSubalgebra (Fin 2) ℤ) (c : Colouring N h.foam) {a b : Fin N}
  (ha : ∀ i, Γ.pigmentFlow ((h.slab D).bottomPigments c) i (P (u - 1)) (P u) =
    -if i = a then 1 else 0)
  (hb : ∀ i, Γ.pigmentFlow ((h.slab D).bottomPigments c) i (P (u + 1)) (P (u + 1 + 1)) =
    -if i = b then 1 else 0)
include ha hb

open Classical in
/-- The monochrome surface of a pigment of the membrane has the Euler characteristic one less the
runs that have it. -/
theorem eulerChar_monochrome_of_runs (i : Fin N) :
    eulerChar (h.slab D).vertex (c.monochrome i) =
      if i ∈ c.1 h.membraneFacet then 1 - (if i = a then 1 else 0) - (if i = b then 1 else 0)
      else 0 := by
  have e := h.two_mul_eulerChar_monochrome D c i
  have turn := turnFlow_of_runs h hflow huv hu hv ((h.slab D).isColouring_bottomPigments c) ha hb i
  have hne : ∀ w : Fin n, w ≠ w + 1 := fun w => ((fin_succ_ne h.three_le w).1 ·.symm)
  have hcard : ((Finset.univ.filter fun k =>
      turnFlow Γ ((h.slab D).bottomPigments c) P i k ≠ 0).card : ℤ) =
        2 * ((if i = a then 1 else 0) + if i = b then 1 else 0) := by
    rw [Finset.natCast_card_filter, ← Finset.sum_subset
      (Finset.subset_univ ({u, u + 1, v, v + 1} : Finset (Fin n)))
      fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [turn, hk]]
    rw [Finset.sum_insert (by simp [huv, hne, hv.symm]),
      Finset.sum_insert (by simp [hu, huv, add_left_inj]), Finset.sum_pair (hne v)]
    simp only [turn]
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      simp [hia, hib, huv, huv.symm, hu, hu.symm, hv, hv.symm, hne, (hne _).symm] <;> ring
  rw [hcard] at e
  split_ifs at e ⊢ <;> omega

open Classical in
/-- The splits that the step adds, for two pigments. -/
theorem card_splits_of_runs (i j : Fin N) :
    (Finset.univ.filter fun k => Γ'.pigmentFlow ((h.slab D).topPigments c) i (P k) (P (k + 1)) = 1 ∧
        turnFlow Γ ((h.slab D).bottomPigments c) P j k = 1).card =
      (if i ∈ c.1 h.membraneFacet ∧ i ≠ b ∧ j = b then 1 else 0) +
        if i ∈ c.1 h.membraneFacet ∧ i ≠ a ∧ j = a then 1 else 0 := by
  have turn := turnFlow_of_runs h hflow huv hu hv ((h.slab D).isColouring_bottomPigments c) ha hb j
  have hne : ∀ w : Fin n, w + 1 ≠ w := fun w => (fin_succ_ne h.three_le w).1
  obtain ⟨hamem, hbmem⟩ := h.mem_membrane_of_runs D hflow rfl c ha hb
  obtain ⟨a', b', ha', -, -, hva, -⟩ := h.exists_runs hflow rfl huv hu hv
    ((h.slab D).isColouring_bottomPigments c)
  obtain rfl : a = a' := by simpa [ha'] using ha a
  -- the pigment that leaves and the one that stays
  have t₁ : turnFlow Γ ((h.slab D).bottomPigments c) P j (u + 1) = 1 ↔ j = b := by
    rw [turn]
    by_cases hj : j = b <;> simp [hj, hne, hu, huv]
  have t₂ : turnFlow Γ ((h.slab D).bottomPigments c) P j (v + 1) = 1 ↔ j = a := by
    rw [turn]
    by_cases hj : j = a <;> simp [hj, hne, hv, huv.symm]
  have s₁ : Γ'.pigmentFlow ((h.slab D).topPigments c) i (P (u + 1)) (P (u + 1 + 1)) = 1 ↔
      i ∈ c.1 h.membraneFacet ∧ i ≠ b := by
    rw [h.pigmentFlow_side D c, hb]
    by_cases hi : i = b
    · simp [hi, hbmem]
    · simp [hi]
  have s₂ : Γ'.pigmentFlow ((h.slab D).topPigments c) i (P (v + 1)) (P (v + 1 + 1)) = 1 ↔
      i ∈ c.1 h.membraneFacet ∧ i ≠ a := by
    rw [h.pigmentFlow_side D c, hva]
    by_cases hi : i = a
    · simp [hi, hamem]
    · simp [hi]
  rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ ({u + 1, v + 1} : Finset (Fin n)))
      fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [turn, if_neg]
        simp only [hk, false_and, or_self, if_false]
        split_ifs <;> omega,
    Finset.sum_pair (by simpa using huv)]
  simp only [t₁, t₂, s₁, s₂, and_assoc]

open Classical in
/-- **The splits of both webs** are an odd number for all pairs of pigments if the runs differ and
an even one if not. -/
theorem exists_sum_splits_of_runs :
    ∃ t : ℤ, ∑ p ∈ pigmentPairs N,
        (((Γ.upCrossings ((h.slab D).bottomPigments c) p.1 p.2).ncard : ℤ) +
          (Γ'.upCrossings ((h.slab D).topPigments c) p.1 p.2).ncard) =
      2 * t + if a = b then 0 else 1 := by
  obtain ⟨hamem, hbmem⟩ := h.mem_membrane_of_runs D hflow rfl c ha hb
  have hcard : (c.1 h.membraneFacet).card = 2 := h.card_membrane c
  have step := fun p : Fin N × Fin N => (ncard_upCrossings_step h D c (fun k => by
    have := h.netFlow_side k
    rw [hflow k] at this
    split_ifs at this <;> omega) (fun k => by rw [hflow k]; split_ifs <;> omega) p.1 p.2).trans
      (congrArg _ (card_splits_of_runs h hflow huv hu hv D c ha hb _ _))
  by_cases hab : a = b
  · subst hab
    refine ⟨∑ p ∈ pigmentPairs N, (((Γ.upCrossings ((h.slab D).bottomPigments c) p.1 p.2).ncard : ℤ)
      + if (if left then p.1 else p.2) ∈ c.1 h.membraneFacet ∧ (if left then p.1 else p.2) ≠ a ∧
        (if left then p.2 else p.1) = a then 1 else 0), ?_⟩
    rw [if_pos rfl, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [step]
    push_cast
    ring
  · have hS : c.1 h.membraneFacet = {a, b} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hamem (Finset.singleton_subset_iff.2 hbmem))
      (by rw [hcard, Finset.card_pair hab])).symm
    refine ⟨∑ p ∈ pigmentPairs N, ((Γ.upCrossings ((h.slab D).bottomPigments c) p.1 p.2).ncard : ℤ),
      ?_⟩
    rw [if_neg hab, ← card_pair_eq_one hab, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have key : ∀ x y, ((if x ∈ ({a, b} : Finset (Fin N)) ∧ x ≠ b ∧ y = b then (1 : ℤ) else 0) +
        if x ∈ ({a, b} : Finset (Fin N)) ∧ x ≠ a ∧ y = a then 1 else 0) =
          if x = a ∧ y = b ∨ x = b ∧ y = a then 1 else 0 := fun x y => by
      by_cases h₁ : x = a
      · subst h₁
        by_cases h₂ : y = b <;> simp [hab, h₂]
      · by_cases h₂ : x = b
        · subst h₂
          by_cases h₃ : y = a <;> simp [h₁, h₃]
        · simp [h₁, h₂]
    rw [step, hS]
    push_cast
    rw [two_mul, add_assoc, key]
    cases left
    · refine congrArg _ (congrArg _ (if_congr ?_ rfl rfl))
      simp only [Bool.false_eq_true, if_false]
      tauto
    · rfl

open Classical in
/-- The bichrome surfaces, for all pairs of pigments. -/
theorem eulerChar_bichrome_eq_of_runs (i j : Fin N) :
    eulerChar (h.slab D).vertex (c.bichrome i j) =
      if (i ∈ c.1 h.membraneFacet ↔ j ∈ c.1 h.membraneFacet) then 0
      else if i ∈ c.1 h.membraneFacet then 1 - (if i = a then 1 else 0) - (if i = b then 1 else 0)
      else 1 - (if j = a then 1 else 0) - if j = b then 1 else 0 := by
  have e := h.two_mul_eulerChar_bichrome D c i j
  by_cases hij : i ∈ c.1 h.membraneFacet ↔ j ∈ c.1 h.membraneFacet
  · rw [if_pos hij] at e ⊢
    omega
  rw [if_neg hij] at e ⊢
  by_cases hi : i ∈ c.1 h.membraneFacet
  · rw [if_pos hi]
    exact h.eulerChar_bichrome_of_runs D hflow rfl huv hu hv c ha hb hi fun hj => hij (by tauto)
  · rw [if_neg hi,
      ← h.eulerChar_bichrome_of_runs D hflow rfl huv hu hv c ha hb (i := j) (by tauto) hi]
    have e' := h.two_mul_eulerChar_bichrome D c j i
    rw [if_neg fun q => hij q.symm] at e'
    simp only [ne_comm (a := turnFlow Γ ((h.slab D).bottomPigments c) P j _)] at e'
    omega

/-- **The weight of a pinch.**  A step whose membrane brings two runs together has, with the step
back, the weight minus one if the runs have different pigments, and otherwise minus a quotient of
the two products over the pigments outside the membrane. -/
theorem transferWeight_of_runs (c' : Colouring N h.symm.foam)
    (hb' : (h.symm.slab D').bottomPigments c' = (h.slab D).topPigments c)
    (ht' : (h.symm.slab D').topPigments c' = (h.slab D).bottomPigments c)
    (fb : FoamBetween.IsFillable ((h.slab D).bottomPigments c))
    (ft : FoamBetween.IsFillable ((h.slab D).topPigments c)) :
    (a ≠ b → SlabFoam.transferWeight (h.slab D) c * SlabFoam.transferWeight (h.symm.slab D') c' =
      -1) ∧
    ∀ e, a = b → e ≠ a → c.1 h.membraneFacet = {a, e} →
      SlabFoam.transferWeight (h.slab D) c * SlabFoam.transferWeight (h.symm.slab D') c' =
        -((∏ j ∈ (Finset.univ.erase a).erase e, diagonal ℤ a j) /
          ∏ j ∈ (Finset.univ.erase a).erase e, diagonal ℤ e j) := by
  classical
  obtain ⟨hamem, hbmem⟩ := h.mem_membrane_of_runs D hflow rfl c ha hb
  have hcard : (c.1 h.membraneFacet).card = 2 := h.card_membrane c
  have hz : Γ.netFlow (P u) (P (u + 1)) = 0 := by
    have := h.netFlow_side u
    rw [hflow u, if_pos (.inl rfl)] at this
    omega
  have w := transferWeight_mul_symm h D D' (h.hasExits_of_bottom ⟨u, hz.le⟩ ⟨u, hz.ge⟩) c c' hb' ht'
    fb ft
  obtain ⟨t, ht⟩ := exists_sum_splits_of_runs h hflow huv hu hv D c ha hb
  have mono := eulerChar_monochrome_of_runs h hflow huv hu hv D c ha hb
  have bi := eulerChar_bichrome_eq_of_runs h hflow huv hu hv D c ha hb
  rw [ht] at w
  refine ⟨fun hab => w.trans ?_, fun e hab hea hS => w.trans ?_⟩
  · have hS : c.1 h.membraneFacet = {a, b} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hamem (Finset.singleton_subset_iff.2 hbmem))
      (by rw [hcard, Finset.card_pair hab])).symm
    have key : ∀ i ∈ c.1 h.membraneFacet,
        (1 : ℤ) - (if i = a then 1 else 0) - (if i = b then 1 else 0) = 0 := fun i hi => by
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [hab]
      · simp [Ne.symm hab]
    have m₀ : ∀ i, eulerChar (h.slab D).vertex (c.monochrome i) = 0 := fun i => by
      rw [mono]
      exact ite_eq_right_iff.2 (key i)
    have b₀ : ∀ i j, eulerChar (h.slab D).vertex (c.bichrome i j) = 0 := fun i j => by
      rw [bi]
      refine ite_eq_left_iff.2 fun h₁ => ?_
      by_cases h₂ : i ∈ c.1 h.membraneFacet
      · rw [if_pos h₂]
        exact key i h₂
      · rw [if_neg h₂]
        exact key j (by tauto)
    rw [Finset.sum_eq_zero fun i _ => by rw [m₀, mul_zero],
      Finset.prod_eq_one fun p _ => by rw [b₀, zpow_zero], if_neg hab, zero_add, div_one,
      zpow_add₀ (neg_ne_zero.2 one_ne_zero), (even_two_mul t).neg_one_zpow, one_mul, zpow_one]
  · subst hab
    have hm : ∀ i, i ∈ c.1 h.membraneFacet ↔ i = a ∨ i = e := fun i => by
      rw [hS, Finset.mem_insert, Finset.mem_singleton]
    have m₀ : ∀ i : Fin N, ((i : ℕ) + 1 : ℤ) * eulerChar (h.slab D).vertex (c.monochrome i) =
        (if i = e then ((e : ℕ) + 1 : ℤ) else 0) - if i = a then ((a : ℕ) + 1 : ℤ) else 0 :=
      fun i => by
        rw [mono]
        by_cases h₁ : i = a
        · subst h₁
          simp [hm, Ne.symm hea]
        · by_cases h₂ : i = e
          · subst h₂
            simp [hm, hea]
          · simp [hm, h₁, h₂]
    have da : diagonal ℤ a e ≠ 0 := diagonal_ne_zero (Ne.symm hea)
    have de : diagonal ℤ e a ≠ 0 := diagonal_ne_zero hea
    have b₀ : ∀ p ∈ pigmentPairs N, diagonal ℤ p.1 p.2 ^
          eulerChar (h.slab D).vertex (c.bichrome p.1 p.2) =
        (if p.1 = e ∨ p.2 = e then diagonal ℤ p.1 p.2 else 1) /
          if p.1 = a ∨ p.2 = a then diagonal ℤ p.1 p.2 else 1 := by
      rintro ⟨i, j⟩ hp
      have hij : i < j := (Finset.mem_filter.1 hp).2
      rw [bi]
      simp only [hm]
      have hne : ∀ {x}, i = x → j ≠ x := fun h₁ h₂ => hij.ne (h₁.trans h₂.symm)
      by_cases h₁ : i = a
      · have h₂ := hne h₁
        by_cases h₃ : j = e <;> simp [h₁, h₂, h₃, hea, Ne.symm hea, da]
      · by_cases h₂ : i = e
        · have h₃ := hne h₂
          by_cases h₄ : j = a <;> simp [h₂, h₃, h₄, hea, Ne.symm hea, de]
        · by_cases h₃ : j = a
          · simp [h₁, h₂, h₃, Ne.symm hea]
          · by_cases h₄ : j = e <;> simp [h₁, h₂, h₃, h₄, hea]
    rw [Finset.sum_congr rfl fun i _ => m₀ i, Finset.prod_congr rfl b₀, Finset.prod_div_distrib,
      ← Finset.prod_filter, ← Finset.prod_filter, prod_pigmentPairs_mem, prod_pigmentPairs_mem,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _), if_pos rfl]
    have hne : (-1 : RatFun (Fin N) ℤ) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have hsign : (-1 : RatFun (Fin N) ℤ) ^ (((e : ℕ) : ℤ) + 1 - ((a : ℕ) + 1) + (2 * t + 0)) =
        (-1) ^ (e : ℕ) / (-1) ^ (a : ℕ) := by
      rw [show ((e : ℕ) : ℤ) + 1 - ((a : ℕ) + 1) + (2 * t + 0) = (e : ℕ) - (a : ℕ) + 2 * t by ring,
        zpow_add₀ hne, (even_two_mul t).neg_one_zpow, mul_one, zpow_sub₀ hne, zpow_natCast,
        zpow_natCast]
    have hprod : ∀ x y : Fin N, y ≠ x → ∏ j ∈ Finset.univ.erase x, diagonal ℤ x j =
        diagonal ℤ x y * ∏ j ∈ (Finset.univ.erase x).erase y, diagonal ℤ x j := fun x y hxy =>
      (Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hxy, Finset.mem_univ _⟩)).symm
    have hA : ∏ j ∈ (Finset.univ.erase a).erase e, diagonal ℤ a j ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j hj =>
        diagonal_ne_zero (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
    have hE : ∏ j ∈ (Finset.univ.erase a).erase e, diagonal ℤ e j ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j hj => diagonal_ne_zero (Finset.ne_of_mem_erase hj).symm
    have hanti : diagonal ℤ e a = -diagonal ℤ a e := by
      simp [LinkPoly.FoamEvaluation.diagonal]
    rw [hsign, hprod e a (Ne.symm hea), hprod a e hea, Finset.erase_right_comm, hanti]
    have h₁ : (-1 : RatFun (Fin N) ℤ) ^ (e : ℕ) ≠ 0 := pow_ne_zero _ hne
    have h₂ : (-1 : RatFun (Fin N) ℤ) ^ (a : ℕ) ≠ 0 := pow_ne_zero _ hne
    field_simp

end Two

end FoamCat
