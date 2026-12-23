/-
Broken polygons of a nice code come in pairs.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Meeting
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Pi.Interval

/-!
# Counts of broken polygons

The splits of a domain of index two into two domains of index one come in pairs.  At a reflex end
there are two of them; without one, the two parts have no common corner and can be taken in the
other order.  So the broken polygons of a nice code come in pairs.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.exists_swap`: the two parts in the other order.
* `FloerTheory.BorderedUniqueness.CodeSquare.even_sum_polygonCount`: the counts of broken polygons
  are even.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {x y z : Finset (Fin m)} {D A B : Fin m × ZMod 4 → ℤ}

/-- A set is determined by the alternating sums of a domain into it. -/
theorem eq_of_isDomain {φ : Fin m × ZMod 4 → ℤ} (h₁ : HeegaardFloer.IsDomain edge P φ x y)
    (h₂ : HeegaardFloer.IsDomain edge P φ x z) : y = z := by
  ext p
  have e₁ := h₁.2.2 p
  rw [h₂.2.2 p] at e₁
  by_cases hy : p ∈ y <;> by_cases hz : p ∈ z <;>
    simp only [hy, hz, if_true, if_false] at e₁ ⊢ <;> omega

variable (hN : IsNiceClosedCode edge circ P)

include hN in
/-- **Without a common corner the two parts can be taken in the other order.** -/
theorem exists_swap (hx : IsGenerator circ x) (hz : IsGenerator circ z)
    (hS : IsSplit hN.dart P x z D y A B) (hfree : ∀ p ∈ y, p ∈ x ∨ p ∈ z) :
    ∃ y', IsSplit hN.dart P x z D y' B A ∧ A ≠ B := by
  set y' := univ.filter fun p => ((if p ∈ x then 1 else 0) + (if p ∈ z then 1 else 0) -
    (if p ∈ y then 1 else 0) : ℤ) = 1 with hy'
  have key : ∀ p, (if p ∈ y' then 1 else 0 : ℤ) =
      (if p ∈ x then 1 else 0) + (if p ∈ z then 1 else 0) - (if p ∈ y then 1 else 0) := by
    intro p
    by_cases h₁ : p ∈ x <;> by_cases h₂ : p ∈ z <;> by_cases h₃ : p ∈ y <;>
      simp [hy', h₁, h₂, h₃]
    · obtain ⟨q, hq⟩ := card_eq_one.1 (hS.generator false (circ (p, false)))
      obtain ⟨hqy, hqc⟩ := mem_filter.1 (hq.symm ▸ mem_singleton_self q)
      rcases hfree q hqy with w | w
      · exact h₃ (eq_of_circ_eq hx h₁ w hqc ▸ hqy)
      · exact h₃ (eq_of_circ_eq hz h₂ w hqc ▸ hqy)
    · exact (hfree p h₃).elim h₁ h₂
  have hgen : IsGenerator circ y' := isGenerator_of_sum_eq hx fun s i => by
    have e : ∀ t : Finset (Fin m), IsGenerator circ t → ∑ p, (if p ∈ t then 1 else 0 : ℤ) *
        (if circ (p, s) = i then 1 else 0) = 1 := fun t ht => by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, sum_boole, ht s i,
        Nat.cast_one]
    simp only [key, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, e x hx, e z hz,
      e y hS.generator]
    norm_num
  have hB : HeegaardFloer.IsDomain edge P B x y' :=
    ⟨hS.second.domain.1, hS.second.domain.2.1, fun p => by
      rw [hS.second.domain.2.2 p, key]; ring⟩
  have hA : HeegaardFloer.IsDomain edge P A y' z :=
    ⟨hS.first.domain.1, hS.first.domain.2.1, fun p => by
      rw [hS.first.domain.2.2 p, key]; ring⟩
  have hne : ∀ {w w' : Finset (Fin m)} {C : Fin m × ZMod 4 → ℤ},
      IsSmallDomain hN.dart P w w' C → C ≠ 0 := fun hC e => by
    have := hC.index_eq
    rw [e, index, DartMap.indexSum] at this
    simp at this
  have h8 : index hN.dart x z (B + A) = 8 := by
    rw [add_comm, index, indexSum_add hN.dart hS.first.domain hS.second.domain]
    have := hS.first.index_eq
    have := hS.second.index_eq
    simp only [index] at *
    omega
  obtain ⟨a, b⟩ := isSmallDomain_of_add hN hx hgen hz hB hA hS.second.nonneg hS.first.nonneg
    (hne hS.second) (hne hS.first) h8
  refine ⟨y', ⟨hgen, a, b, (add_comm B A).trans hS.add_eq⟩, fun e => hne hS.first (funext fun d =>
    hN.admissible A ⟨hS.first.domain.1, hS.first.domain.2.1, fun p => ?_⟩ hS.first.nonneg d)⟩
  have h₁ := hS.first.domain.2.2 p
  have h₂ := hS.second.domain.2.2 p
  rw [← e] at h₂
  have h₃ := hfree p
  simp only [notMem_empty, if_false, sub_zero]
  rw [h₁]
  rw [h₁] at h₂
  by_cases q₁ : p ∈ x <;> by_cases q₂ : p ∈ y <;> by_cases q₃ : p ∈ z <;>
    simp [q₁, q₂, q₃] at h₂ h₃ ⊢

/-- A split of the code with the numbering turned by a quarter, read in the code. -/
theorem IsSplit.of_rotate
    (hS : IsSplit (isNiceClosedCode_rotate hN).dart (P.map turnCorner.symm.toEmbedding) z x
      (D ∘ turnCorner) y B A) :
    IsSplit hN.dart P x z D y (A ∘ turnCorner.symm) (B ∘ turnCorner.symm) := by
  have back : ∀ {a b : Finset (Fin m)} {C : Fin m × ZMod 4 → ℤ},
      IsSmallDomain (isNiceClosedCode_rotate hN).dart (P.map turnCorner.symm.toEmbedding) a b C →
        IsSmallDomain hN.dart P b a (C ∘ turnCorner.symm) := by
    intro a b C hC
    have e : (C ∘ turnCorner.symm) ∘ turnCorner = C :=
      funext fun d => congrArg C (turnCorner.symm_apply_apply d)
    refine ⟨⟨(isTransport_turn.face C).1 hC.domain.1,
      fun d hd => hC.domain.2.1 _ (mem_map.2 ⟨d, hd, rfl⟩), fun p => ?_⟩, fun d => hC.nonneg _, ?_⟩
    · have e₁ := alternation_turn (C ∘ turnCorner.symm) p
      rw [e] at e₁
      have e₂ := hC.domain.2.2 p
      simp only [alternation] at e₁ ⊢
      omega
    · rw [← isTransport_turn.index_eq hN.dart (isNiceClosedCode_rotate hN).dart, e, index_comm]
      exact hC.index_eq
  exact ⟨isGenerator_swapCirc.1 hS.generator, back hS.second, back hS.first, funext fun d =>
    (add_comm _ _).trans ((congrFun hS.add_eq _).trans (congrArg D (turnCorner.apply_symm_apply d)))⟩

open scoped Classical in
/-- The splits of every domain between two generators. -/
noncomputable def splits (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4))
    (x z : Finset (Fin m)) :
    Finset (Finset (Fin m) × (Fin m × ZMod 4 → ℤ) × (Fin m × ZMod 4 → ℤ)) :=
  (univ ×ˢ Icc 0 1 ×ˢ Icc 0 1).filter fun t =>
    IsSplit hc P x z (t.2.1 + t.2.2) t.1 t.2.1 t.2.2

open scoped Classical in
include hN in
/-- Membership of a split. -/
theorem mem_splits (hx : IsGenerator circ x) (hz : IsGenerator circ z)
    {t : Finset (Fin m) × (Fin m × ZMod 4 → ℤ) × (Fin m × ZMod 4 → ℤ)} :
    t ∈ splits hN.dart P x z ↔ IsSplit hN.dart P x z (t.2.1 + t.2.2) t.1 t.2.1 t.2.2 := by
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
  simp only [mem_product, mem_univ, true_and, mem_Icc]
  exact ⟨⟨h.first.nonneg, h.first.le_one hN hx h.generator⟩,
    ⟨h.second.nonneg, h.second.le_one hN h.generator hz⟩⟩

include hN in
/-- **The splits of each domain are evenly many.** -/
theorem even_card_fibre (hx : IsGenerator circ x) (hz : IsGenerator circ z)
    (D : Fin m × ZMod 4 → ℤ) :
    Even ((splits hN.dart P x z).filter fun t => t.2.1 + t.2.2 = D).card := by
  classical
  set F := (splits hN.dart P x z).filter fun t => t.2.1 + t.2.2 = D
  have hF : ∀ t, t ∈ F ↔ IsSplit hN.dart P x z D t.1 t.2.1 t.2.2 := fun t => by
    simp only [F, mem_filter, mem_splits hN hx hz]
    exact ⟨fun ⟨a, b⟩ => b ▸ a, fun a => ⟨by rwa [a.add_eq], a.add_eq⟩⟩
  rcases F.eq_empty_or_nonempty with hF0 | ⟨⟨y₀, A₀, B₀⟩, h₀⟩
  · simp [hF0]
  have hS := (hF _).1 h₀
  by_cases hR : ∃ h, IsReflex hN.dart D h
  · obtain ⟨h, hR⟩ := hR
    obtain ⟨y₁, A₁, B₁, h₁, hne, hall⟩ := hR.exists_pair hN hx hz hS
    have : F = {(y₀, A₀, B₀), (y₁, A₁, B₁)} := by
      ext ⟨w, C, E⟩
      simp only [hF, mem_insert, mem_singleton, Prod.ext_iff]
      refine ⟨fun h' => hall w C E h', ?_⟩
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      exacts [hS, h₁]
    rw [this, card_pair (fun e => hne (congrArg (fun t => t.2.1) e).symm)]
    exact even_two
  by_cases hQ : ∃ q, IsCoreflex hN.dart D q
  · obtain ⟨q, hq⟩ := hQ
    have hN' := isNiceClosedCode_rotate hN
    obtain ⟨y₁, B₁, A₁, h₁, hne, hall⟩ := (hq.rotate hN).exists_pair hN' (isGenerator_swapCirc.2 hz)
      (isGenerator_swapCirc.2 hx) (hS.rotate hN)
    have hT := h₁.of_rotate hN
    have inj : ∀ {f f' : Fin m × ZMod 4 → ℤ}, f ∘ turnCorner = f' → f = f' ∘ turnCorner.symm :=
      fun {f f'} e => e ▸ funext fun d => (congrArg f (turnCorner.apply_symm_apply d)).symm
    have hne' : (y₀, A₀, B₀) ≠ (y₁, A₁ ∘ turnCorner.symm, B₁ ∘ turnCorner.symm) := fun e => hne (by
      simp only [Prod.ext_iff] at e
      rw [e.2.2]
      exact funext fun d => (congrArg B₁ (turnCorner.symm_apply_apply d)).symm)
    have : F = {(y₀, A₀, B₀), (y₁, A₁ ∘ turnCorner.symm, B₁ ∘ turnCorner.symm)} := by
      ext ⟨w, C, E⟩
      simp only [hF, mem_insert, mem_singleton, Prod.ext_iff]
      constructor
      · intro h'
        rcases hall _ _ _ (h'.rotate hN) with ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨a, turnCorner.surjective.injective_comp_right c,
            turnCorner.surjective.injective_comp_right b⟩
        · exact Or.inr ⟨a, inj c, inj b⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        exacts [hS, hT]
    rw [this, card_pair hne']
    exact even_two
  -- no reflex end: the parts in the other order
  have hsw : ∀ t ∈ F, ∃ y', IsSplit hN.dart P x z D y' t.2.2 t.2.1 ∧ t.2.1 ≠ t.2.2 := fun t ht => by
    refine exists_swap hN hx hz ((hF t).1 ht) fun p hp => ?_
    by_contra hno
    obtain ⟨h, w | w⟩ :=
      ((hF t).1 ht).exists_reflex hN hx hz hp (fun e => hno (Or.inl e)) fun e => hno (Or.inr e)
    exacts [hR ⟨h, w⟩, hQ ⟨h, w⟩]
  rw [← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum]
  refine sum_involution (fun t ht => ((hsw t ht).choose, t.2.2, t.2.1))
    (fun t _ => by decide) (fun t ht _ e => (hsw t ht).choose_spec.2 (congrArg (·.2.1) e).symm)
    (fun t ht => (hF _).2 (hsw t ht).choose_spec.1) fun t ht => ?_
  refine Prod.ext ?_ rfl
  exact eq_of_isDomain (hsw _ ((hF _).2 (hsw t ht).choose_spec.1)).choose_spec.1.first.domain
    ((hF t).1 ht).first.domain

open scoped Classical in
include hN in
/-- The count of the splits is a product of counts of polygons, summed. -/
theorem sum_polygonCount_mul (hx : IsGenerator circ x) (hz : IsGenerator circ z) :
    (∑ y : {y : Finset (Fin m) // IsGenerator circ y},
      polygonCount edge P x y.1 * polygonCount edge P y.1 z) = (splits hN.dart P x z).card := by
  rw [card_eq_sum_card_fiberwise (s := splits hN.dart P x z) (f := Prod.fst)
    (t := univ.filter (IsGenerator circ)) fun t ht =>
      mem_filter.2 ⟨mem_univ _, ((mem_splits hN hx hz).1 ht).generator⟩,
    Finset.sum_subtype (p := IsGenerator circ) (univ.filter (IsGenerator circ)) (fun y => by simp)]
  refine sum_congr rfl fun y _ => ?_
  rw [polygonCount_eq_ncard hN.dart hN.nice hN.admissible hx y.2 hN.jump,
    polygonCount_eq_ncard hN.dart hN.nice hN.admissible y.2 hz hN.jump, ← Set.ncard_prod,
    ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun q _ => (y.1, q.1, q.2)) ?_ ?_ ?_
  · rintro ⟨C, E⟩ ⟨⟨hC, hC0, hC4⟩, hE, hE0, hE4⟩
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨(mem_splits hN hx hz).2 ⟨y.2, ⟨hC, hC0, hC4⟩, ⟨hE, hE0, hE4⟩, rfl⟩, trivial⟩
  · intro a b _ _ e
    simpa [Prod.ext_iff] using e
  · rintro ⟨w, C, E⟩ ht
    simp only [coe_filter, Set.mem_ofPred_eq] at ht
    obtain ⟨ht, rfl⟩ := ht
    have h := (mem_splits hN hx hz).1 ht
    exact ⟨(C, E), ⟨⟨h.first.domain, h.first.nonneg, h.first.index_eq⟩,
      h.second.domain, h.second.nonneg, h.second.index_eq⟩, rfl⟩

include hN in
/-- **The counts of broken polygons are even.** -/
theorem even_sum_polygonCount (hx : IsGenerator circ x) (hz : IsGenerator circ z) :
    Even (∑ y : {y : Finset (Fin m) // IsGenerator circ y},
      polygonCount edge P x y.1 * polygonCount edge P y.1 z) := by
  classical
  rw [sum_polygonCount_mul hN hx hz, card_eq_sum_card_image (fun t => t.2.1 + t.2.2)]
  exact Finset.even_sum _ fun D _ => even_card_fibre hN hx hz D

end FloerTheory.BorderedUniqueness.CodeSquare
