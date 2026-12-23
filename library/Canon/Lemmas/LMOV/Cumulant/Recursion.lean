/-
The recursion of joint cumulants and its consequences.
-/
import Canon.Lemmas.LMOV.Cumulant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The recursion of joint cumulants

The moments of a set are the sums, over the possible blocks of one of its elements, of the
cumulant of the block times the moment of the rest, and this determines the cumulants.  So
cumulants are linear in each element, and two elements merged into one give the cumulant with both
plus the products of the cumulants with one each.

## Main results

* `LMOV.Cumulant.sum_cumulant_mul`: the recursion at an element.
* `LMOV.Cumulant.eq_of_convolution_eq`: uniqueness.
* `LMOV.Cumulant.cumulant_insert_linear`: linearity in one element.
* `LMOV.Cumulant.cumulant_merge`: merged elements.
* `LMOV.Cumulant.cumulant_skein_mixed`: the skein relation of cumulants at two elements.
* `LMOV.Cumulant.cumulant_insert_of_mul`: an element that splits off.
-/

namespace LMOV.Cumulant

open Finset

variable {ι K : Type*} [DecidableEq ι] [CommRing K]

/-- Cumulants only see the moments of the nonempty subsets. -/
theorem cumulant_congr {V V' : Finset ι → K} {S : Finset ι}
    (h : ∀ B ⊆ S, B.Nonempty → V B = V' B) : cumulant V S = cumulant V' S :=
  sum_congr rfl fun P _ => congrArg _ (prod_congr rfl fun B hB =>
    h B (P.le hB) (P.nonempty_of_mem_parts hB))

/-- Cumulants commute with homomorphisms of rings. -/
theorem map_cumulant {L : Type*} [CommRing L] (φ : K →+* L) (V : Finset ι → K) (S : Finset ι) :
    φ (cumulant V S) = cumulant (fun B => φ (V B)) S := by
  simp [cumulant, map_sum, map_mul, map_prod, map_pow, map_natCast]

/-- A multiplicative factor of the moments passes through cumulants. -/
theorem cumulant_prod_mul (g : ι → K) (V : Finset ι → K) (S : Finset ι) :
    cumulant (fun B => (∏ x ∈ B, g x) * V B) S = (∏ x ∈ S, g x) * cumulant V S := by
  rw [cumulant, cumulant, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have h : ∏ B ∈ P.parts, ∏ x ∈ B, g x = ∏ x ∈ S, g x := by
    exact (prod_biUnion P.disjoint).symm.trans (by rw [P.biUnion_parts])
  rw [prod_mul_distrib, h]
  ring

/-- The partitions of a set and one more block. -/
private theorem sum_partition_extend {W : Finset (Finset ι) → K} {S : Finset ι} {a : ι}
    (ha : a ∉ S) :
    ∑ T ∈ S.powerset.erase S, ∑ P : Finpartition (insert a T), W (insert (S \ T) P.parts) =
      ∑ Q : Finpartition (insert a S), ∑ _C ∈ Q.parts.filter (fun C => a ∉ C), W Q.parts := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij
    (fun x hx => ⟨x.2.extend (show S \ x.1 ≠ ⊥ by
      intro e
      rw [bot_eq_empty, sdiff_eq_empty_iff_subset] at e
      obtain ⟨hne, hT⟩ := mem_erase.1 (mem_sigma.1 hx).1
      exact hne (subset_antisymm (mem_powerset.1 hT) e)) (by
      rw [disjoint_left]
      intro y hy hy'
      rcases mem_insert.1 hy with rfl | hy
      · exact ha (mem_sdiff.1 hy').1
      · exact (mem_sdiff.1 hy').2 hy) (show insert a x.1 ⊔ S \ x.1 = insert a S by
      rw [sup_eq_union, insert_union, union_sdiff_of_subset
        (mem_powerset.1 (mem_erase.1 (mem_sigma.1 hx).1).2)]), S \ x.1⟩)
    (fun x hx => ?_) (fun x hx y hy h => ?_) (fun y hy => ?_) (fun _ _ => rfl)
  · simp only [mem_sigma, mem_univ, true_and, Finpartition.extend_parts, mem_filter, mem_insert,
      true_or]
    exact fun h => ha (mem_sdiff.1 h).1
  · obtain ⟨T, P⟩ := x
    obtain ⟨T', P'⟩ := y
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h₁, h₂⟩ := h
    have hT : T ⊆ S := mem_powerset.1 (mem_erase.1 (mem_sigma.1 hx).1).2
    have hT' : T' ⊆ S := mem_powerset.1 (mem_erase.1 (mem_sigma.1 hy).1).2
    obtain rfl : T = T' := by
      rw [← Finset.sdiff_sdiff_eq_self hT, h₂, Finset.sdiff_sdiff_eq_self hT']
    have e := congrArg Finpartition.parts h₁
    rw [Finpartition.extend_parts, Finpartition.extend_parts] at e
    have hne : S \ T ∉ P.parts ∧ S \ T ∉ P'.parts := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨z, hz⟩ := P.nonempty_of_mem_parts h
        rcases mem_insert.1 (P.le h hz) with rfl | hz'
        · exact ha (mem_sdiff.1 hz).1
        · exact (mem_sdiff.1 hz).2 hz'
      · obtain ⟨z, hz⟩ := P'.nonempty_of_mem_parts h
        rcases mem_insert.1 (P'.le h hz) with rfl | hz'
        · exact ha (mem_sdiff.1 hz).1
        · exact (mem_sdiff.1 hz).2 hz'
    obtain rfl : P = P' := Finpartition.ext (by
      rw [← erase_insert hne.1, ← erase_insert hne.2, e])
    rfl
  · obtain ⟨Q, C⟩ := y
    simp only [mem_sigma, mem_univ, true_and, mem_filter] at hy
    obtain ⟨hC, haC⟩ := hy
    have hCS : C ⊆ S := fun z hz => (mem_insert.1 (Q.le hC hz)).resolve_left
      fun e => haC (e ▸ hz)
    have hsup : (Q.parts.erase C).sup id = insert a (S \ C) := by
      ext z
      simp only [mem_sup, mem_erase, id, mem_insert, mem_sdiff]
      constructor
      · rintro ⟨D, ⟨hD, hDQ⟩, hz⟩
        rcases mem_insert.1 (Q.le hDQ hz) with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr ⟨hz', fun h => hD (Q.eq_of_mem_parts hDQ hC hz h)⟩
      · intro h
        have hz : z ∈ insert a S := mem_insert.2 (h.imp_right And.left)
        obtain ⟨D, hD, hzD⟩ := Q.exists_mem hz
        refine ⟨D, ⟨fun e => ?_, hD⟩, hzD⟩
        rcases h with rfl | h
        · exact haC (e ▸ hzD)
        · exact h.2 (e ▸ hzD)
    let P : Finpartition (insert a (S \ C)) :=
      { parts := Q.parts.erase C
        supIndep := Q.supIndep.subset (erase_subset _ _)
        sup_parts := hsup
        bot_notMem := fun h => Q.bot_notMem (mem_of_mem_erase h) }
    refine ⟨⟨S \ C, P⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_univ, and_true, mem_erase, mem_powerset, sdiff_subset]
      intro e
      obtain ⟨z, hz⟩ := Q.nonempty_of_mem_parts hC
      exact (mem_sdiff.1 (e.symm ▸ hCS hz : z ∈ S \ C)).2 hz
    · simp only [Sigma.mk.injEq, heq_eq_eq, Finset.sdiff_sdiff_eq_self hCS, and_true]
      refine Finpartition.ext ?_
      rw [Finpartition.extend_parts]
      exact insert_erase hC

/-- The moments are recovered from the cumulants, summing over the block of one element. -/
theorem sum_cumulant_mul {V : Finset ι → K} (hV : V ∅ = 1) {S : Finset ι} {a : ι} (ha : a ∉ S) :
    ∑ T ∈ S.powerset, cumulant V (insert a T) * V (S \ T) = V (insert a S) := by
  classical
  let w : ℕ → K := fun b => (-1) ^ (b - 1) * ((b - 1).factorial : K)
  let W : Finset (Finset ι) → K := fun Q => w (Q.card - 1) * ∏ B ∈ Q, V B
  have h1 : ∀ T ∈ S.powerset.erase S, cumulant V (insert a T) * V (S \ T) =
      ∑ P : Finpartition (insert a T), W (insert (S \ T) P.parts) := fun T hT => by
    rw [cumulant, sum_mul]
    refine sum_congr rfl fun P _ => ?_
    have hne : S \ T ∉ P.parts := fun h => by
      obtain ⟨z, hz⟩ := P.nonempty_of_mem_parts h
      rcases mem_insert.1 (P.le h hz) with rfl | hz'
      · exact ha (mem_sdiff.1 hz).1
      · exact (mem_sdiff.1 hz).2 hz'
    simp only [W, card_insert_of_notMem hne, add_tsub_cancel_right, prod_insert hne, w]
    ring
  rw [← add_sum_erase _ _ (mem_powerset.2 subset_rfl), sdiff_self, bot_eq_empty, hV, mul_one,
    sum_congr rfl h1, sum_partition_extend ha, cumulant, ← sum_add_distrib]
  let top : Finpartition (insert a S) := Finpartition.indiscrete (insert_nonempty a S).ne_empty
  rw [sum_eq_single top]
  · have hp : top.parts = {insert a S} := rfl
    rw [hp, card_singleton, filter_singleton, if_neg (not_not.2 (mem_insert_self a S))]
    simp
  · intro Q _ hQ
    obtain ⟨B, hB, haB⟩ := Q.exists_mem (mem_insert_self a S)
    have hf : Q.parts.filter (fun C => a ∉ C) = Q.parts.erase B := by
      ext C
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hC, haC⟩ => ⟨fun e => haC (e ▸ haB), hC⟩, fun ⟨hne, hC⟩ =>
        ⟨hC, fun haC => hne (Q.eq_of_mem_parts hC hB haC haB)⟩⟩
    have hcard : 2 ≤ Q.parts.card := by
      by_contra h
      obtain ⟨C, hC⟩ := card_eq_one.1 (show Q.parts.card = 1 by
        have := card_pos.2 ⟨B, hB⟩
        omega)
      have h1 : Q.parts = {B} := by
        rw [hC, mem_singleton] at hB
        rw [hC, hB]
      refine hQ (Finpartition.ext ?_)
      have := Q.sup_parts
      rw [h1, sup_singleton, id] at this
      rw [h1, this]
      rfl
    rw [hf, sum_const, card_erase_of_mem hB, nsmul_eq_mul]
    obtain ⟨b, hb⟩ : ∃ b, Q.parts.card = b + 2 := ⟨_, (Nat.sub_add_cancel hcard).symm⟩
    simp only [W, w, hb, show b + 2 - 1 = b + 1 by omega, add_tsub_cancel_right,
      Nat.factorial_succ, pow_succ, Nat.cast_mul]
    ring
  · simp

/-- The cumulant of one element is its moment. -/
theorem cumulant_singleton {V : Finset ι → K} (hV : V ∅ = 1) (a : ι) :
    cumulant V {a} = V {a} := by
  simpa [hV] using sum_cumulant_mul hV (notMem_empty a)

/-- The convolution with the moments determines its first factor. -/
theorem eq_of_convolution_eq {M X Y : Finset ι → K} (hM : M ∅ = 1) {S : Finset ι}
    (h : ∀ U ⊆ S, ∑ T ∈ U.powerset, X T * M (U \ T) = ∑ T ∈ U.powerset, Y T * M (U \ T)) :
    X S = Y S := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    have hS := h S subset_rfl
    rw [← add_sum_erase _ _ (mem_powerset.2 (subset_refl S)),
      ← add_sum_erase _ _ (mem_powerset.2 (subset_refl S)), sdiff_self, bot_eq_empty, hM, mul_one,
      mul_one] at hS
    rw [sum_congr rfl fun T hT => congrArg (· * M (S \ T)) (ih T
      (ssubset_of_subset_of_ne (mem_powerset.1 (mem_erase.1 hT).2) (mem_erase.1 hT).1)
      fun U hU => h U (hU.trans (mem_powerset.1 (mem_erase.1 hT).2)))] at hS
    exact add_right_cancel hS

/-- Values that satisfy the recursion at an element are the cumulants. -/
theorem eq_cumulant {V X : Finset ι → K} (hV : V ∅ = 1) {S : Finset ι} {a : ι} (ha : a ∉ S)
    (h : ∀ U ⊆ S, ∑ T ∈ U.powerset, X T * V (U \ T) = V (insert a U)) :
    X S = cumulant V (insert a S) :=
  eq_of_convolution_eq (Y := fun T => cumulant V (insert a T)) hV fun U hU =>
    (h U hU).trans (sum_cumulant_mul hV fun h => ha (hU h)).symm

/-- The cumulants of a set through an injection. -/
theorem cumulant_finsetMap {ι' : Type*} [DecidableEq ι'] (e : ι' ↪ ι) {V : Finset ι → K}
    (hV : V ∅ = 1) {S : Finset ι'} (hS : S.Nonempty) :
    cumulant V (S.map e) = cumulant (fun B => V (B.map e)) S := by
  obtain ⟨a, haS⟩ := hS
  rw [← insert_erase haS]
  have ha : a ∉ S.erase a := notMem_erase a S
  refine eq_cumulant (X := fun T => cumulant V ((insert a T).map e)) (by simpa) ha fun U hU => ?_
  have haU : e a ∉ U.map e := by
    rw [mem_map']
    exact fun h => ha (hU h)
  rw [map_insert, ← sum_cumulant_mul hV haU]
  refine sum_bij (fun T _ => T.map e) (fun T hT => mem_powerset.2 (map_subset_map.2
    (mem_powerset.1 hT))) (fun T _ T' _ h => map_injective e h) (fun T' hT' => ?_) fun T _ => ?_
  · obtain ⟨T, hT, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hT')
    exact ⟨T, mem_powerset.2 hT, rfl⟩
  · rw [map_insert, Finset.map_sdiff]

/-- Cumulants are linear in each element. -/
theorem cumulant_insert_linear {V V₁ V₂ : Finset ι → K} (hV : V ∅ = 1) {S : Finset ι} {a : ι}
    (ha : a ∉ S) (c₁ c₂ : K)
    (h₁ : ∀ T ⊆ S, V₁ T = V T) (h₂ : ∀ T ⊆ S, V₂ T = V T)
    (h : ∀ T ⊆ S, V (insert a T) = c₁ * V₁ (insert a T) + c₂ * V₂ (insert a T)) :
    cumulant V (insert a S) =
      c₁ * cumulant V₁ (insert a S) + c₂ * cumulant V₂ (insert a S) := by
  refine (eq_cumulant (X := fun T => c₁ * cumulant V₁ (insert a T) +
    c₂ * cumulant V₂ (insert a T)) hV ha fun U hU => ?_).symm
  have haU : a ∉ U := fun h => ha (hU h)
  rw [h U hU, ← sum_cumulant_mul ((h₁ ∅ (empty_subset S)).trans hV) haU,
    ← sum_cumulant_mul ((h₂ ∅ (empty_subset S)).trans hV) haU, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [h₁ _ (sdiff_subset.trans hU), h₂ _ (sdiff_subset.trans hU)]
  ring

/-- An element whose moments are multiples of the others splits off. -/
theorem cumulant_insert_of_mul {V : Finset ι → K} (hV : V ∅ = 1) {S : Finset ι} {a : ι}
    (ha : a ∉ S) (c : K) (h : ∀ T ⊆ S, V (insert a T) = c * V T) :
    cumulant V (insert a S) = if S = ∅ then c else 0 := by
  refine (eq_cumulant (X := fun T => if T = ∅ then c else 0) hV ha fun U hU => ?_).symm
  rw [sum_eq_single (∅ : Finset ι) (fun T _ hT => by rw [if_neg hT, zero_mul])
    (fun hU' => absurd (empty_mem_powerset U) hU'), if_pos rfl, sdiff_empty, h U hU]

/-- Two successive choices of a subset in either order. -/
private theorem sum_powerset_powerset (U : Finset ι) (F : Finset ι → Finset ι → Finset ι → K) :
    ∑ T ∈ U.powerset, ∑ W ∈ T.powerset, F W (T \ W) (U \ T) =
      ∑ W ∈ U.powerset, ∑ Y ∈ (U \ W).powerset, F W Y ((U \ W) \ Y) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun y _ => ⟨y.1 ∪ y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma, mem_powerset] at hx ⊢
    exact ⟨hx.2.trans hx.1, sdiff_subset_sdiff hx.1 subset_rfl⟩
  · intro y hy
    simp only [mem_sigma, mem_powerset] at hy ⊢
    exact ⟨union_subset hy.1 (hy.2.trans sdiff_subset), subset_union_left⟩
  · intro x hx
    simp only [mem_sigma, mem_powerset] at hx
    simp [union_sdiff_of_subset hx.2]
  · intro y hy
    simp only [mem_sigma, mem_powerset] at hy
    simp [union_sdiff_cancel_left (disjoint_of_subset_right hy.2 disjoint_sdiff)]
  · intro x hx
    simp only [mem_sigma, mem_powerset] at hx
    congr 1
    rw [sdiff_sdiff_left, sup_eq_union, union_sdiff_of_subset hx.2]

/-- **Two elements merged into one** give the cumulant with both and the products of the
cumulants with one each. -/
theorem cumulant_merge {V V' : Finset ι → K} (hV : V ∅ = 1) {S : Finset ι} {a b c : ι}
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hab : a ≠ b) (h₁ : ∀ T ⊆ S, V' T = V T)
    (h : ∀ T ⊆ S, V' (insert c T) = V (insert a (insert b T))) :
    cumulant V' (insert c S) = cumulant V (insert a (insert b S)) +
      ∑ U ∈ S.powerset, cumulant V (insert a U) * cumulant V (insert b (S \ U)) := by
  refine (eq_cumulant (X := fun T => cumulant V (insert a (insert b T)) +
    ∑ U ∈ T.powerset, cumulant V (insert a U) * cumulant V (insert b (T \ U)))
    ((h₁ ∅ (empty_subset S)).trans hV) hc fun U hU => ?_).symm
  have haU : a ∉ U := fun h => ha (hU h)
  have hbU : b ∉ U := fun h => hb (hU h)
  rw [h U hU, ← sum_cumulant_mul hV (show a ∉ insert b U by simp [hab, haU]),
    sum_powerset_insert hbU]
  simp only [add_mul, sum_add_distrib, sum_mul]
  rw [add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_powerset_powerset U fun W Y Z =>
      cumulant V (insert a W) * cumulant V (insert b Y) * V' Z]
    refine sum_congr rfl fun W hW => ?_
    rw [insert_sdiff_of_notMem _ (fun h => hbU (mem_powerset.1 hW h)),
      ← sum_cumulant_mul hV (fun h => hbU (mem_sdiff.1 h).1), mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    rw [h₁ _ ((sdiff_subset.trans sdiff_subset).trans hU), mul_assoc]
  · refine sum_congr rfl fun W _ => ?_
    rw [insert_sdiff_insert, sdiff_insert, erase_eq_of_notMem fun h => hbU (mem_sdiff.1 h).1,
      h₁ _ (sdiff_subset.trans hU)]

/-- **A crossing of two elements.** If two moments differ only on the sets with `a` and `b`, by `z`
times those of a third with `a` and `b` merged into `c`, their cumulants differ by `z` times the
merged one. -/
theorem cumulant_skein_mixed {VP VM V₀ : Finset ι → K} (hV : VM ∅ = 1) (z : K) {S : Finset ι}
    {a b c : ι} (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hab : a ≠ b)
    (hS : ∀ T ⊆ S, VP T = VM T) (haS : ∀ T ⊆ S, VP (insert a T) = VM (insert a T))
    (hbS : ∀ T ⊆ S, VP (insert b T) = VM (insert b T)) (h₀ : ∀ T ⊆ S, V₀ T = VM T)
    (h : ∀ T ⊆ S, VP (insert a (insert b T)) - VM (insert a (insert b T)) =
      z * V₀ (insert c T)) :
    cumulant VP (insert a (insert b S)) - cumulant VM (insert a (insert b S)) =
      z * cumulant V₀ (insert c S) := by
  let W : (Finset ι → K) → Finset ι → K := fun V T =>
    if c ∈ T then V (insert a (insert b (T.erase c))) else V T
  have h' : ∀ V, ∀ T ⊆ S, W V T = V T := fun V T hT => if_neg fun h => hc (hT h)
  have h'' : ∀ V, ∀ T ⊆ S, W V (insert c T) = V (insert a (insert b T)) := fun V T hT => by
    simp only [W, mem_insert_self, if_true, erase_insert fun h => hc (hT h)]
  have hVP : VP ∅ = 1 := (hS ∅ (empty_subset S)).trans hV
  have eP := cumulant_merge hVP ha hb hc hab (h' VP) (h'' VP)
  have eM := cumulant_merge hV ha hb hc hab (h' VM) (h'' VM)
  have hl := cumulant_insert_linear (V := W VP) (V₁ := W VM) (V₂ := V₀)
    ((h' VP ∅ (empty_subset S)).trans hVP) hc 1 z
    (fun T hT => ((h' VM T hT).trans (hS T hT).symm).trans (h' VP T hT).symm)
    (fun T hT => ((h₀ T hT).trans (hS T hT).symm).trans (h' VP T hT).symm)
    fun T hT => by
      rw [h'' VP T hT, h'' VM T hT, one_mul, ← h T hT, add_sub_cancel]
  have hsum : ∑ U ∈ S.powerset, cumulant VP (insert a U) * cumulant VP (insert b (S \ U)) =
      ∑ U ∈ S.powerset, cumulant VM (insert a U) * cumulant VM (insert b (S \ U)) := by
    have key : ∀ x, x ∉ S → (∀ T ⊆ S, VP (insert x T) = VM (insert x T)) → ∀ U ⊆ S,
        cumulant VP (insert x U) = cumulant VM (insert x U) := fun x hx hxS U hU =>
      cumulant_congr fun B hB _ => by
        by_cases hxB : x ∈ B
        · rw [← insert_erase hxB]
          exact hxS _ fun y hy => hU ((mem_insert.1 (hB (mem_of_mem_erase hy))).resolve_left
            (ne_of_mem_erase hy))
        · exact hS _ fun y hy => hU ((mem_insert.1 (hB hy)).resolve_left fun e => hxB (e ▸ hy))
    exact sum_congr rfl fun U hU => by
      rw [key a ha haS U (mem_powerset.1 hU), key b hb hbS (S \ U) sdiff_subset]
  rw [one_mul] at hl
  rw [hsum] at eP
  rw [sub_eq_iff_eq_add]
  calc _ = cumulant (W VP) (insert c S) -
        ∑ U ∈ S.powerset, cumulant VM (insert a U) * cumulant VM (insert b (S \ U)) :=
      eq_sub_of_add_eq eP.symm
    _ = _ := by rw [hl, eM]; ring

end LMOV.Cumulant
