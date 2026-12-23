/-
The expansion of the subdiagram map by the pairing, and its inverse.
-/
import Canon.GaussDiagram.Formula.Pairing
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The subdiagram map is invertible

A subdiagram of a subdiagram is a subdiagram, so the sum of all subdiagrams, each weighted by
`(-1)` to the number of the removed arrows, inverts the map `I`.  Expanded in the diagrams, `I(D)`
has the pairings `⟨A, D⟩` as its coefficients.

## Main results

* `BasedGaussDiagram.subdiagramMap_single_eq_sum_pairing`: `I(D) = ∑ A, ⟨A, D⟩ A`.
* `BasedGaussDiagram.subdiagramMap_signedSum`, `BasedGaussDiagram.signedSum_subdiagramMap`: the
  signed sum of the subdiagrams is inverse to `I` on both sides.
* `BasedGaussDiagram.subdiagramMap_bijective`.
-/

open Finset

namespace BasedGaussDiagram

/-- The pairing with one diagram is its coefficient in the sum of the subdiagrams. -/
theorem pairing_single_eq_coeff (A D : BasedGaussDiagram) :
    pairing (Finsupp.single A 1) D = subdiagramMap (Finsupp.single D 1) A := by
  rw [pairing, Finsupp.sum_single_index (by simp), one_mul]

/-- The expansion `I(D) = ∑ A, ⟨A, D⟩ A`, a sum over the finitely many diagrams in `I(D)`. -/
theorem subdiagramMap_single_eq_sum_pairing (D : BasedGaussDiagram) :
    subdiagramMap (Finsupp.single D 1) = ∑ A ∈ (subdiagramMap (Finsupp.single D 1)).support,
      Finsupp.single A (pairing (Finsupp.single A 1) D) := by
  simp only [pairing_single_eq_coeff]
  exact (Finsupp.sum_single _).symm

/-- The head of the arrow at a point is a head. -/
theorem isHead_headOf_eq_true (D : BasedGaussDiagram) (i : Fin (2 * D.arrows)) :
    D.isHead (D.headOf i) = true := by
  unfold headOf
  cases h : D.isHead i <;> simp [h, D.isHead_partner]

/-- A diagram placed in `D` by an increasing map is determined by the range of that map. -/
theorem eq_of_strictMono_of_range_eq {D E E' : BasedGaussDiagram}
    {ι : Fin (2 * E.arrows) → Fin (2 * D.arrows)} {ι' : Fin (2 * E'.arrows) → Fin (2 * D.arrows)}
    (hι : StrictMono ι) (hι' : StrictMono ι') (hr : Set.range ι = Set.range ι')
    (h : ∀ j, ι (E.partner j) = D.partner (ι j) ∧ E.isHead j = D.isHead (ι j) ∧
      E.sign j = D.sign (ι j))
    (h' : ∀ j, ι' (E'.partner j) = D.partner (ι' j) ∧ E'.isHead j = D.isHead (ι' j) ∧
      E'.sign j = D.sign (ι' j)) : E = E' := by
  have hc : 2 * E.arrows = 2 * E'.arrows := by
    have hcard := congrArg Nat.card (congrArg Set.Elem hr)
    rwa [Nat.card_range_of_injective hι.injective, Nat.card_range_of_injective hι'.injective,
      Nat.card_fin, Nat.card_fin] at hcard
  obtain ⟨n, p, b, s, _, _, _⟩ := E
  obtain ⟨n', p', b', s', _, _, _⟩ := E'
  dsimp only at hc ι ι'
  obtain rfl : n = n' := by omega
  obtain rfl : ι = ι' := (hι.range_inj hι').1 hr
  simp only [mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun j => hι.injective ((h j).1.trans (h' j).1.symm),
    funext fun j => (h j).2.1.trans (h' j).2.1.symm,
    funext fun j => (h j).2.2.trans (h' j).2.2.symm⟩

/-- The place in `D` of a point of the subdiagram `D.restrict S`. -/
noncomputable def restrictPlace (D : BasedGaussDiagram) (S : Finset (Fin (2 * D.arrows)))
    (j : Fin (2 * (D.restrict S).arrows)) : Fin (2 * D.arrows) :=
  ((D.ends S).orderIsoOfFin (D.card_ends S) j : Fin (2 * D.arrows))

/-- The places of a subdiagram increase. -/
theorem strictMono_restrictPlace (D : BasedGaussDiagram) (S : Finset (Fin (2 * D.arrows))) :
    StrictMono (D.restrictPlace S) :=
  fun _ _ h => ((D.ends S).orderIsoOfFin (D.card_ends S)).strictMono h

/-- The places of a subdiagram are the ends of its arrows. -/
theorem exists_restrictPlace_eq (D : BasedGaussDiagram) (S : Finset (Fin (2 * D.arrows)))
    (i : Fin (2 * D.arrows)) : (∃ j, D.restrictPlace S j = i) ↔ D.headOf i ∈ S := by
  refine ⟨fun ⟨j, hj⟩ => hj ▸ D.mem_ends.1 ((D.ends S).orderIsoOfFin (D.card_ends S) j).2,
    fun h => ⟨((D.ends S).orderIsoOfFin (D.card_ends S)).symm ⟨i, D.mem_ends.2 h⟩, ?_⟩⟩
  exact congrArg Subtype.val (((D.ends S).orderIsoOfFin (D.card_ends S)).apply_symm_apply _)

/-- The places respect the pairs, heads and signs. -/
theorem restrictPlace_spec (D : BasedGaussDiagram) (S : Finset (Fin (2 * D.arrows)))
    (j : Fin (2 * (D.restrict S).arrows)) :
    D.restrictPlace S ((D.restrict S).partner j) = D.partner (D.restrictPlace S j) ∧
      (D.restrict S).isHead j = D.isHead (D.restrictPlace S j) ∧
      (D.restrict S).sign j = D.sign (D.restrictPlace S j) :=
  ⟨congrArg Subtype.val (((D.ends S).orderIsoOfFin (D.card_ends S)).apply_symm_apply _), rfl, rfl⟩

/-- The places respect the heads of the arrows. -/
theorem restrictPlace_headOf (D : BasedGaussDiagram) (S : Finset (Fin (2 * D.arrows)))
    (j : Fin (2 * (D.restrict S).arrows)) :
    D.restrictPlace S ((D.restrict S).headOf j) = D.headOf (D.restrictPlace S j) := by
  unfold headOf
  rw [(D.restrictPlace_spec S j).2.1]
  split_ifs
  · rfl
  · exact (D.restrictPlace_spec S j).1

/-- A subdiagram of a subdiagram is the subdiagram of the places of the kept arrows. -/
theorem restrict_restrict (D : BasedGaussDiagram) (S : Finset (Fin (2 * D.arrows)))
    (T : Finset (Fin (2 * (D.restrict S).arrows))) :
    (D.restrict S).restrict T = D.restrict (T.image (D.restrictPlace S)) := by
  refine eq_of_strictMono_of_range_eq
    (ι := D.restrictPlace S ∘ (D.restrict S).restrictPlace T)
    ((D.strictMono_restrictPlace S).comp ((D.restrict S).strictMono_restrictPlace T))
    (D.strictMono_restrictPlace (T.image (D.restrictPlace S))) ?_ (fun j => ?_)
    (D.restrictPlace_spec _)
  · ext i
    simp only [Set.mem_range, Function.comp_apply]
    rw [exists_restrictPlace_eq, Finset.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, ((D.restrict S).exists_restrictPlace_eq T _).1 ⟨j, rfl⟩, D.restrictPlace_headOf S _⟩
    · rintro ⟨k, hk, hki⟩
      have hS : D.headOf i ∈ S := by
        have h := (D.exists_restrictPlace_eq S (D.headOf i)).1 ⟨k, hki⟩
        rwa [headOf, if_pos (D.isHead_headOf_eq_true i)] at h
      obtain ⟨l, rfl⟩ := (D.exists_restrictPlace_eq S i).2 hS
      rw [← D.restrictPlace_headOf S l] at hki
      obtain rfl := (D.strictMono_restrictPlace S).injective hki
      obtain ⟨j, hj⟩ := ((D.restrict S).exists_restrictPlace_eq T l).2 hk
      exact ⟨j, congrArg _ hj⟩
  · obtain ⟨h1, h2, h3⟩ := (D.restrict S).restrictPlace_spec T j
    obtain ⟨g1, g2, g3⟩ := D.restrictPlace_spec S ((D.restrict S).restrictPlace T j)
    exact ⟨(congrArg _ h1).trans g1, h2.trans g2, h3.trans g3⟩

/-- The places of the heads of a subdiagram are the kept heads. -/
theorem image_heads_restrict (D : BasedGaussDiagram) {S : Finset (Fin (2 * D.arrows))}
    (hS : S ⊆ D.heads) : (D.restrict S).heads.image (D.restrictPlace S) = S := by
  ext i
  simp only [mem_image, heads, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have h := (D.exists_restrictPlace_eq S _).1 ⟨j, rfl⟩
    rwa [headOf, if_pos ((D.restrictPlace_spec S j).2.1.symm.trans hj)] at h
  · intro hi
    have hb : D.isHead i = true := (mem_filter.1 (hS hi)).2
    obtain ⟨j, rfl⟩ := (D.exists_restrictPlace_eq S i).2 (by rwa [headOf, if_pos hb])
    exact ⟨j, (D.restrictPlace_spec S j).2.1.trans hb, rfl⟩

/-- The sum over the subdiagrams of a subdiagram is the sum over the smaller sets of arrows. -/
theorem sum_restrict_restrict {M : Type*} [AddCommMonoid M] (f : BasedGaussDiagram → M)
    (D : BasedGaussDiagram) {S : Finset (Fin (2 * D.arrows))} (hS : S ⊆ D.heads) :
    ∑ T ∈ (D.restrict S).heads.powerset, f ((D.restrict S).restrict T) =
      ∑ T ∈ S.powerset, f (D.restrict T) := by
  have hp : S.powerset = (D.restrict S).heads.powerset.image (image (D.restrictPlace S)) := by
    rw [← powerset_image, D.image_heads_restrict hS]
  rw [hp, sum_image fun T _ T' _ h =>
    image_injective (D.strictMono_restrictPlace S).injective h]
  exact sum_congr rfl fun T _ => congrArg f (D.restrict_restrict S T)

/-- Keeping all the arrows gives the diagram back. -/
theorem restrict_heads (D : BasedGaussDiagram) : D.restrict D.heads = D := by
  refine eq_of_strictMono_of_range_eq (ι' := id) (D.strictMono_restrictPlace D.heads) strictMono_id
    ?_ (D.restrictPlace_spec _) fun j => ⟨rfl, rfl, rfl⟩
  rw [Set.range_id, Set.eq_univ_iff_forall]
  exact fun i => (D.exists_restrictPlace_eq _ i).2
    (mem_filter.2 ⟨mem_univ _, D.isHead_headOf_eq_true i⟩)

/-- The sum of the subdiagrams of `D`, each with the sign `(-1)` to the number of removed
arrows: the value at `D` of the inverse of the subdiagram map. -/
noncomputable def signedSum : ZGD →ₗ[ℤ] ZGD :=
  Finsupp.linearCombination ℤ fun D : BasedGaussDiagram =>
    ∑ S ∈ D.heads.powerset, (-1 : ℤ) ^ (D.heads \ S).card • Finsupp.single (D.restrict S) 1

/-- The image of one diagram under the signed sum. -/
theorem signedSum_single (D : BasedGaussDiagram) :
    signedSum (Finsupp.single D 1) =
      ∑ S ∈ D.heads.powerset, (-1 : ℤ) ^ (D.heads \ S).card • Finsupp.single (D.restrict S) 1 := by
  rw [signedSum, Finsupp.linearCombination_single, one_smul]

/-- The image of one diagram under the subdiagram map. -/
theorem subdiagramMap_single_eq_sum (D : BasedGaussDiagram) :
    subdiagramMap (Finsupp.single D 1) =
      ∑ S ∈ D.heads.powerset, Finsupp.single (D.restrict S) 1 := by
  rw [subdiagramMap, Finsupp.linearCombination_single, one_smul]

/-- Over the sets between `T` and `H` the signs by the missing elements add up to `0`, unless
`T` is `H`. -/
theorem sum_neg_one_pow_card_sdiff {α : Type*} [DecidableEq α] {T H : Finset α} (hT : T ⊆ H) :
    ∑ S ∈ H.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (H \ S).card = if T = H then 1 else 0 := by
  have h : T = H ↔ H \ T = ∅ := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun e => e.ge, fun e => subset_antisymm hT e⟩
  rw [if_congr h rfl rfl, ← sum_powerset_neg_one_pow_card]
  refine sum_bij' (fun S _ => H \ S) (fun U _ => H \ U) (fun S hS => ?_) (fun U hU => ?_)
    (fun S hS => Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hS).1))
    (fun U hU => Finset.sdiff_sdiff_eq_self ((mem_powerset.1 hU).trans sdiff_subset)) fun S hS => rfl
  · exact mem_powerset.2 (sdiff_subset_sdiff subset_rfl (mem_filter.1 hS).2)
  · refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset, fun x hx => mem_sdiff.2 ⟨hT hx, fun hxU => ?_⟩⟩
    exact (mem_sdiff.1 (mem_powerset.1 hU hxU)).2 hx

/-- Over the sets between `T` and a larger set `H` the signs by the added elements add up to
`0`. -/
theorem sum_neg_one_pow_card_sdiff_left {α : Type*} [DecidableEq α] {T H : Finset α} (hT : T ⊆ H)
    (hne : T ≠ H) : ∑ S ∈ H.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (S \ T).card = 0 := by
  rw [← sum_powerset_neg_one_pow_card_of_nonempty (x := H \ T)
    (sdiff_nonempty.2 fun h => hne (subset_antisymm hT h))]
  refine sum_bij' (fun S _ => S \ T) (fun U _ => T ∪ U) (fun S hS => ?_) (fun U hU => ?_)
    (fun S hS => union_sdiff_of_subset (mem_filter.1 hS).2)
    (fun U hU => union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.1 hU)))
    fun S hS => rfl
  · exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hS).1) subset_rfl)
  · exact mem_filter.2 ⟨mem_powerset.2 (union_subset hT ((mem_powerset.1 hU).trans sdiff_subset)),
      subset_union_left⟩

/-- The signed sum undoes the subdiagram map on the left of one diagram. -/
theorem subdiagramMap_signedSum_single (D : BasedGaussDiagram) :
    subdiagramMap (signedSum (Finsupp.single D 1)) = Finsupp.single D 1 := by
  rw [signedSum_single, map_sum, sum_congr rfl fun S hS => show
    subdiagramMap ((-1 : ℤ) ^ (D.heads \ S).card • Finsupp.single (D.restrict S) 1) =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (D.heads \ S).card • Finsupp.single (D.restrict T) (1 : ℤ) by
    rw [map_smul, subdiagramMap_single_eq_sum,
      sum_restrict_restrict (fun E => Finsupp.single E (1 : ℤ)) D (mem_powerset.1 hS), smul_sum]]
  rw [sum_comm' (t' := D.heads.powerset) (s' := fun T => D.heads.powerset.filter (T ⊆ ·))]
  · rw [sum_eq_single_of_mem D.heads (mem_powerset.2 subset_rfl)]
    · rw [← sum_smul, sum_neg_one_pow_card_sdiff subset_rfl, if_pos rfl, one_smul, restrict_heads]
    · intro T hT hne
      rw [← sum_smul, sum_neg_one_pow_card_sdiff (mem_powerset.1 hT), if_neg hne, zero_smul]
  · intro S T
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => h.1⟩

/-- The subdiagram map undoes the signed sum on the left of one diagram. -/
theorem signedSum_subdiagramMap_single (D : BasedGaussDiagram) :
    signedSum (subdiagramMap (Finsupp.single D 1)) = Finsupp.single D 1 := by
  classical
  rw [subdiagramMap_single_eq_sum, map_sum, sum_congr rfl fun S hS => show
    signedSum (Finsupp.single (D.restrict S) 1) =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S \ T).card • Finsupp.single (D.restrict T) (1 : ℤ) by
    have hcard : ∀ U ∈ (D.restrict S).heads.powerset, ((D.restrict S).heads \ U).card =
        S.card - ((D.restrict S).restrict U).arrows := fun U hU => by
      rw [card_sdiff_of_subset (mem_powerset.1 hU)]
      congr 1
      · exact (card_image_of_injective _ (D.strictMono_restrictPlace S).injective).symm.trans
          (congrArg card (D.image_heads_restrict (mem_powerset.1 hS)))
      · show _ = (U.filter _).card
        rw [filter_true_of_mem fun i hi => (mem_filter.1 (mem_powerset.1 hU hi)).2]
    rw [signedSum_single, sum_congr rfl fun U hU => by rw [hcard U hU],
      sum_restrict_restrict (fun E => (-1 : ℤ) ^ (S.card - E.arrows) • Finsupp.single E (1 : ℤ)) D
        (mem_powerset.1 hS)]
    refine sum_congr rfl fun T hT => ?_
    have hTh := (mem_powerset.1 hT).trans (mem_powerset.1 hS)
    rw [card_sdiff_of_subset (mem_powerset.1 hT)]
    show (-1 : ℤ) ^ (S.card - (T.filter _).card) • _ = _
    rw [filter_true_of_mem fun i hi => (mem_filter.1 (hTh hi)).2]]
  rw [sum_comm' (t' := D.heads.powerset) (s' := fun T => D.heads.powerset.filter (T ⊆ ·))]
  · rw [sum_eq_single_of_mem D.heads (mem_powerset.2 subset_rfl)]
    · have h : D.heads.powerset.filter (D.heads ⊆ ·) = {D.heads} := by
        ext x
        simp only [mem_filter, mem_powerset, mem_singleton]
        exact ⟨fun h => subset_antisymm h.1 h.2, fun h => h ▸ ⟨subset_rfl, subset_rfl⟩⟩
      rw [h, sum_singleton, Finset.sdiff_self, card_empty, pow_zero, one_smul, restrict_heads]
    · intro T hT hne
      rw [← sum_smul, sum_neg_one_pow_card_sdiff_left (mem_powerset.1 hT) hne, zero_smul]
  · intro S T
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => h.1⟩

/-- The signed sum is a right inverse of the subdiagram map. -/
theorem subdiagramMap_signedSum : subdiagramMap ∘ₗ signedSum = LinearMap.id := by
  refine Finsupp.lhom_ext fun D c => ?_
  rw [← mul_one c, ← smul_eq_mul c, ← Finsupp.smul_single, map_smul, map_smul,
    LinearMap.comp_apply, LinearMap.id_apply, subdiagramMap_signedSum_single]

/-- The signed sum is a left inverse of the subdiagram map. -/
theorem signedSum_subdiagramMap : signedSum ∘ₗ subdiagramMap = LinearMap.id := by
  refine Finsupp.lhom_ext fun D c => ?_
  rw [← mul_one c, ← smul_eq_mul c, ← Finsupp.smul_single, map_smul, map_smul,
    LinearMap.comp_apply, LinearMap.id_apply, signedSum_subdiagramMap_single]

/-- The subdiagram map is bijective. -/
theorem subdiagramMap_bijective : Function.Bijective subdiagramMap :=
  Function.bijective_iff_has_inverse.2
    ⟨signedSum, LinearMap.congr_fun signedSum_subdiagramMap,
      LinearMap.congr_fun subdiagramMap_signedSum⟩

end BasedGaussDiagram
