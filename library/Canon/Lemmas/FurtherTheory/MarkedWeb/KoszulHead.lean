import Canon.Lemmas.FoamCategories.ColouredKR.KoszulExact
import Mathlib.Data.Fintype.Powerset

/-!
# Leaving out the first rows of a Koszul factorization

If the second entries of the first rows of a Koszul factorization of zero form a regular sequence,
these rows can be left out once their second entries are set to zero: every cycle that vanishes
then on the sets without such rows is the differential of an element that vanishes there too.

## Main definitions

* `FurtherTheory.Koszul.restrict`: the coefficients at the sets of the remaining rows.

## Main results

* `FurtherTheory.Koszul.restrict_differential`: these coefficients commute with the differentials.
* `FurtherTheory.Koszul.exists_differential_eq`: the exactness of what is left out.
-/

noncomputable section

namespace FurtherTheory.Koszul

open FoamCat.Koszul

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The coefficients of the raising part. -/
theorem raising_apply (a : Fin m → R) (x : Finset (Fin m) →₀ R) (S : Finset (Fin m)) :
    raising a x S = ∑ r, a r * if r ∈ S then placeSign (S.erase r) r * x (S.erase r) else 0 := by
  simp only [raising, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, wedge_apply, smul_eq_mul]

/-- The coefficients of the lowering part. -/
theorem lowering_apply' (b : Fin m → R) (x : Finset (Fin m) →₀ R) (S : Finset (Fin m)) :
    lowering b x S =
      ∑ r, b r * if r ∈ S then 0 else placeSign (insert r S) r * x (insert r S) := by
  simp only [lowering, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, contract_apply, smul_eq_mul]

section Head

variable {T : Finset (Fin m)}

/-- If the second entries of the rows of `T` form a regular sequence in the order of the rows, their
lowering part is exact. -/
theorem isExactOn_of_regular (b : Fin m → R) (T : Finset (Fin m))
    (hreg : ∀ r ∈ T, ∀ p, b r * p ∈ Ideal.span (b '' {s | s ∈ T ∧ s < r}) →
      p ∈ Ideal.span (b '' {s | s ∈ T ∧ s < r})) : IsExactOn b T := by
  induction T using Finset.induction_on_max with
  | empty =>
    refine fun x hx hx0 _ => ⟨0, fun _ _ => rfl, (map_zero _).trans (Finsupp.ext fun S => ?_)⟩
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact hx0.symm
    · exact (hx S fun h => hS.ne_empty (Finset.subset_empty.1 h)).symm
  | insert r T hr ih =>
    have hrT : r ∉ T := fun h => lt_irrefl r (hr r h)
    refine (ih fun t ht => ?_).insert hrT ?_
    · have e : {s | s ∈ insert r T ∧ s < t} = {s | s ∈ T ∧ s < t} := by
        ext s
        simp only [Finset.mem_insert, Set.mem_ofPred_eq, and_congr_left_iff, or_iff_right_iff_imp]
        rintro h rfl
        exact absurd h (hr t ht).not_gt
      exact e ▸ hreg t (Finset.mem_insert_of_mem ht)
    · have e : {s | s ∈ insert r T ∧ s < r} = ↑T := by
        ext s
        simp only [Finset.mem_insert, Set.mem_ofPred_eq, Finset.mem_coe]
        exact ⟨fun h => h.1.resolve_left h.2.ne, fun h => ⟨Or.inr h, hr s h⟩⟩
      exact e ▸ hreg r (Finset.mem_insert_self r T)

/-- The coefficients at the unions of the sets inside `T` with a fixed set. -/
def slice (T U : Finset (Fin m)) (x : Finset (Fin m) →₀ R) : Finset (Fin m) →₀ R :=
  Finsupp.equivFunOnFinite.symm fun S => if S ⊆ T then x (S ∪ U) else 0

/-- Slices of a lowering part by the rows of `T`. -/
theorem lowering_slice (b : Fin m → R) (hfirst : ∀ t ∈ T, ∀ r ∉ T, t < r) {U : Finset (Fin m)}
    (hU : Disjoint U T) (x : Finset (Fin m) →₀ R) :
    lowering b (slice T U x) = slice T U (lowering (fun r => if r ∈ T then b r else 0) x) := by
  ext S
  rw [lowering_apply']
  simp only [slice, Finsupp.equivFunOnFinite_symm_apply_apply]
  split_ifs with hS
  · rw [lowering_apply']
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ T
    · have hrU : r ∉ U := fun h => Finset.disjoint_left.1 hU h hr
      by_cases hrS : r ∈ S
      · rw [if_pos hrS, if_pos (Finset.mem_union_left U hrS), mul_zero, mul_zero]
      · have hins : insert r S ⊆ T := Finset.insert_subset hr hS
        have hsign : placeSign (R := R) (insert r S) r = placeSign (insert r (S ∪ U)) r := by
          unfold placeSign
          congr 2
          ext s
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          refine and_congr_left fun hs => or_congr_right (or_iff_left fun h => ?_).symm
          exact hs.not_gt (hfirst r hr s fun h' => Finset.disjoint_left.1 hU h h')
        rw [if_neg hrS, if_pos hins, if_pos hr,
          if_neg (by simp [hrS, hrU]), hsign, Finset.insert_union]
    · rw [if_neg hr, zero_mul]
      split_ifs with h₁ h₂
      · rw [mul_zero]
      · exact absurd (h₂ (Finset.mem_insert_self r S)) hr
      · rw [mul_zero, mul_zero]
  · refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h₁ h₂
    · rw [mul_zero]
    · exact absurd ((Finset.subset_insert r S).trans h₂) hS
    · rw [mul_zero, mul_zero]

/-- **Exactness of the first rows, the others being coefficients.** -/
theorem exists_lowering_eq_of_head {b : Fin m → R} (hT : IsExactOn b T)
    (hfirst : ∀ t ∈ T, ∀ r ∉ T, t < r) {x : Finset (Fin m) →₀ R}
    (hx : lowering (fun r => if r ∈ T then b r else 0) x = 0)
    (hx0 : ∀ S, Disjoint S T → x S ∈ Ideal.span (b '' T)) :
    ∃ y, lowering (fun r => if r ∈ T then b r else 0) y = x := by
  have key : ∀ U, ∃ y : Finset (Fin m) →₀ R, (∀ S, ¬ S ⊆ T → y S = 0) ∧
      (Disjoint U T → lowering b y = slice T U x) := fun U => by
    by_cases hU : Disjoint U T
    · have hc : lowering b (slice T U x) = 0 := by
        rw [lowering_slice b hfirst hU, hx]
        ext S
        simp [slice]
      have h0 : slice T U x ∅ ∈ Ideal.span (b '' T) := by
        simpa [slice] using hx0 U hU
      obtain ⟨y₀, hy₀, e₀⟩ := exists_lowering_eq_single b h0
      obtain ⟨y₁, hy₁, e₁⟩ := hT (slice T U x - lowering b y₀) (fun S hS => by
          have hne : ∅ ≠ S := fun h => hS (h ▸ Finset.empty_subset T)
          rw [Finsupp.sub_apply, e₀, Finsupp.single_eq_of_ne' hne, sub_zero]
          simp [slice, hS]) (by rw [Finsupp.sub_apply, e₀, Finsupp.single_eq_same, sub_self])
        (by rw [map_sub, hc, lowering_lowering, sub_zero])
      exact ⟨y₀ + y₁, fun S hS => by rw [Finsupp.add_apply, hy₀ S hS, hy₁ S hS, add_zero],
        fun _ => by rw [map_add, e₁, add_sub_cancel]⟩
    · exact ⟨0, fun _ _ => rfl, fun h => absurd h hU⟩
  choose y hy hy' using key
  refine ⟨Finsupp.equivFunOnFinite.symm fun S => y (S \ T) (S ∩ T), Finsupp.ext fun S => ?_⟩
  have hU : Disjoint (S \ T) T := Finset.sdiff_disjoint
  have hslice : ∀ z : Finset (Fin m) →₀ R, slice T (S \ T) z (S ∩ T) = z S := fun z => by
    simp only [slice, Finsupp.equivFunOnFinite_symm_apply_apply, if_pos Finset.inter_subset_right,
      Finset.union_comm (S ∩ T), Finset.sdiff_union_inter]
  rw [← hslice, ← hslice x, ← hy' _ hU, ← lowering_slice b hfirst hU]
  congr 2
  ext A
  simp only [slice, Finsupp.equivFunOnFinite_symm_apply_apply]
  split_ifs with hA
  · have h₁ : (A ∪ S \ T) \ T = S \ T := by
      ext s
      have := @hA s
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have h₂ : (A ∪ S \ T) ∩ T = A := by
      ext s
      have := @hA s
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [h₁, h₂]
  · exact (hy _ A hA).symm

variable {a b : Fin m → R}

/-- The differential keeps the elements whose coefficients at the sets without rows of `T` lie in
the ideal of these rows. -/
theorem differential_mem_span {y : Finset (Fin m) →₀ R}
    (hy : ∀ S, Disjoint S T → y S ∈ Ideal.span (b '' T)) {S : Finset (Fin m)}
    (hS : Disjoint S T) : differential a b y S ∈ Ideal.span (b '' T) := by
  rw [differential_eq, LinearMap.add_apply, Finsupp.add_apply, raising_apply, lowering_apply']
  refine add_mem (sum_mem fun r _ => ?_) (sum_mem fun r _ => ?_)
  · refine Ideal.mul_mem_left _ _ ?_
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hy _ (hS.mono_left (Finset.erase_subset r S)))
    · exact zero_mem _
  · by_cases hr : r ∈ T
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨r, hr, rfl⟩)
    · refine Ideal.mul_mem_left _ _ ?_
      split_ifs
      · exact zero_mem _
      · exact Ideal.mul_mem_left _ _ (hy _ (Finset.disjoint_insert_left.2 ⟨hr, hS⟩))

/-- **The first rows can be left out.**  In a factorization of zero let the second entries of the
rows of `T` be regular.  A cycle whose coefficients at the sets without rows of `T` lie in the ideal
of these entries is the differential of an element of the same kind. -/
theorem exists_differential_eq (hab : ∑ r, a r * b r = 0) (hT : IsExactOn b T)
    (hfirst : ∀ t ∈ T, ∀ r ∉ T, t < r) {x : Finset (Fin m) →₀ R} (hx : differential a b x = 0)
    (hx0 : ∀ S, Disjoint S T → x S ∈ Ideal.span (b '' T)) :
    ∃ y, (∀ S, Disjoint S T → y S ∈ Ideal.span (b '' T)) ∧ differential a b y = x := by
  have hdd : ∀ y, differential a b (differential a b y) = 0 := fun y => by
    have h : differential a b (differential a b y) = (∑ r, a r * b r) • y :=
      linearCombination_linearCombination a b y
    rw [h, hab, zero_smul]
  have hcard : ∀ {S : Finset (Fin m)} {r}, r ∉ S → r ∈ T →
      (insert r S ∩ T).card = (S ∩ T).card + 1 := fun {S r} hrS hr => by
    rw [Finset.insert_inter_of_mem hr, Finset.card_insert_of_notMem fun h =>
      hrS (Finset.mem_inter.1 h).1]
  have hcard' : ∀ {S : Finset (Fin m)} {r}, r ∉ T → insert r S ∩ T = S ∩ T := fun {S r} hr =>
    Finset.insert_inter_of_notMem hr
  have key : ∀ i : ℕ, ∃ y : Finset (Fin m) →₀ R,
      (∀ S, Disjoint S T → y S ∈ Ideal.span (b '' T)) ∧
        ∀ S : Finset (Fin m), (S ∩ T).card < i → (x - differential a b y) S = 0 := by
    intro i
    induction i with
    | zero => exact ⟨0, fun _ _ => zero_mem _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ i ih =>
      obtain ⟨y, hy, hi⟩ := ih
      set z := x - differential a b y with hz
      have hdz : differential a b z = 0 := by rw [hz, map_sub, hx, hdd, sub_zero]
      have hz0 : ∀ S, Disjoint S T → z S ∈ Ideal.span (b '' T) := fun S hS =>
        sub_mem (hx0 S hS) (differential_mem_span hy hS)
      -- the lowest part
      set z' : Finset (Fin m) →₀ R := z.filter fun S => (S ∩ T).card = i with hz'
      have hlow : lowering (fun r => if r ∈ T then b r else 0) z' = 0 := by
        ext S
        rw [lowering_apply', Finsupp.zero_apply]
        by_cases hS : (S ∩ T).card + 1 = i
        · have h := congrArg (fun w => w S) hdz
          simp only [differential_eq, LinearMap.add_apply, Finsupp.add_apply, raising_apply,
            lowering_apply', Finsupp.zero_apply] at h
          rw [Finset.sum_eq_zero fun r _ => ?_, zero_add] at h
          · refine (Finset.sum_congr rfl fun r _ => ?_).trans h
            by_cases hrS : r ∈ S
            · rw [if_pos hrS, if_pos hrS, mul_zero, mul_zero]
            · rw [if_neg hrS, if_neg hrS]
              by_cases hr : r ∈ T
              · rw [if_pos hr, hz', Finsupp.filter_apply_pos _ _ (by rw [hcard hrS hr, hS])]
              · rw [if_neg hr, zero_mul, hi _ (by rw [hcard' hr]; omega), mul_zero, mul_zero]
          · split_ifs with hr
            · rw [hi _ (lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_right
                (Finset.erase_subset r S))) (by omega)), mul_zero, mul_zero]
            · rw [mul_zero]
        · refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hrS : r ∈ S
          · rw [if_pos hrS, mul_zero]
          · by_cases hr : r ∈ T
            · rw [if_neg hrS, hz', Finsupp.filter_apply_neg _ _ (by rw [hcard hrS hr]; omega),
                mul_zero, mul_zero]
            · rw [if_neg hr, zero_mul]
      obtain ⟨w, hw⟩ := exists_lowering_eq_of_head hT hfirst hlow fun S hS => by
        rw [hz', Finsupp.filter_apply]
        split_ifs
        · exact hz0 S hS
        · exact zero_mem _
      set w' : Finset (Fin m) →₀ R := w.filter fun S => (S ∩ T).card = i + 1 with hw'
      refine ⟨y + w', fun S hS => ?_, fun S hS => ?_⟩
      · rw [Finsupp.add_apply, hw', Finsupp.filter_apply_neg, add_zero]
        · exact hy S hS
        · rw [Finset.disjoint_iff_inter_eq_empty.1 hS, Finset.card_empty]
          omega
      · rw [map_add, ← sub_sub, ← hz, Finsupp.sub_apply, differential_eq, LinearMap.add_apply,
          Finsupp.add_apply, raising_apply, Finset.sum_eq_zero fun r _ => ?_, zero_add,
          lowering_apply']
        · by_cases hSi : (S ∩ T).card = i
          · have h := congrArg (fun u => u S) hw
            rw [lowering_apply', hz', Finsupp.filter_apply, if_pos hSi] at h
            rw [← h, sub_eq_zero]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hrS : r ∈ S
            · rw [if_pos hrS, if_pos hrS, mul_zero, mul_zero]
            · rw [if_neg hrS, if_neg hrS]
              by_cases hr : r ∈ T
              · rw [if_pos hr, hw', Finsupp.filter_apply_pos _ _ (by rw [hcard hrS hr, hSi])]
              · rw [if_neg hr, zero_mul, hw', Finsupp.filter_apply_neg _ _ (by
                  rw [hcard' hr]; omega), mul_zero, mul_zero]
          · rw [hi S (by omega), zero_sub, neg_eq_zero]
            refine Finset.sum_eq_zero fun r _ => ?_
            split_ifs with hrS
            · rw [mul_zero]
            · rw [hw', Finsupp.filter_apply_neg, mul_zero, mul_zero]
              by_cases hr : r ∈ T
              · rw [hcard hrS hr]; omega
              · rw [hcard' hr]; omega
        · split_ifs
          · have := Finset.card_le_card (Finset.inter_subset_inter_right (u := T)
              (Finset.erase_subset r S))
            rw [hw', Finsupp.filter_apply_neg _ _ (by omega), mul_zero, mul_zero]
          · rw [mul_zero]
  obtain ⟨y, hy, h⟩ := key (T.card + 1)
  refine ⟨y, hy, (sub_eq_zero.1 (Finsupp.ext fun S => h S ?_)).symm⟩
  exact Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)

end Head

section Restrict

variable {R' : Type*} [CommRing R'] {n : ℕ} (π : R' →+* R) (ι : Fin n ↪o Fin m)

/-- The images under `π` of the coefficients at the sets of the rows `ι`. -/
def restrict : (Finset (Fin m) →₀ R') →+ (Finset (Fin n) →₀ R) where
  toFun x := Finsupp.equivFunOnFinite.symm fun S => π (x (S.map ι.toEmbedding))
  map_zero' := Finsupp.ext fun S => by simp
  map_add' x y := Finsupp.ext fun S => by simp

/-- The coefficients of a restriction. -/
theorem restrict_apply (x : Finset (Fin m) →₀ R') (S : Finset (Fin n)) :
    restrict π ι x S = π (x (S.map ι.toEmbedding)) :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

/-- Restriction is onto if `π` is. -/
theorem restrict_surjective (hπ : Function.Surjective π) : Function.Surjective (restrict π ι) := by
  classical
  intro z
  choose σ hσ using hπ
  refine ⟨Finsupp.equivFunOnFinite.symm fun S' => σ (z (S'.preimage ι ι.injective.injOn)),
    Finsupp.ext fun S => ?_⟩
  rw [restrict_apply, Finsupp.equivFunOnFinite_symm_apply_apply, hσ]
  congr 1
  ext r
  simp

/-- The sign of a place does not depend on the rows that are left out. -/
theorem placeSign_map (S : Finset (Fin n)) (r : Fin n) :
    placeSign (R := R) (S.map ι.toEmbedding) (ι r) = placeSign S r := by
  unfold placeSign
  rw [Finset.filter_map, Finset.card_map]
  congr 3
  ext s
  simp

/-- **Rows with second entries in the kernel can be left out.** -/
theorem restrict_differential {a b : Fin n → R} {a' b' : Fin m → R'}
    (ha : ∀ r, π (a' (ι r)) = a r) (hb : ∀ r, π (b' (ι r)) = b r)
    (h0 : ∀ r, r ∉ Set.range ι → π (b' r) = 0) (x : Finset (Fin m) →₀ R') :
    restrict π ι (differential a' b' x) = differential a b (restrict π ι x) := by
  ext S
  rw [restrict_apply, differential_eq, differential_eq, LinearMap.add_apply, LinearMap.add_apply,
    Finsupp.add_apply, Finsupp.add_apply, map_add, raising_apply, raising_apply, lowering_apply',
    lowering_apply', map_sum, map_sum]
  have hmem : ∀ r, ι r ∈ S.map ι.toEmbedding ↔ r ∈ S := fun r => by simp
  have hsign : ∀ (U : Finset (Fin m)) (r : Fin m), π (placeSign U r) = placeSign U r :=
    fun U r => by simp [placeSign]
  congr 1
  · refine (Fintype.sum_of_injective ι ι.injective _ _ (fun r hr => ?_) fun r => ?_).symm
    · rw [if_neg, mul_zero, map_zero]
      intro h
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 h
      exact hr ⟨s, rfl⟩
    · rw [map_mul, ha]
      congr 1
      by_cases hr : r ∈ S
      · have e : (S.map ι.toEmbedding).erase (ι r) = (S.erase r).map ι.toEmbedding :=
          (Finset.map_erase ι.toEmbedding S r).symm
        rw [if_pos hr, if_pos ((hmem r).2 hr), map_mul, hsign, e, placeSign_map, restrict_apply]
      · rw [if_neg hr, if_neg fun h => hr ((hmem r).1 h), map_zero]
  · refine (Fintype.sum_of_injective ι ι.injective _ _ (fun r hr => ?_) fun r => ?_).symm
    · rw [map_mul, h0 r hr, zero_mul]
    · rw [map_mul, hb]
      congr 1
      by_cases hr : r ∈ S
      · rw [if_pos hr, if_pos ((hmem r).2 hr), map_zero]
      · have e : insert (ι r) (S.map ι.toEmbedding) = (insert r S).map ι.toEmbedding :=
          (Finset.map_insert ι.toEmbedding r S).symm
        rw [if_neg hr, if_neg fun h => hr ((hmem r).1 h), map_mul, hsign, e, placeSign_map,
          restrict_apply]

end Restrict

end FurtherTheory.Koszul

end
