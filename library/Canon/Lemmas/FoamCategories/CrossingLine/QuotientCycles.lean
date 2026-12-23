/-
Cycles of a Koszul factorization of zero over a quotient by exact rows.
-/
import Canon.Lemmas.FoamCategories.CrossingLine.Purity
import Mathlib.Data.Finset.Max

/-!
# Cycles over a quotient by exact rows

Let the ring be a quotient by exact rows and take there a factorization of zero.  Its rows and
those of the quotient make one factorization of zero over the ring, to which the cycles lift:
what is left over at the sets without rows of the quotient is removed by exactness, one number of
these rows after the other.  So the concentration over the ring gives that over the quotient.

## Main results

* `FoamCat.Koszul.exists_cycle_lift`: **cycles lift**.
* `FoamCat.Koszul.exists_univ_sub_differential`: **the concentration over the quotient**.
-/

noncomputable section

namespace FoamCat.Koszul

variable {R : Type*} [CommRing R] {m q : ℕ}

/-- Erasing an index does not change its sign. -/
theorem placeSign_erase (S : Finset (Fin m)) (r : Fin m) :
    placeSign (R := R) (S.erase r) r = placeSign S r := by
  simp [placeSign, Finset.filter_erase]

/-- Inserting an index does not change its sign. -/
theorem placeSign_insert (S : Finset (Fin m)) (r : Fin m) :
    placeSign (R := R) (insert r S) r = placeSign S r := by
  simp [placeSign, Finset.filter_insert]

/-- The coefficients of the differential. -/
theorem differential_apply_eq (a b : Fin m → R) (x : Finset (Fin m) →₀ R) (S : Finset (Fin m)) :
    differential a b x S = ∑ r, placeSign S r *
      if r ∈ S then a r * x (S.erase r) else b r * x (insert r S) := by
  simp only [differential_eq, raising, lowering, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, wedge_apply, contract_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : r ∈ S <;> simp [h, placeSign_erase, placeSign_insert] <;> ring

/-- Exactness on a set in which every value is regular modulo the earlier ones. -/
theorem isExactOn_of_regular (V : Fin m → R) (T₀ : Finset (Fin m)) (ord : Fin m → ℕ)
    (hord : Function.Injective ord)
    (h : ∀ r ∈ T₀, ∀ p, V r * p ∈ Ideal.span (V '' {s | s ∈ T₀ ∧ ord s < ord r}) →
      p ∈ Ideal.span (V '' {s | s ∈ T₀ ∧ ord s < ord r})) :
    IsExactOn V T₀ := by
  classical
  induction T₀ using Finset.induction_on_max_value ord with
  | empty =>
    intro x hx hx0 _
    refine ⟨0, fun _ _ => rfl, ?_⟩
    ext S
    by_cases hS : S = ∅
    · simp [hS, hx0]
    · rw [hx S (by simpa [Finset.subset_empty] using hS)]
      simp
  | insert r s hr hle ih =>
    have hlt : ∀ u ∈ s, ord u < ord r := fun u hu =>
      lt_of_le_of_ne (hle u hu) fun e => hr (hord e ▸ hu)
    refine (ih fun u hu p hp => ?_).insert hr fun p hp => ?_
    · have e : {v | v ∈ insert r s ∧ ord v < ord u} = {v | v ∈ s ∧ ord v < ord u} := by
        ext v
        simp only [Set.mem_ofPred_eq, Finset.mem_insert]
        refine ⟨?_, fun h => ⟨Or.inr h.1, h.2⟩⟩
        rintro ⟨rfl | hv, h'⟩
        · exact absurd h' (hlt u hu).asymm
        · exact ⟨hv, h'⟩
      have h' := h u (Finset.mem_insert_of_mem hu) p
      rw [e] at h'
      exact h' hp
    · have e : {v | v ∈ insert r s ∧ ord v < ord r} = (s : Set (Fin m)) := by
        ext v
        simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_coe]
        refine ⟨?_, fun hv => ⟨Or.inr hv, hlt v hv⟩⟩
        rintro ⟨rfl | hv, h'⟩
        · exact absurd h' (lt_irrefl _)
        · exact hv
      have h' := h r (Finset.mem_insert_self r s) p
      rw [e] at h'
      exact h' hp

/-- A set of indices of the first and one of the second family as a set of the joint indices. -/
def joinSets (T : Finset (Fin m)) (U : Finset (Fin q)) : Finset (Fin (m + q)) :=
  T.map (Fin.castAddEmb q) ∪ U.map (Fin.natAddEmb m)

/-- The first indices in a joint set. -/
def firstPart (S : Finset (Fin (m + q))) : Finset (Fin m) :=
  Finset.univ.filter fun r => Fin.castAdd q r ∈ S

/-- The second indices in a joint set. -/
def secondPart (S : Finset (Fin (m + q))) : Finset (Fin q) :=
  Finset.univ.filter fun j => Fin.natAdd m j ∈ S

variable {T : Finset (Fin m)} {U : Finset (Fin q)}

/-- A first index lies in a joint set exactly when it lies in the first set. -/
theorem castAdd_mem_joinSets {r : Fin m} : Fin.castAdd q r ∈ joinSets T U ↔ r ∈ T := by
  simp only [joinSets, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  exact ⟨fun h => h.elim (fun ⟨s, hs, e⟩ => Fin.castAdd_injective m q e ▸ hs)
    (fun ⟨s, _, e⟩ => absurd (congrArg Fin.val e) (by simp; omega)), fun h => Or.inl ⟨r, h, rfl⟩⟩

/-- A second index lies in a joint set exactly when it lies in the second set. -/
theorem natAdd_mem_joinSets {j : Fin q} : Fin.natAdd m j ∈ joinSets T U ↔ j ∈ U := by
  simp only [joinSets, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  exact ⟨fun h => h.elim (fun ⟨s, _, e⟩ => absurd (congrArg Fin.val e) (by simp; omega))
    (fun ⟨s, hs, e⟩ => Fin.natAdd_injective q m e ▸ hs), fun h => Or.inr ⟨j, h, rfl⟩⟩

/-- The first indices of a joint set. -/
theorem firstPart_joinSets : firstPart (joinSets T U) = T := by
  ext r
  simp [firstPart, castAdd_mem_joinSets]

/-- The second indices of a joint set. -/
theorem secondPart_joinSets : secondPart (joinSets T U) = U := by
  ext j
  simp [secondPart, natAdd_mem_joinSets]

/-- Every joint set is made of its two parts. -/
theorem joinSets_parts (S : Finset (Fin (m + q))) :
    joinSets (firstPart S) (secondPart S) = S := by
  ext i
  refine Fin.addCases (fun r => ?_) (fun j => ?_) i
  · simp [castAdd_mem_joinSets, firstPart]
  · simp [natAdd_mem_joinSets, secondPart]

/-- The sign of a first index in a joint set. -/
theorem placeSign_joinSets_castAdd (r : Fin m) :
    placeSign (R := R) (joinSets T U) (Fin.castAdd q r) = placeSign T r := by
  have e : (joinSets T U).filter (· < Fin.castAdd q r) =
      (T.filter (· < r)).map (Fin.castAddEmb q) := by
    ext i
    refine Fin.addCases (fun s => ?_) (fun j => ?_) i
    · simp [castAdd_mem_joinSets, -Fin.val_fin_lt, Fin.lt_def]
    · simp [-Fin.val_fin_lt, Fin.lt_def, Fin.ext_iff]
      omega
  rw [placeSign, placeSign, e, Finset.card_map]

/-- The sign of a second index in a joint set. -/
theorem placeSign_joinSets_natAdd (j : Fin q) :
    placeSign (R := R) (joinSets T U) (Fin.natAdd m j) = (-1) ^ T.card * placeSign U j := by
  have e : (joinSets T U).filter (· < Fin.natAdd m j) = joinSets T (U.filter (· < j)) := by
    ext i
    refine Fin.addCases (fun s => ?_) (fun l => ?_) i
    · simp [castAdd_mem_joinSets, -Fin.val_fin_lt, Fin.lt_def]
      omega
    · simp [natAdd_mem_joinSets, -Fin.val_fin_lt, Fin.lt_def]
  have hd : Disjoint (T.map (Fin.castAddEmb q)) ((U.filter (· < j)).map (Fin.natAddEmb m)) := by
    simp only [Finset.disjoint_left, Finset.mem_map]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
    have := congrArg Fin.val e
    simp at this
    omega
  rw [placeSign, placeSign, e, joinSets, Finset.card_union_of_disjoint hd, Finset.card_map,
    Finset.card_map, pow_add]

/-- A first index is inserted in the first set. -/
theorem insert_castAdd_joinSets (r : Fin m) :
    insert (Fin.castAdd q r) (joinSets T U) = joinSets (insert r T) U := by
  simp [joinSets, Finset.map_insert, Finset.insert_union]

/-- A second index is inserted in the second set. -/
theorem insert_natAdd_joinSets (j : Fin q) :
    insert (Fin.natAdd m j) (joinSets T U) = joinSets T (insert j U) := by
  simp [joinSets, Finset.map_insert, Finset.union_insert]

/-- A first index is erased from the first set. -/
theorem erase_castAdd_joinSets (r : Fin m) :
    (joinSets T U).erase (Fin.castAdd q r) = joinSets (T.erase r) U := by
  ext i
  refine Fin.addCases (fun s => ?_) (fun l => ?_) i
  · simp [castAdd_mem_joinSets]
  · simp [natAdd_mem_joinSets, Fin.ext_iff]
    omega

/-- A second index is erased from the second set. -/
theorem erase_natAdd_joinSets (j : Fin q) :
    (joinSets T U).erase (Fin.natAdd m j) = joinSets T (U.erase j) := by
  ext i
  refine Fin.addCases (fun s => ?_) (fun l => ?_) i
  · simp [castAdd_mem_joinSets, Fin.ext_iff]
    omega
  · simp [natAdd_mem_joinSets]

variable (a₁ b₁ : Fin m → R) (a₂ b₂ : Fin q → R)

/-- The differential of the joint family at a joint set. -/
theorem differential_append_apply (X : Finset (Fin (m + q)) →₀ R) (T : Finset (Fin m))
    (U : Finset (Fin q)) :
    differential (Fin.append a₁ a₂) (Fin.append b₁ b₂) X (joinSets T U) =
      (∑ r, placeSign T r * if r ∈ T then a₁ r * X (joinSets (T.erase r) U)
        else b₁ r * X (joinSets (insert r T) U)) +
      (-1) ^ T.card * ∑ j, placeSign U j * if j ∈ U then a₂ j * X (joinSets T (U.erase j))
        else b₂ j * X (joinSets T (insert j U)) := by
  rw [differential_apply_eq, Fin.sum_univ_add, Finset.mul_sum]
  simp only [castAdd_mem_joinSets, natAdd_mem_joinSets, Fin.append_left, Fin.append_right,
    placeSign_joinSets_castAdd, placeSign_joinSets_natAdd, insert_castAdd_joinSets,
    insert_natAdd_joinSets, erase_castAdd_joinSets, erase_natAdd_joinSets, mul_assoc]

variable {a₁ b₁ a₂ b₂}

/-- The lowering part of the second family is exact on every slice. -/
theorem exists_lowering_slice (hb₂ : IsExact b₂) {i : ℕ} {w : Finset (Fin q) →₀ R}
    (hw : InCard i w) (hlw : lowering b₂ w = 0)
    (h0 : w ∅ ∈ Ideal.span (Set.range b₂)) :
    ∃ y, InCard (i + 1) y ∧ lowering b₂ y = w := by
  obtain ⟨z, -, hz⟩ := exists_lowering_eq_single (T := Finset.univ) b₂ (p := w ∅)
    (by rwa [Finset.coe_univ, Set.image_univ])
  obtain ⟨y, hy⟩ := hb₂ (w - Finsupp.single ∅ (w ∅)) (by simp)
    (by rw [map_sub, hlw, ← hz, lowering_lowering, sub_zero])
  refine ⟨cardPart (i + 1) (z + y), inCard_cardPart _ _, ?_⟩
  rw [← cardPart_lowering, map_add, hz, hy, add_sub_cancel, hw.cardPart_eq]

/-- A cycle of the joint family with values in the ideal of exact rows at the sets without these
rows is a boundary of an element that is zero at them. -/
theorem exists_differential_eq (hb₂ : IsExact b₂)
    (hab : ∑ r, Fin.append a₁ a₂ r * Fin.append b₁ b₂ r = 0)
    {E : Finset (Fin (m + q)) →₀ R}
    (hE : differential (Fin.append a₁ a₂) (Fin.append b₁ b₂) E = 0)
    (hE0 : ∀ T, E (joinSets T ∅) ∈ Ideal.span (Set.range b₂)) :
    ∃ Z, (∀ T, Z (joinSets T ∅) = 0) ∧
      differential (Fin.append a₁ a₂) (Fin.append b₁ b₂) Z = E := by
  classical
  let d := differential (Fin.append a₁ a₂) (Fin.append b₁ b₂)
  suffices key : ∀ i, ∃ Z, (∀ T, Z (joinSets T ∅) = 0) ∧
      ∀ T U, U.card < i → (E - d Z) (joinSets T U) = 0 by
    obtain ⟨Z, hZ, hZE⟩ := key (q + 1)
    refine ⟨Z, hZ, (sub_eq_zero.1 ?_).symm⟩
    ext S
    rw [← joinSets_parts S]
    exact hZE _ _ (Nat.lt_succ_of_le ((secondPart S).card_le_univ.trans (by simp)))
  intro i
  induction i with
  | zero => exact ⟨0, fun _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ i ih =>
    obtain ⟨Z, hZ, hlow⟩ := ih
    set E' := E - d Z with hE'
    have hdE' : d E' = 0 := by
      rw [hE', map_sub, show d E = 0 from hE]
      exact (zero_sub _).trans (neg_eq_zero.2
        ((linearCombination_linearCombination _ _ Z).trans (by rw [hab, zero_smul])))
    let w : Finset (Fin m) → (Finset (Fin q) →₀ R) := fun T =>
      cardPart i (Finsupp.equivFunOnFinite.symm fun U => E' (joinSets T U))
    have hw : ∀ T U, w T U = if U.card = i then E' (joinSets T U) else 0 := fun T U => by
      simp [w, cardPart_apply]
    have hslice : ∀ T, ∃ y, InCard (i + 1) y ∧ lowering b₂ y = (-1 : R) ^ T.card • w T := by
      intro T
      refine exists_lowering_slice hb₂ (fun U hU => ?_) ?_ ?_
      · rw [Finsupp.smul_apply, hw, if_neg hU, smul_zero]
      · rw [map_smul]
        ext U
        rw [Finsupp.smul_apply, Finsupp.zero_apply, lowering_apply]
        by_cases hU : U.card + 1 = i
        swap
        · rw [Finset.sum_eq_zero fun j hj => ?_, smul_zero]
          rw [hw, if_neg, mul_zero, mul_zero]
          rwa [Finset.card_insert_of_notMem (Finset.mem_compl.1 hj)]
        have h := congrArg (fun X => X (joinSets T U)) hdE'
        simp only [d, differential_append_apply, Finsupp.zero_apply] at h
        rw [Finset.sum_eq_zero fun r _ => ?_, zero_add] at h
        · rw [smul_eq_mul]
          refine Eq.trans (congrArg ((-1 : R) ^ T.card * ·) ?_) h
          rw [← Finset.sum_subset (Finset.subset_univ Uᶜ) fun j _ hj => ?_]
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [hw, if_pos (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hj), hU]),
              if_neg (Finset.mem_compl.1 hj), placeSign_insert]
            ring
          · have hj' : j ∈ U := Finset.notMem_compl.1 hj
            rw [if_pos hj', hlow T _ (by rw [Finset.card_erase_of_mem hj']; omega), mul_zero,
              mul_zero]
        · split_ifs <;> rw [hlow _ _ (by omega), mul_zero, mul_zero]
      · rw [Finsupp.smul_apply, hw]
        split_ifs with h
        · refine Submodule.smul_mem _ _ ?_
          obtain rfl : i = 0 := by simpa using h.symm
          rw [hE', Finsupp.sub_apply]
          refine sub_mem (hE0 T) ?_
          simp only [d, differential_append_apply, hZ, mul_zero, ite_self,
            Finset.sum_const_zero, zero_add, Finset.notMem_empty, if_false]
          exact Ideal.mul_mem_left _ _ (sum_mem fun j _ =>
            Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)))
        · simp
    choose y hy hly using hslice
    let Z' : Finset (Fin (m + q)) →₀ R :=
      Finsupp.equivFunOnFinite.symm fun S => y (firstPart S) (secondPart S)
    have hZ' : ∀ T U, Z' (joinSets T U) = y T U := fun T U => by
      simp [Z', firstPart_joinSets, secondPart_joinSets]
    refine ⟨Z + Z', fun T => by rw [Finsupp.add_apply, hZ, hZ', hy T ∅ (by simp), add_zero],
      fun T U hU => ?_⟩
    rw [show E - d (Z + Z') = E' - d Z' by rw [map_add, hE']; abel, Finsupp.sub_apply]
    simp only [d, differential_append_apply, hZ']
    rw [Finset.sum_eq_zero fun r _ => ?_, zero_add]
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hU) with hlt | heq
      · rw [hlow T U hlt, Finset.sum_eq_zero fun j _ => ?_, mul_zero, sub_zero]
        split_ifs with hj
        · rw [hy T _ (by rw [Finset.card_erase_of_mem hj]; omega), mul_zero, mul_zero]
        · rw [hy T _ (by rw [Finset.card_insert_of_notMem hj]; omega), mul_zero, mul_zero]
      · have h := congrArg (fun X => X U) (hly T)
        simp only [lowering_apply, Finsupp.smul_apply, hw, if_pos heq, smul_eq_mul] at h
        rw [sub_eq_zero, ← Finset.sum_subset (Finset.subset_univ Uᶜ) fun j _ hj => ?_]
        · have e : ∀ j ∈ Uᶜ, (placeSign U j * if j ∈ U then a₂ j * y T (U.erase j)
              else b₂ j * y T (insert j U)) =
                b₂ j * (placeSign (insert j U) j * y T (insert j U)) := fun j hj => by
            rw [if_neg (Finset.mem_compl.1 hj), placeSign_insert]
            ring
          rw [Finset.sum_congr rfl e, h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
            one_mul]
        · have hj' : j ∈ U := Finset.notMem_compl.1 hj
          rw [if_pos hj', hy T _ (by rw [Finset.card_erase_of_mem hj']; omega), mul_zero,
            mul_zero]
    · split_ifs <;> rw [hy _ U (by omega), mul_zero, mul_zero]

variable {S : Type*} [CommRing S]

/-- The values of an element of the joint family at the sets without second indices, in the
quotient by the second rows. -/
def quotientPart (ρ : Fin q → S) (X : Finset (Fin (m + q)) →₀ S) :
    Finset (Fin m) →₀ S ⧸ Ideal.span (Set.range ρ) :=
  Finsupp.equivFunOnFinite.symm fun T => Ideal.Quotient.mk _ (X (joinSets T ∅))

/-- Passing to the quotient commutes with the differentials. -/
theorem quotientPart_differential (U V : Fin m → S) (c ρ : Fin q → S)
    (X : Finset (Fin (m + q)) →₀ S) :
    quotientPart ρ (differential (Fin.append U c) (Fin.append V ρ) X) =
      differential (fun r => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (U r))
        (fun r => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (V r)) (quotientPart ρ X) := by
  refine Finsupp.ext fun T => ?_
  have hρ : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (ρ j) = 0 := fun j =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)
  have hq : ∀ A, quotientPart ρ X A = Ideal.Quotient.mk _ (X (joinSets A ∅)) := fun A => rfl
  show Ideal.Quotient.mk _ (differential (Fin.append U c) (Fin.append V ρ) X (joinSets T ∅)) = _
  rw [differential_append_apply, differential_apply_eq, map_add, map_mul, map_sum, map_sum]
  have h0 : ∑ j, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (placeSign (R := S) ∅ j *
      if j ∈ (∅ : Finset (Fin q)) then c j * X (joinSets T ((∅ : Finset (Fin q)).erase j))
        else ρ j * X (joinSets T (insert j ∅))) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hρ j]
  rw [h0, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [hq, placeSign]

/-- **Cycles lift** from the quotient by exact rows. -/
theorem exists_cycle_lift (U V : Fin m → S) (c ρ : Fin q → S)
    (hw : ∑ r, U r * V r + ∑ r, c r * ρ r = 0) (hρ : IsExact ρ)
    (x : Finset (Fin m) →₀ S ⧸ Ideal.span (Set.range ρ))
    (hx : differential (fun r => Ideal.Quotient.mk _ (U r))
      (fun r => Ideal.Quotient.mk _ (V r)) x = 0) :
    ∃ X, differential (Fin.append U c) (Fin.append V ρ) X = 0 ∧ quotientPart ρ X = x := by
  classical
  have hab : ∑ r, Fin.append U c r * Fin.append V ρ r = 0 := by
    simpa [Fin.sum_univ_add] using hw
  let X₀ : Finset (Fin (m + q)) →₀ S := Finsupp.equivFunOnFinite.symm fun A =>
    if secondPart A = ∅ then (x (firstPart A)).out else 0
  have hX₀ : quotientPart ρ X₀ = x := by
    ext T
    simp [quotientPart, X₀, firstPart_joinSets, secondPart_joinSets]
  obtain ⟨Z, hZ, hdZ⟩ := exists_differential_eq hρ hab
    (E := differential (Fin.append U c) (Fin.append V ρ) X₀)
    ((linearCombination_linearCombination _ _ X₀).trans (by rw [hab, zero_smul]))
    fun T => Ideal.Quotient.eq_zero_iff_mem.1 (by
      have h := congrArg (fun y => y T) (quotientPart_differential U V c ρ X₀)
      rw [hX₀, hx] at h
      exact h)
  refine ⟨X₀ - Z, by rw [map_sub, hdZ, sub_self], ?_⟩
  rw [← hX₀]
  ext T
  simp [quotientPart, hZ T]

/-- **The concentration over a quotient by exact rows**: a cycle differs by a boundary from one
that sees only the set of all indices. -/
theorem exists_univ_sub_differential (U V : Fin m → S) (c ρ : Fin q → S)
    (hw : ∑ r, U r * V r + ∑ r, c r * ρ r = 0) (hρ : IsExact ρ) (T₀ : Finset (Fin m))
    (ord : Fin m → ℕ) (hord : Function.Injective ord)
    (hT₀ : ∀ r ∈ T₀, ∀ p, V r * p ∈ Ideal.span (V '' {s | s ∈ T₀ ∧ ord s < ord r}) →
      p ∈ Ideal.span (V '' {s | s ∈ T₀ ∧ ord s < ord r}))
    (hV : ∀ r, V r ∈ Ideal.span (V '' T₀)) (hρ₀ : ∀ r, ρ r ∈ Ideal.span (V '' T₀))
    {d : ℕ} (g : Fin d → S) (hd : m ≤ d)
    (hg : ∀ r, g r ∈ Ideal.span (Set.range U) ⊔ Ideal.span (V '' T₀))
    (hreg : ∀ r p, g r * p ∈ Ideal.span (V '' T₀) ⊔ Ideal.span (g '' {s | s < r}) →
      p ∈ Ideal.span (V '' T₀) ⊔ Ideal.span (g '' {s | s < r}))
    (x : Finset (Fin m) →₀ S ⧸ Ideal.span (Set.range ρ))
    (hx : differential (fun r => Ideal.Quotient.mk _ (U r))
      (fun r => Ideal.Quotient.mk _ (V r)) x = 0) :
    ∃ y, ∀ T ≠ Finset.univ, (x - differential
      (fun r => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (U r))
      (fun r => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (V r)) y :
        Finset (Fin m) →₀ S ⧸ Ideal.span (Set.range ρ)) T = 0 := by
  classical
  obtain ⟨X, hX, rfl⟩ := exists_cycle_lift U V c ρ hw hρ x hx
  let T₁ := T₀.map (Fin.castAddEmb q)
  have himage : Fin.append V ρ '' T₁ = V '' T₀ := by
    rw [show (T₁ : Set (Fin (m + q))) = Fin.castAddEmb q '' T₀ from Finset.coe_map _ _,
      Set.image_image]
    simp
  let o : Fin (m + q) → ℕ :=
    Fin.addCases (motive := fun _ => ℕ) (fun r => 2 * ord r) fun j => 2 * j + 1
  have ho₁ : ∀ r, o (Fin.castAdd q r) = 2 * ord r := fun r => by simp [o]
  have ho₂ : ∀ j, o (Fin.natAdd m j) = 2 * (j : ℕ) + 1 := fun j => by simp [o]
  have ho : Function.Injective o := fun i => by
    refine Fin.addCases (fun r => ?_) (fun j => ?_) i <;>
      refine fun i' => Fin.addCases (fun r' => ?_) (fun j' => ?_) i' <;>
        simp only [ho₁, ho₂] <;> intro h
    · exact congrArg _ (hord (by omega))
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))
  have h₀ : IsExactOn (Fin.append V ρ) T₁ := by
    refine isExactOn_of_regular _ _ o ho fun i hi p hp => ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hi
    have e : Fin.append V ρ '' {s | s ∈ T₁ ∧ o s < o (Fin.castAddEmb q r)} =
        V '' {s | s ∈ T₀ ∧ ord s < ord r} := by
      ext v
      constructor
      · rintro ⟨_, ⟨hs, hlt⟩, rfl⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hs
        exact ⟨u, ⟨hu, by simpa [ho₁] using hlt⟩, by simp⟩
      · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩
        exact ⟨Fin.castAddEmb q u, ⟨Finset.mem_map_of_mem _ hu, by simpa [ho₁] using hlt⟩,
          by simp⟩
    rw [e] at hp ⊢
    exact hT₀ r hr p (by simpa using hp)
  obtain ⟨Y, hY⟩ := exists_atLeast_sub_differential (a := Fin.append U c)
    (by simpa [Fin.sum_univ_add] using hw) h₀ (g := g)
    (Fin.addCases (fun r => by simpa [himage] using hV r) fun j => by simpa [himage] using hρ₀ j)
    (fun r => by
      rw [himage]
      have hle : Ideal.span (Set.range U) ≤ Ideal.span (Set.range (Fin.append U c)) := by
        refine Ideal.span_mono ?_
        rintro _ ⟨u, rfl⟩
        exact ⟨Fin.castAdd q u, Fin.append_left _ _ _⟩
      exact sup_le_sup_right hle _ (hg r))
    (fun r p hp => by
      rw [himage] at hp ⊢
      exact hreg r p hp) hX
  refine ⟨quotientPart ρ Y, fun T hT => ?_⟩
  rw [← quotientPart_differential U V c ρ Y]
  obtain ⟨u, hu⟩ : ∃ u, u ∉ T := by
    by_contra h
    exact hT (Finset.eq_univ_iff_forall.2 fun u => by_contra fun hu => h ⟨u, hu⟩)
  have hc : T.card < d :=
    lt_of_lt_of_le (by simpa using Finset.card_lt_univ_of_notMem hu) hd
  have h := hY (joinSets T ∅) (by simpa [joinSets] using hc)
  simp [quotientPart, ← map_sub, ← Finsupp.sub_apply, h]

end FoamCat.Koszul
