/-
Signs in a family of polynomials that satisfies the relations of Torres up to sign.
-/
import Canon.Lemmas.Lescop.TwistFamily
import Mathlib.Tactic.LinearCombination

/-!
# Signs for the relations of Torres

Sums of exponentials for all parts of a link, which satisfy the relations of Torres up to sign, get
signs with which the relations hold exactly, when one component has linking number one with all
the others: the sums of the parts with this component are compared after all the other variables
are set to zero, and the relations carry the signs to the parts without it.  The signs are unique.

## Main results

* `Lescop.exists_potentialFamily_of_torres`
* `Lescop.PotentialFamily.poly_eq_of_eq_or_eq_neg`
-/

noncomputable section

open AddMonoidAlgebra Finset Function

namespace Lescop

variable {κ : Type*} [DecidableEq κ] {e : Matrix κ κ ℤ} {a : κ}

/-- All the variables but one set to zero, on exponents. -/
def onlyAt (a : κ) : (κ → ℚ) →+ (κ → ℚ) :=
  AddMonoidHom.mk' (fun v => Pi.single a (v a)) fun v w => by rw [Pi.add_apply, Pi.single_add]

theorem onlyAt_apply (a : κ) (v : κ → ℚ) : onlyAt a v = Pi.single a (v a) :=
  rfl

/-- One variable set to zero, on exponents. -/
def zeroAt (i : κ) : (κ → ℚ) →+ (κ → ℚ) :=
  AddMonoidHom.mk' (fun v => update v i 0) fun v w => funext fun j => by
    by_cases h : j = i <;> simp [h]

theorem setZero_eq (i : κ) (p : AddMonoidAlgebra ℤ (κ → ℚ)) :
    setZero i p = mapDomainRingHom ℤ (zeroAt i) p :=
  rfl

/-- The sum of a part that contains `a` after all the other variables are set to zero, for the sum
`w` of the component `a`. -/
def onlyAtSum (a : κ) (w : AddMonoidAlgebra ℤ (κ → ℚ)) (J : Finset κ) :
    AddMonoidAlgebra ℤ (κ → ℚ) :=
  bracket (indicatorVector {a}) ^ (J.card - 2) * w

theorem indicatorVector_singleton_ne_zero (i : κ) : indicatorVector {i} ≠ (0 : κ → ℚ) := fun h => by
  simpa [indicatorVector] using congrFun h i

theorem onlyAt_linkVector {i : κ} {J : Finset κ} (ha : a ∈ J) (h : e i a = 1) :
    onlyAt a (linkVector e i J) = indicatorVector {a} := funext fun j => by
  by_cases hj : j = a
  · subst hj
    simp [onlyAt_apply, linkVector, indicatorVector, ha, h]
  · simp [onlyAt_apply, indicatorVector, hj]

/-- The relation of Torres after all the variables but that of `a` are set to zero. -/
theorem mul_map_onlyAt_insert {i : κ} {J : Finset κ} (ha : a ∈ J) (hi : i ∉ J) (h1 : e i a = 1)
    {p q : AddMonoidAlgebra ℤ (κ → ℚ)}
    (h : setZero i p * denominator J = bracket (linkVector e i J) * q) :
    mapDomainRingHom ℤ (onlyAt a) p * (if J.card = 1 then bracket (indicatorVector {a}) else 1) =
      bracket (indicatorVector {a}) * mapDomainRingHom ℤ (onlyAt a) q := by
  have hia : i ≠ a := fun e' => hi (e' ▸ ha)
  have h2 := congrArg (mapDomainRingHom ℤ (onlyAt a)) h
  rw [map_mul, map_mul] at h2
  have e1 : mapDomainRingHom ℤ (onlyAt a) (setZero i p) = mapDomainRingHom ℤ (onlyAt a) p := by
    rw [mapDomainRingHom_apply, mapDomainRingHom_apply, setZero, mapDomain_mapDomain]
    refine congrArg (fun f => mapDomain f p) (funext fun v => ?_)
    simp only [comp_apply, onlyAt_apply, update_of_ne hia.symm]
  have e2 : mapDomainRingHom ℤ (onlyAt a) (denominator J) =
      if J.card = 1 then bracket (indicatorVector {a}) else 1 := by
    rw [denominator]
    split_ifs with hc
    · obtain ⟨j, rfl⟩ := card_eq_one.1 hc
      obtain rfl := mem_singleton.1 ha
      rw [mapDomainRingHom_apply, mapDomain_bracket]
      refine congrArg bracket (funext fun j => ?_)
      by_cases hj : j = a <;> simp [onlyAt_apply, indicatorVector, hj]
    · exact map_one _
  rw [e1, e2, mapDomainRingHom_apply ℤ (onlyAt a) (bracket _), mapDomain_bracket,
    onlyAt_linkVector ha h1] at h2
  exact h2

theorem onlyAtSum_ne_zero {w : AddMonoidAlgebra ℤ (κ → ℚ)} (hw : w ≠ 0) (J : Finset κ) :
    onlyAtSum a w J ≠ 0 := by
  have : IsDomain (AddMonoidAlgebra ℤ (κ → ℚ)) := NoZeroDivisors.to_isDomain _
  exact mul_ne_zero (pow_ne_zero _ (bracket_ne_zero (indicatorVector_singleton_ne_zero a))) hw

/-- The sums of the parts that contain `a` grow by one factor with every component. -/
theorem map_onlyAt_eq_onlyAtSum_insert {w : AddMonoidAlgebra ℤ (κ → ℚ)} {i : κ} {J : Finset κ}
    (ha : a ∈ J) (hi : i ∉ J) (h1 : e i a = 1) {p q : AddMonoidAlgebra ℤ (κ → ℚ)}
    (h : setZero i p * denominator J = bracket (linkVector e i J) * q)
    (hq : mapDomainRingHom ℤ (onlyAt a) q = onlyAtSum a w J) :
    mapDomainRingHom ℤ (onlyAt a) p = onlyAtSum a w (insert i J) := by
  have h2 := mul_map_onlyAt_insert ha hi h1 h
  rw [hq] at h2
  rw [onlyAtSum] at h2 ⊢
  rw [card_insert_of_notMem hi]
  have hJ : 0 < J.card := card_pos.2 ⟨a, ha⟩
  split_ifs at h2 with hc
  · rw [mul_comm] at h2
    rw [mul_left_cancel_bracket (indicatorVector_singleton_ne_zero a) h2, hc]
  · rw [mul_one] at h2
    rw [h2, ← mul_assoc, ← pow_succ', show J.card - 2 + 1 = J.card + 1 - 2 by omega]

/-- Only the variable of `a` occurs in the sum of the component `a`. -/
theorem map_onlyAt_eq_self {w : AddMonoidAlgebra ℤ (κ → ℚ)}
    (hw : ∀ v ∈ w.coeff.support, ∀ i ∉ ({a} : Finset κ), v i = 0) :
    mapDomainRingHom ℤ (onlyAt a) w = w := by
  rw [mapDomainRingHom_apply]
  refine (mapDomain_congr_support (g := id) fun v hv => funext fun j => ?_).trans
    (congrArg AddMonoidAlgebra.ofCoeff Finsupp.mapDomain_id)
  by_cases hj : j = a
  · subst hj
    simp [onlyAt_apply]
  · simp [onlyAt_apply, hj, hw v hv j (by simpa using hj)]

theorem setZero_neg (i : κ) (p : AddMonoidAlgebra ℤ (κ → ℚ)) : setZero i (-p) = -setZero i p := by
  rw [setZero_eq, map_neg, setZero_eq]

theorem setZero_comm (i j : κ) (p : AddMonoidAlgebra ℤ (κ → ℚ)) :
    setZero i (setZero j p) = setZero j (setZero i p) := by
  simp only [setZero, mapDomain_mapDomain]
  refine congrArg (fun f => mapDomain f p) (funext fun v => ?_)
  by_cases h : i = j
  · rw [h]
  · exact update_comm (Ne.symm h) _ _ _

/-- A sum that is its own negative vanishes. -/
theorem eq_zero_of_eq_neg {ι : Type*} {p : AddMonoidAlgebra ℤ ι} (h : p = -p) : p = 0 := by
  ext v
  have h1 := DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff h) v
  rw [coeff_neg, Finsupp.neg_apply] at h1
  simpa using (by omega : p.coeff v = 0)

/-- The linking numbers with a part after one variable of a larger part is set to zero. -/
theorem setZero_bracket_linkVector_insert {i k : κ} {J : Finset κ} (hi : i ∉ J) :
    setZero i (bracket (linkVector e k (insert i J))) = bracket (linkVector e k J) := by
  rw [setZero_eq, mapDomainRingHom_apply, mapDomain_bracket]
  refine congrArg bracket (funext fun j => ?_)
  show update (linkVector e k (insert i J)) i 0 j = _
  by_cases hj : j = i
  · subst hj
    simp [linkVector, hi]
  · simp [linkVector, hj]

/-- A total changes its sign with the sum. -/
theorem total_neg {ι : Type*} (p : AddMonoidAlgebra ℤ ι) :
    ((-p).coeff.sum fun _ c => c) = -p.coeff.sum fun _ c => c := by
  rw [coeff_neg, Finsupp.sum_neg_index fun _ => rfl, Finsupp.sum, Finsupp.sum, sum_neg_distrib]

/-- **Signs for the relations of Torres.**  Sums that satisfy the relations of Torres up to sign
are, with suitable signs, a potential family, when the component `a` has linking number one with
all the others. -/
theorem exists_potentialFamily_of_torres (he : ∀ i, i ≠ a → e i a = 1)
    (he' : ∀ i, i ≠ a → e a i = 1) (P : Finset κ → AddMonoidAlgebra ℤ (κ → ℚ))
    (hsupp : ∀ J, ∀ v ∈ (P J).coeff.support, ∀ i ∉ J, v i = 0)
    (htot : ((P {a}).coeff.sum fun _ c => c) = 1 ∨ ((P {a}).coeff.sum fun _ c => c) = -1)
    (hsymm : ∀ i, mapDomain (fun v => -v) (P {i}) = P {i} ∨
      mapDomain (fun v => -v) (P {i}) = -P {i})
    (htorres : ∀ J i, i ∉ J → J.Nonempty →
      setZero i (P (insert i J)) * denominator J = bracket (linkVector e i J) * P J ∨
        setZero i (P (insert i J)) * denominator J = -(bracket (linkVector e i J) * P J)) :
    ∃ F : PotentialFamily e, ∀ J, F.poly J = P J ∨ F.poly J = -P J := by
  obtain ⟨w, hw, hw1⟩ : ∃ w, (w = P {a} ∨ w = -P {a}) ∧ (w.coeff.sum fun _ c => c) = 1 := by
    rcases htot with h | h
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr rfl, by rw [total_neg, h, neg_neg]⟩
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw1
  have hsupp' : ∀ {J q}, q = P J ∨ q = -P J → ∀ v ∈ q.coeff.support, ∀ i ∉ J, v i = 0 := by
    rintro J q (rfl | rfl) v hv
    · exact hsupp J v hv
    · exact hsupp J v (by simpa using hv)
  -- a relation with the right sign
  have hsign : ∀ {J i q}, i ∉ J → J.Nonempty → (q = P J ∨ q = -P J) →
      ∃ p, (p = P (insert i J) ∨ p = -P (insert i J)) ∧
        setZero i p * denominator J = bracket (linkVector e i J) * q := by
    intro J i q hi hJ hq
    have key : setZero i (P (insert i J)) * denominator J = bracket (linkVector e i J) * q ∨
        setZero i (P (insert i J)) * denominator J = -(bracket (linkVector e i J) * q) := by
      rcases hq with rfl | rfl
      · exact htorres J i hi hJ
      · rw [mul_neg, neg_neg]
        exact (htorres J i hi hJ).symm
    rcases key with h | h
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr rfl, by rw [setZero_neg, neg_mul, h, neg_neg]⟩
  have hQ : ∀ J : Finset κ, ∃ q, (q = P J ∨ q = -P J) ∧
      (a ∈ J → mapDomainRingHom ℤ (onlyAt a) q = onlyAtSum a w J) := by
    intro J
    induction hn : J.card using Nat.strong_induction_on generalizing J with
    | _ n ih =>
      by_cases ha : a ∈ J
      swap
      · exact ⟨_, .inl rfl, fun h => absurd h ha⟩
      by_cases hJ : ∃ i ∈ J, i ≠ a
      · obtain ⟨i, hi, hia⟩ := hJ
        have ha' : a ∈ J.erase i := mem_erase.2 ⟨hia.symm, ha⟩
        obtain ⟨q, hq, hqw⟩ := ih _ (hn ▸ card_erase_lt_of_mem hi) (J.erase i) rfl
        obtain ⟨p, hp, h⟩ := hsign (notMem_erase i J) ⟨a, ha'⟩ hq
        rw [insert_erase hi] at hp
        refine ⟨p, hp, fun _ => ?_⟩
        rw [map_onlyAt_eq_onlyAtSum_insert ha' (notMem_erase i J) (he i hia) h (hqw ha'),
          insert_erase hi]
      · obtain rfl : J = {a} := eq_singleton_iff_unique_mem.2 ⟨ha, by push Not at hJ; exact hJ⟩
        exact ⟨w, hw, fun _ => by
          rw [map_onlyAt_eq_self (hsupp' hw), onlyAtSum, card_singleton, pow_zero, one_mul]⟩
  choose Q hQP hQw using hQ
  have hF : ∀ J : Finset κ, ∃ q, (q = P J ∨ q = -P J) ∧ (a ∈ J → q = Q J) ∧
      (a ∉ J → J.Nonempty →
        setZero a (Q (insert a J)) * denominator J = bracket (linkVector e a J) * q) := by
    intro J
    by_cases ha : a ∈ J
    · exact ⟨Q J, hQP J, fun _ => rfl, fun h => absurd ha h⟩
    by_cases hJ : J.Nonempty
    swap
    · exact ⟨P J, .inl rfl, fun h => absurd h ha, fun _ h => absurd h hJ⟩
    have h := htorres J a ha hJ
    rcases hQP (insert a J) with h1 | h1 <;> rcases h with h | h
    · exact ⟨P J, .inl rfl, fun h => absurd h ha, fun _ _ => by rw [h1, h]⟩
    · exact ⟨-P J, .inr rfl, fun h => absurd h ha, fun _ _ => by rw [h1, h, mul_neg]⟩
    · exact ⟨-P J, .inr rfl, fun h => absurd h ha, fun _ _ => by
        rw [h1, setZero_neg, neg_mul, h, mul_neg]⟩
    · exact ⟨P J, .inl rfl, fun h => absurd h ha, fun _ _ => by
        rw [h1, setZero_neg, neg_mul, h, neg_neg]⟩
  choose F hFP hFQ hFa using hF
  have hFw : ∀ J, a ∈ J → mapDomainRingHom ℤ (onlyAt a) (F J) = onlyAtSum a w J := fun J ha => by
    rw [hFQ J ha, hQw J ha]
  have hFa' : ∀ J, a ∉ J → J.Nonempty →
      setZero a (F (insert a J)) * denominator J = bracket (linkVector e a J) * F J :=
    fun J ha hJ => by rw [hFQ _ (mem_insert_self a J), hFa J ha hJ]
  have hmap : ∀ (f : (κ → ℚ) → (κ → ℚ)) (p : AddMonoidAlgebra ℤ (κ → ℚ)),
      ((mapDomain f p).coeff.sum fun _ c => c) = p.coeff.sum fun _ c => c := sum_coeff_mapDomain
  have htotal : ∀ i, ((F {i}).coeff.sum fun _ c => c) = 1 := by
    intro i
    by_cases hi : i = a
    · subst hi
      have h := hFw {i} (mem_singleton_self i)
      rw [onlyAtSum, card_singleton, pow_zero, one_mul] at h
      rw [← hw1, ← h, mapDomainRingHom_apply, hmap]
    · have h := hFa' {i} (by simpa using Ne.symm hi) (singleton_nonempty i)
      have hl : linkVector e a {i} = indicatorVector {i} := funext fun j => by
        by_cases hj : j = i
        · subst hj
          simp [linkVector, indicatorVector, he' j hi]
        · simp [linkVector, indicatorVector, hj]
      rw [denominator, if_pos (card_singleton i), hl, mul_comm] at h
      have h2 := hFw {a, i} (mem_insert_self a {i})
      rw [onlyAtSum, card_insert_of_notMem (by simpa using Ne.symm hi), card_singleton, pow_zero,
        one_mul] at h2
      rw [← mul_left_cancel_bracket (indicatorVector_singleton_ne_zero i) h, setZero, hmap, ← hw1,
        ← h2, mapDomainRingHom_apply, hmap]
  have hmem : ∀ J i, a ∈ J → i ∉ J →
      setZero i (F (insert i J)) * denominator J = bracket (linkVector e i J) * F J := by
    intro J i ha hi
    have hia : i ≠ a := fun h => hi (h ▸ ha)
    obtain ⟨p, hp, h⟩ := hsign hi ⟨a, ha⟩ (hFP J)
    have hp' : p = F (insert i J) ∨ p = -F (insert i J) := by
      rcases hp with rfl | rfl <;> rcases hFP (insert i J) with h | h <;> simp [h]
    rcases hp' with rfl | rfl
    · exact h
    have h1 := map_onlyAt_eq_onlyAtSum_insert ha hi (he i hia) h (hFw J ha)
    rw [map_neg, hFw _ (mem_insert_of_mem ha)] at h1
    exact absurd (eq_zero_of_eq_neg h1.symm) (onlyAtSum_ne_zero hw0 _)
  refine ⟨⟨F, fun J => hsupp' (hFP J), htotal, fun i => ?_, fun J i hi hJ => ?_⟩, hFP⟩
  · have h : mapDomain (fun v => -v) (F {i}) = F {i} ∨
        mapDomain (fun v => -v) (F {i}) = -F {i} := by
      have hneg : mapDomain (fun v : κ → ℚ => -v) (-P {i}) = -mapDomain (fun v => -v) (P {i}) :=
        map_neg (mapDomainRingHom ℤ (negAddMonoidHom : (κ → ℚ) →+ (κ → ℚ))) _
      rcases hFP {i} with h | h <;> rw [h]
      · exact hsymm i
      · rw [hneg, neg_neg]
        exact (hsymm i).imp (congrArg Neg.neg) fun h => by rw [h, neg_neg]
    refine h.resolve_right fun h => ?_
    have h1 := hmap (fun v => -v) (F {i})
    rw [h, total_neg, htotal] at h1
    omega
  by_cases ha : a ∈ J
  · exact hmem J i ha hi
  by_cases hia : i = a
  · subst hia
    exact hFa' J hi hJ
  have ha1 : a ∉ insert i J := by simp [Ne.symm hia, ha]
  have hi2 : i ∉ insert a J := by simp [hia, hi]
  have hc := card_pos.2 hJ
  have h1 := congrArg (setZero i) (hFa' _ ha1 (insert_nonempty i J))
  have h2 := congrArg (setZero a) (hmem _ i (mem_insert_self a J) hi2)
  rw [denominator, if_neg (by rw [card_insert_of_notMem hi]; omega), mul_one, setZero_eq i (_ * _),
    map_mul, ← setZero_eq, ← setZero_eq, setZero_bracket_linkVector_insert hi] at h1
  rw [denominator, if_neg (by rw [card_insert_of_notMem ha]; omega), mul_one, setZero_eq a (_ * _),
    map_mul, ← setZero_eq, ← setZero_eq, setZero_bracket_linkVector_insert ha, setZero_comm,
    insert_comm, h1] at h2
  have hv : linkVector e a J ≠ 0 := fun h0 => by
    obtain ⟨j, hj⟩ := hJ
    have := congrFun h0 j
    simp [linkVector, hj, he' j fun h => ha (h ▸ hj)] at this
  refine mul_left_cancel_bracket hv ?_
  linear_combination denominator J * h2 + bracket (linkVector e i J) * hFa' J ha hJ

namespace PotentialFamily

/-- The sum of a part with `a` after all the other variables are set to zero. -/
theorem map_onlyAt_poly (F : PotentialFamily e) (he : ∀ i, i ≠ a → e i a = 1) {J : Finset κ}
    (ha : a ∈ J) : mapDomainRingHom ℤ (onlyAt a) (F.poly J) = onlyAtSum a (F.poly {a}) J := by
  induction hn : J.card using Nat.strong_induction_on generalizing J with
  | _ n ih =>
    by_cases hJ : ∃ i ∈ J, i ≠ a
    · obtain ⟨i, hi, hia⟩ := hJ
      have ha' : a ∈ J.erase i := mem_erase.2 ⟨hia.symm, ha⟩
      have h := map_onlyAt_eq_onlyAtSum_insert ha' (notMem_erase i J) (he i hia)
        (F.torres _ i (notMem_erase i J) ⟨a, ha'⟩) (ih _ (hn ▸ card_erase_lt_of_mem hi) ha' rfl)
      rwa [insert_erase hi] at h
    · obtain rfl : J = {a} := eq_singleton_iff_unique_mem.2 ⟨ha, by push Not at hJ; exact hJ⟩
      rw [map_onlyAt_eq_self (F.supported _), onlyAtSum, card_singleton, pow_zero, one_mul]

/-- **The signs are unique.**  Two potential families whose sums agree up to sign are equal, when
the component `a` has linking number one with all the others. -/
theorem poly_eq_of_eq_or_eq_neg {F G : PotentialFamily e} (he : ∀ i, i ≠ a → e i a = 1)
    (he' : ∀ i, i ≠ a → e a i = 1)
    (h : ∀ J : Finset κ, J.Nonempty → F.poly J = G.poly J ∨ F.poly J = -G.poly J) {J : Finset κ}
    (hJ : J.Nonempty) : F.poly J = G.poly J := by
  have h0 : F.poly {a} = G.poly {a} := (h {a} (singleton_nonempty a)).resolve_right fun h1 => by
    have := F.total a
    rw [h1, total_neg, G.total] at this
    omega
  have hw0 : G.poly {a} ≠ 0 := fun h1 => by simpa [h1] using G.total a
  have hmem : ∀ J : Finset κ, a ∈ J → F.poly J = G.poly J := fun J ha =>
    (h J ⟨a, ha⟩).resolve_right fun h1 => by
      have h2 := F.map_onlyAt_poly he ha
      rw [h1, map_neg, G.map_onlyAt_poly he ha, h0] at h2
      exact onlyAtSum_ne_zero hw0 _ (eq_zero_of_eq_neg h2.symm)
  by_cases ha : a ∈ J
  · exact hmem J ha
  have hv : linkVector e a J ≠ 0 := fun h0 => by
    obtain ⟨j, hj⟩ := hJ
    have := congrFun h0 j
    simp [linkVector, hj, he' j fun h => ha (h ▸ hj)] at this
  refine mul_left_cancel_bracket hv ?_
  rw [← F.torres J a ha hJ, ← G.torres J a ha hJ, hmem _ (mem_insert_self a J)]

end PotentialFamily

end Lescop
