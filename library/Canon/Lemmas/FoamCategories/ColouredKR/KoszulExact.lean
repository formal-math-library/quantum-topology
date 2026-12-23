import Canon.Lemmas.FoamCategories.ColouredKR.Koszul
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Abel

/-!
# Exactness of the Koszul complex of a regular family

The Koszul differential of a pair of families `a`, `b` on the free module with a basis element
`e_S` for every set `S` of indices is the sum of a part that lowers the sets, by the `b r`, and a
part that raises them, by the `a r`.  If each `b r` is a non-zero-divisor modulo the earlier ones,
for some order of the indices, the lowering part is exact away from the empty set.

## Main results

* `FoamCat.Koszul.differential_eq`: the two parts of the differential.
* `FoamCat.Koszul.exists_lowering_eq`: exactness of the lowering part.
-/

open scoped symmDiff

namespace FoamCat

namespace Koszul

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The sign of the place of `r` in the set `S`. -/
noncomputable def placeSign (S : Finset (Fin m)) (r : Fin m) : R :=
  (-1) ^ (S.filter (· < r)).card

/-- Contraction with the dual of the basis vector `r`. -/
noncomputable def contract (r : Fin m) :
    (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) :=
  Finsupp.linearCombination R fun S =>
    if r ∈ S then Finsupp.single (S.erase r) (placeSign S r) else 0

/-- Exterior multiplication by the basis vector `r`. -/
noncomputable def wedge (r : Fin m) :
    (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) :=
  Finsupp.linearCombination R fun S =>
    if r ∈ S then 0 else Finsupp.single (insert r S) (placeSign S r)

/-- The part of the Koszul differential that lowers the sets. -/
noncomputable def lowering (b : Fin m → R) :
    (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) :=
  ∑ r, b r • contract r

/-- The part of the Koszul differential that raises the sets. -/
noncomputable def raising (a : Fin m → R) :
    (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) :=
  ∑ r, a r • wedge r

/-- The Koszul differential of the pairs `(a r, b r)`. -/
noncomputable def differential (a b : Fin m → R) :
    (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) :=
  Finsupp.linearCombination R fun S => ∑ r, Finsupp.single (symmDiff S {r})
    ((-1) ^ (S.filter (· < r)).card * if r ∈ S then b r else a r)

/-- The place sign squares to one. -/
theorem placeSign_mul_self (S : Finset (Fin m)) (r : Fin m) :
    placeSign (R := R) S r * placeSign S r = 1 := by
  rw [placeSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The differential is the sum of its raising and lowering parts. -/
theorem differential_eq (a b : Fin m → R) :
    differential a b = raising a + lowering b := by
  refine Finsupp.lhom_ext fun S c => ?_
  simp only [differential, raising, lowering, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, wedge, contract, Finsupp.linearCombination_single, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : r ∈ S
  · have e : S ∆ {r} = S.erase r := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      grind
    simp only [if_pos h, e, smul_zero, zero_add, Finsupp.smul_single, smul_eq_mul, placeSign]
    congr 1
    ring
  · have e : S ∆ {r} = insert r S := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      grind
    simp only [if_neg h, e, smul_zero, add_zero, Finsupp.smul_single, smul_eq_mul, placeSign]
    congr 1
    ring

/-- The square of the lowering part is zero. -/
theorem lowering_lowering (b : Fin m → R) (x : Finset (Fin m) →₀ R) :
    lowering b (lowering b x) = 0 := by
  have h : differential (0 : Fin m → R) b (differential 0 b x) =
      (∑ r, (0 : Fin m → R) r * b r) • x := linearCombination_linearCombination _ _ _
  have h0 : differential (0 : Fin m → R) b = lowering b := by
    simp [differential_eq, raising]
  simpa [h0] using h

/-- The coefficients of a contraction. -/
theorem contract_apply (r : Fin m) (x : Finset (Fin m) →₀ R) (T : Finset (Fin m)) :
    contract r x T = if r ∈ T then 0 else placeSign (insert r T) r * x (insert r T) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
    split_ifs <;> ring
  | single S c =>
    rw [contract, Finsupp.linearCombination_single]
    by_cases hT : r ∈ T
    · rw [if_pos hT]
      by_cases hS : r ∈ S
      · have hne : S.erase r ≠ T := fun h => by simp [← h] at hT
        simp [hS, hne]
      · simp [hS]
    · rw [if_neg hT]
      by_cases hS : r ∈ S
      · by_cases h : S = insert r T
        · subst h
          simp [Finset.erase_insert hT, mul_comm]
        · have hne : S.erase r ≠ T := fun e => h (by rw [← e, Finset.insert_erase hS])
          simp [hS, hne, h]
      · have h : S ≠ insert r T := fun e => hS (e ▸ Finset.mem_insert_self r T)
        simp [hS, h]

/-- The coefficients of an exterior multiplication. -/
theorem wedge_apply (r : Fin m) (x : Finset (Fin m) →₀ R) (T : Finset (Fin m)) :
    wedge r x T = if r ∈ T then placeSign (T.erase r) r * x (T.erase r) else 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
    split_ifs <;> ring
  | single S c =>
    rw [wedge, Finsupp.linearCombination_single]
    by_cases hT : r ∈ T
    · rw [if_pos hT]
      by_cases hS : r ∈ S
      · have h : S ≠ T.erase r := fun e => by simp [e] at hS
        simp [hS, h]
      · by_cases h : S = T.erase r
        · subst h
          simp [Finset.insert_erase hT, mul_comm]
        · have hne : insert r S ≠ T := fun e => h (by rw [← e, Finset.erase_insert hS])
          simp [hS, hne, h]
    · rw [if_neg hT]
      by_cases hS : r ∈ S
      · simp [hS]
      · have hne : insert r S ≠ T := fun e => hT (e ▸ Finset.mem_insert_self r S)
        simp [hS, hne]

/-- Contraction and exterior multiplication with the same vector add up to the identity. -/
theorem contract_wedge_add (r : Fin m) (x : Finset (Fin m) →₀ R) :
    contract r (wedge r x) + wedge r (contract r x) = x := by
  ext T
  rw [Finsupp.add_apply, contract_apply, wedge_apply, wedge_apply, contract_apply]
  by_cases hT : r ∈ T
  · have h : placeSign (R := R) (T.erase r) r = placeSign T r := by
      simp [placeSign, Finset.filter_erase]
    simp only [if_pos hT, if_neg (Finset.notMem_erase r T), Finset.insert_erase hT, zero_add,
      h, ← mul_assoc, placeSign_mul_self, one_mul]
  · have h : placeSign (R := R) (insert r T) r = placeSign T r := by
      simp [placeSign, Finset.filter_insert]
    simp only [if_neg hT, if_pos (Finset.mem_insert_self r T), Finset.erase_insert hT, add_zero,
      h, ← mul_assoc, placeSign_mul_self, one_mul]

/-- Contraction and exterior multiplication with different vectors anticommute. -/
theorem contract_wedge_of_ne {r s : Fin m} (hrs : s ≠ r) (x : Finset (Fin m) →₀ R) :
    contract s (wedge r x) + wedge r (contract s x) = 0 := by
  ext T
  rw [Finsupp.add_apply, contract_apply, wedge_apply, wedge_apply, contract_apply,
    Finsupp.zero_apply]
  by_cases hr : r ∈ T
  · by_cases hs : s ∈ T
    · simp [hr, hs, hrs]
    · have hrU : r ∈ insert s T := Finset.mem_insert_of_mem hr
      have hsU : s ∉ T.erase r := fun h => hs (Finset.mem_of_mem_erase h)
      have e : (insert s T).erase r = insert s (T.erase r) := Finset.erase_insert_of_ne hrs
      have e₁ : T.erase r = T ∆ {r} := by
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        grind
      have e₂ : insert s (T.erase r) = (insert s T) ∆ {r} := by
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase,
          Finset.mem_insert]
        grind
      have h₁ : placeSign (R := R) (insert s (T.erase r)) s =
          (if r < s then -1 else 1) * placeSign (insert s T) s := by
        rw [e₂]; exact neg_one_pow_card_filter_symmDiff _ r s
      have e₃ : T.erase r = (insert s (T.erase r)) ∆ {s} := by
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase,
          Finset.mem_insert]
        grind
      have h₂ : placeSign (R := R) (T.erase r) r =
          (if s < r then -1 else 1) * placeSign (insert s (T.erase r)) r := by
        conv_lhs => rw [e₃]
        exact neg_one_pow_card_filter_symmDiff _ s r
      simp only [if_pos hr, if_neg hs, if_pos hrU, if_neg hsU, e, h₁, h₂]
      rcases lt_or_gt_of_ne hrs with h | h <;> simp only [h, h.not_gt, if_true, if_false] <;>
        ring
  · by_cases hs : s ∈ T
    · simp [hr, hs]
    · simp [hr, hs, Finset.mem_insert, Ne.symm hrs]

/-- The lowering part and exterior multiplication by `r` anticommute up to `b r`. -/
theorem lowering_wedge (b : Fin m → R) (r : Fin m) (x : Finset (Fin m) →₀ R) :
    lowering b (wedge r x) = b r • x - wedge r (lowering b x) := by
  rw [eq_sub_iff_add_eq]
  simp only [lowering, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← smul_add]
  rw [Finset.sum_eq_single r (fun s _ hs => by rw [contract_wedge_of_ne hs, smul_zero])
    (fun h => absurd (Finset.mem_univ r) h), contract_wedge_add]

/-- The coefficients of the lowering part. -/
theorem lowering_apply (b : Fin m → R) (x : Finset (Fin m) →₀ R) (T : Finset (Fin m)) :
    lowering b x T = ∑ r ∈ Tᶜ, b r * (placeSign (insert r T) r * x (insert r T)) := by
  rw [lowering, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm.trans
    (Finset.sum_congr rfl fun r hr => ?_)
  · simp [contract_apply, Finset.notMem_compl.1 hr]
  · simp [contract_apply, Finset.mem_compl.1 hr]

/-- The value of the lowering part at the empty set lies in the ideal of the family. -/
theorem lowering_apply_empty_mem (b : Fin m → R) (x : Finset (Fin m) →₀ R) :
    lowering b x ∅ ∈ Ideal.span (Set.range b) := by
  rw [lowering_apply]
  exact sum_mem fun r _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨r, rfl⟩)

/-- An element of the ideal of the family is the value of the lowering part at the empty set. -/
theorem exists_lowering_eq_single (b : Fin m → R) {T : Finset (Fin m)} {p : R}
    (hp : p ∈ Ideal.span (b '' T)) :
    ∃ y, (∀ S, ¬ S ⊆ T → y S = 0) ∧ lowering b y = Finsupp.single ∅ p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨r, hr, rfl⟩ := hp
    refine ⟨wedge r (Finsupp.single ∅ 1), fun S hS => ?_, ?_⟩
    · rw [wedge_apply]
      split_ifs with h
      · rw [Finsupp.single_apply, if_neg, mul_zero]
        intro e
        refine hS ?_
        rw [← Finset.insert_erase h, ← e]
        simpa using hr
      · rfl
    · have h0 : lowering b (Finsupp.single ∅ (1 : R)) = 0 := by
        simp [lowering, contract]
      rw [lowering_wedge, h0, map_zero, sub_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨y, hy, hy'⟩ := hp
    obtain ⟨z, hz, hz'⟩ := hq
    exact ⟨y + z, fun S hS => by simp [hy S hS, hz S hS],
      by rw [map_add, hy', hz', Finsupp.single_add]⟩
  | smul c p _ hp =>
    obtain ⟨y, hy, hy'⟩ := hp
    exact ⟨c • y, fun S hS => by simp [hy S hS],
      by rw [map_smul, hy', Finsupp.smul_single]⟩

/-- The lowering part is exact away from the empty set on the sets inside `T`. -/
def IsExactOn (b : Fin m → R) (T : Finset (Fin m)) : Prop :=
  ∀ x : Finset (Fin m) →₀ R, (∀ S, ¬ S ⊆ T → x S = 0) → x ∅ = 0 → lowering b x = 0 →
    ∃ y, (∀ S, ¬ S ⊆ T → y S = 0) ∧ lowering b y = x

/-- Adding an index whose value is a non-zero-divisor modulo the others keeps exactness. -/
theorem IsExactOn.insert {b : Fin m → R} {T : Finset (Fin m)} (hT : IsExactOn b T) {r : Fin m}
    (hr : r ∉ T)
    (hreg : ∀ p, b r * p ∈ Ideal.span (b '' T) → p ∈ Ideal.span (b '' T)) :
    IsExactOn b (insert r T) := by
  intro x hx hx0 hlx
  have hsub : ∀ {S}, r ∉ S → ¬ S ⊆ T → ¬ S ⊆ Insert.insert r T := fun hrS hS hS' =>
    hS ((Finset.subset_insert_iff_of_notMem hrS).1 hS')
  set x₁ := contract r x with hx₁
  set x₀ := contract r (wedge r x) with hx₀
  have hdec : x₀ + wedge r x₁ = x := contract_wedge_add r x
  have hs₁ : ∀ S, ¬ S ⊆ T → x₁ S = 0 := fun S hS => by
    rw [hx₁, contract_apply]
    split_ifs with h
    · rfl
    · rw [hx (Insert.insert r S), mul_zero]
      exact fun hS' => hsub h hS ((Finset.subset_insert r S).trans hS')
  have hs₀ : ∀ S, ¬ S ⊆ T → x₀ S = 0 := fun S hS => by
    rw [hx₀, contract_apply]
    split_ifs with h
    · rfl
    · rw [wedge_apply, if_pos (Finset.mem_insert_self r S), Finset.erase_insert h,
        hx S (hsub h hS), mul_zero, mul_zero]
  have hs₀0 : x₀ ∅ = 0 := by
    have h := congrArg (fun y => y ∅) hdec
    simpa [wedge_apply, hx0] using h
  -- the lowering part does not leave the sets inside `T`
  have hlow : ∀ y : Finset (Fin m) →₀ R, (∀ S, ¬ S ⊆ T → y S = 0) →
      ∀ S, ¬ S ⊆ T → lowering b y S = 0 := fun y hy S hS => by
    rw [lowering_apply]
    exact Finset.sum_eq_zero fun s _ => by
      rw [hy _ fun h => hS ((Finset.subset_insert s S).trans h), mul_zero, mul_zero]
  -- the two components of the cycle condition
  have hcyc : lowering b x₀ + b r • x₁ - wedge r (lowering b x₁) = 0 := by
    rw [← hlx, ← hdec, map_add, lowering_wedge, add_sub_assoc]
  have h₁ : lowering b x₁ = 0 := by
    ext S
    by_cases hS : S ⊆ T
    · have hrS : r ∉ S := fun h => hr (hS h)
      have hU : ¬ Insert.insert r S ⊆ T := fun h => hr (h (Finset.mem_insert_self r S))
      have h := congrArg (fun y => y (Insert.insert r S)) hcyc
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply,
        hs₁ _ hU, hlow _ hs₀ _ hU, smul_zero, add_zero, zero_sub, neg_eq_zero, wedge_apply,
        Finset.mem_insert_self, if_true, Finset.erase_insert hrS] at h
      have h' := congrArg (placeSign S r * ·) h
      simpa [← mul_assoc, placeSign_mul_self] using h'
    · exact hlow _ hs₁ S hS
  have h₀ : lowering b x₀ + b r • x₁ = 0 := by
    rwa [h₁, map_zero, sub_zero] at hcyc
  -- the value of `x₁` at the empty set
  have hmem : x₁ ∅ ∈ Ideal.span (b '' T) := by
    refine hreg _ ?_
    have h := congrArg (fun y => y ∅) h₀
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at h
    rw [eq_neg_of_add_eq_zero_right h, lowering_apply]
    refine neg_mem (sum_mem fun s _ => ?_)
    by_cases hsT : s ∈ T
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, hsT, rfl⟩)
    · rw [hs₀ _ fun h => hsT (h (Finset.mem_insert_self s _)), mul_zero, mul_zero]
      exact zero_mem _
  obtain ⟨z, hz, hz'⟩ := exists_lowering_eq_single b hmem
  obtain ⟨z₂, hz₂, hz₂'⟩ := hT (x₁ - lowering b z)
    (fun S hS => by simp [hs₁ S hS, hlow _ hz S hS])
    (by simp [hz'])
    (by rw [map_sub, h₁, lowering_lowering, sub_zero])
  -- the value at the empty set does not matter for the lowering part
  set y₁ := (z + z₂).erase ∅ with hy₁
  have hy₁' : lowering b y₁ = x₁ := by
    have h : z + z₂ = Finsupp.single ∅ ((z + z₂) ∅) + y₁ := (Finsupp.single_add_erase ∅ _).symm
    have h0 : ∀ c : R, lowering b (Finsupp.single ∅ c) = 0 := fun c => by
      simp [lowering, contract]
    have e := congrArg (lowering b) h
    rw [map_add, map_add, h0, zero_add, hz₂', add_sub_cancel] at e
    exact e.symm
  have hys₁ : ∀ S, ¬ S ⊆ T → y₁ S = 0 := fun S hS => by
    have h : S ≠ ∅ := fun e => hS (e ▸ Finset.empty_subset T)
    simp [hy₁, Finsupp.erase_ne h, hz S hS, hz₂ S hS]
  obtain ⟨y₀, hys₀, hy₀'⟩ := hT (x₀ + b r • y₁)
    (fun S hS => by simp [hs₀ S hS, hys₁ S hS])
    (by simp [hs₀0, hy₁])
    (by rw [map_add, map_smul, hy₁', h₀])
  refine ⟨y₀ - wedge r y₁, fun S hS => ?_, ?_⟩
  · rw [Finsupp.sub_apply, hys₀ S fun h => hS (h.trans (Finset.subset_insert r T)), wedge_apply,
      zero_sub, neg_eq_zero]
    split_ifs with h
    · rw [hys₁ _ fun h' => hS ?_, mul_zero]
      rw [← Finset.insert_erase h]
      exact Finset.insert_subset_insert r h'
    · rfl
  · rw [map_sub, hy₀', lowering_wedge, hy₁', add_sub_assoc, sub_sub_cancel]
    exact hdec

/-- If every member of the family is a non-zero-divisor modulo the earlier ones for an order of
the indices, the lowering part is exact away from the empty set. -/
theorem exists_lowering_eq (b : Fin m → R) (ord : Fin m → ℕ) (hord : Function.Injective ord)
    (hreg : ∀ r p, b r * p ∈ Ideal.span (b '' {s | ord s < ord r}) →
      p ∈ Ideal.span (b '' {s | ord s < ord r}))
    (x : Finset (Fin m) →₀ R) (hx0 : x ∅ = 0) (hx : lowering b x = 0) :
    ∃ y, lowering b y = x := by
  have key : ∀ n, IsExactOn b (Finset.univ.filter (ord · < n)) := by
    intro n
    induction n with
    | zero =>
      intro x hx hx0 _
      refine ⟨0, fun _ _ => rfl, ?_⟩
      ext S
      by_cases hS : S = ∅
      · simp [hS, hx0]
      · rw [hx S (by simpa using hS)]
        simp
    | succ n ih =>
      by_cases h : ∃ r, ord r = n
      · obtain ⟨r, rfl⟩ := h
        have e : Finset.univ.filter (ord · < ord r + 1) =
            insert r (Finset.univ.filter (ord · < ord r)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.1 h).symm.imp (fun e => hord e) id,
            by rintro (rfl | h) <;> omega⟩
        rw [e]
        exact ih.insert (by simp) (fun p hp => by
          simpa using hreg r p (by simpa using hp))
      · have e : Finset.univ.filter (ord · < n + 1) = Finset.univ.filter (ord · < n) := by
          refine Finset.filter_congr fun s _ => ⟨fun hs => ?_, fun hs => Nat.lt_succ_of_lt hs⟩
          exact lt_of_le_of_ne (Nat.le_of_lt_succ hs) fun e => h ⟨s, e⟩
        rw [e]
        exact ih
  obtain ⟨N, hN⟩ : ∃ N, ∀ r, ord r < N :=
    ⟨Finset.univ.sup ord + 1, fun r => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ r))⟩
  obtain ⟨y, -, hy⟩ := key N x
    (fun S hS => absurd (fun s _ => Finset.mem_filter.2 ⟨Finset.mem_univ s, hN s⟩) hS) hx0 hx
  exact ⟨y, hy⟩

end Koszul

end FoamCat
