/-
The Koszul homology of a family in the ideal of an exact subfamily.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.KoszulLift
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Koszul homology of a family in the ideal of an exact subfamily

If the values outside `T` lie in the ideal of the values on `T`, a change of the free module by
exterior multiplications removes them.  If the lowering part is moreover exact on `T`, a cycle is
a boundary up to classes at the sets away from `T`, and these are free over the quotient by the
ideal.

## Main results

* `FoamCat.Koszul.exists_cycleBasis`: **the homology is free over the quotient**.
-/

noncomputable section

namespace FoamCat

namespace Koszul

variable {R : Type*} [CommRing R] {m : ℕ}

/-- A contraction with the same vector twice is zero. -/
theorem contract_contract_self (r : Fin m) (x : Finset (Fin m) →₀ R) :
    contract r (contract r x) = 0 := by
  ext S
  simp [contract_apply]

/-- The lowering part and contraction anticommute. -/
theorem lowering_contract (b : Fin m → R) (r : Fin m) (x : Finset (Fin m) →₀ R) :
    lowering b (contract r x) = -contract r (lowering b x) := by
  classical
  have h := lowering_lowering (fun s => b s + Pi.single (M := fun _ => R) r 1 s) x
  have e : lowering (fun s => b s + Pi.single (M := fun _ => R) r 1 s) =
      lowering b + contract r := by
    simp only [lowering, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single r (fun s _ hs => by simp [hs]) fun h =>
      absurd (Finset.mem_univ r) h]
    simp
  rw [e] at h
  simp only [LinearMap.add_apply, map_add, lowering_lowering, contract_contract_self, zero_add,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The lowering part is exact on the sets that add to one inside `T` indices of value zero. -/
theorem exists_lowering_eq_of_forall_zero {b : Fin m → R} {T : Finset (Fin m)}
    (hT : IsExactOn b T) {s : Finset (Fin m)} (hs : ∀ r ∈ s, r ∉ T ∧ b r = 0)
    {x : Finset (Fin m) →₀ R} (hx : ∀ S, ¬ S ⊆ T ∪ s → x S = 0) (hlx : lowering b x = 0)
    (hI : ∀ U ⊆ s, x U ∈ Ideal.span (b '' T)) :
    ∃ y, (∀ S, ¬ S ⊆ T ∪ s → y S = 0) ∧ lowering b y = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.union_empty] at hx ⊢
    obtain ⟨y, hy, hy'⟩ := exists_lowering_eq_single b (hI ∅ subset_rfl)
    have hsub : ∀ S, ¬ S ⊆ T → S ≠ ∅ := fun S hS e => hS (e ▸ Finset.empty_subset T)
    obtain ⟨z, hz, hz'⟩ := hT (x - Finsupp.single ∅ (x ∅))
      (fun S hS => by simp [hx S hS, hsub S hS])
      (by simp) (by rw [map_sub, hlx, ← hy', lowering_lowering, sub_zero])
    exact ⟨y + z, fun S hS => by simp [hy S hS, hz S hS],
      by rw [map_add, hy', hz', add_sub_cancel]⟩
  | @insert r s hrs ih =>
    obtain ⟨hrT, hr0⟩ := hs r (Finset.mem_insert_self r s)
    have hs' : ∀ q ∈ s, q ∉ T ∧ b q = 0 := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hr : r ∉ T ∪ s := by simp [hrT, hrs]
    have he : T ∪ insert r s = insert r (T ∪ s) := Finset.union_insert r T s
    rw [he] at hx ⊢
    have hwedge : ∀ y, lowering b (wedge r y) = -wedge r (lowering b y) := fun y => by
      rw [lowering_wedge, hr0, zero_smul, zero_sub]
    have hcon : ∀ (y : Finset (Fin m) →₀ R) (S : Finset (Fin m)), ¬ S ⊆ T ∪ s →
        (∀ S', ¬ S' ⊆ insert r (T ∪ s) → y S' = 0) →
        contract r y S = 0 := fun y S hS hy => by
      rw [contract_apply]
      split_ifs with h
      · rfl
      · rw [hy, mul_zero]
        exact fun h' => hS ((Finset.subset_insert_iff_of_notMem h).1
          ((Finset.subset_insert r S).trans h'))
    have hwx : ∀ S, ¬ S ⊆ insert r (T ∪ s) → wedge r x S = 0 := fun S hS => by
      rw [wedge_apply]
      split_ifs with h
      · rw [hx, mul_zero]
        intro h'
        refine hS ?_
        rw [← Finset.insert_erase h]
        exact Finset.insert_subset (Finset.mem_insert_self r _) h'
      · rfl
    obtain ⟨y₁, hy₁, hy₁'⟩ := ih hs' (x := contract r x) (fun S hS => hcon x S hS hx)
      (by rw [lowering_contract, hlx, map_zero, neg_zero]) fun U hU => by
        rw [contract_apply]
        split_ifs
        · exact zero_mem _
        · exact Ideal.mul_mem_left _ _ (hI _ (Finset.insert_subset_insert r hU))
    obtain ⟨y₀, hy₀, hy₀'⟩ := ih hs' (x := contract r (wedge r x))
      (fun S hS => hcon _ S hS hwx)
      (by rw [lowering_contract, hwedge, hlx, map_zero, neg_zero, map_zero, neg_zero])
      fun U hU => by
        rw [contract_apply]
        have hrU : r ∉ U := fun h => hrs (hU h)
        rw [if_neg hrU, wedge_apply, if_pos (Finset.mem_insert_self r U),
          Finset.erase_insert hrU]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
          (hI U (hU.trans (Finset.subset_insert r s))))
    refine ⟨y₀ - wedge r y₁, fun S hS => ?_, ?_⟩
    · rw [Finsupp.sub_apply, hy₀ S fun h => hS (h.trans (Finset.subset_insert r _)), wedge_apply,
        zero_sub, neg_eq_zero]
      split_ifs with h
      · rw [hy₁ _ fun h' => hS ?_, mul_zero]
        rw [← Finset.insert_erase h]
        exact Finset.insert_subset_insert r h'
      · rfl
    · rw [map_sub, hy₀', hwedge, hy₁', sub_neg_eq_add, contract_wedge_add]

/-- A linear automorphism that keeps the sizes of the sets. -/
def KeepsSize (A : (Finset (Fin m) →₀ R) ≃ₗ[R] (Finset (Fin m) →₀ R)) : Prop :=
  ∀ (i : ℕ) x, (∀ S, S.card ≠ i → x S = 0) →
    (∀ S, S.card ≠ i → A x S = 0) ∧ ∀ S, S.card ≠ i → A.symm x S = 0

/-- A value in the ideal of the values on `T` is removed by a change of the free module. -/
theorem exists_removed {b : Fin m → R} {T : Finset (Fin m)} {r : Fin m} (hr : r ∉ T)
    (hb : b r ∈ Ideal.span (b '' T)) :
    ∃ A : (Finset (Fin m) →₀ R) ≃ₗ[R] (Finset (Fin m) →₀ R),
      KeepsSize A ∧ ∀ x, lowering b (A x) = A (lowering (Function.update b r 0) x) := by
  classical
  obtain ⟨c, hc, hcs⟩ : ∃ c : Fin m → R, (∀ t ∉ T, c t = 0) ∧ ∑ t, c t * b t = b r := by
    suffices key : ∀ p ∈ Ideal.span (b '' T),
        ∃ c : Fin m → R, (∀ t ∉ T, c t = 0) ∧ ∑ t, c t * b t = p from key _ hb
    intro p hb
    induction hb using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨t, ht, rfl⟩ := hp
      exact ⟨Pi.single t 1, fun u hu => by simp [show u ≠ t from fun e => hu (e ▸ ht)],
        by simp [Pi.single_apply]⟩
    | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨c, hc, rfl⟩ := hp
      obtain ⟨d, hd, rfl⟩ := hq
      exact ⟨c + d, fun u hu => by simp [hc u hu, hd u hu],
        by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul a p _ hp =>
      obtain ⟨c, hc, rfl⟩ := hp
      exact ⟨a • c, fun u hu => by simp [hc u hu], by simp [Finset.mul_sum, mul_assoc]⟩
  set b' := Function.update b r 0 with hb'
  let h : (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) := ∑ t, c t • wedge t
  have hct : c r = 0 := hc r hr
  have hlow : ∀ y, lowering b' (h y) = b r • y - h (lowering b' y) := fun y => by
    simp only [h, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, lowering_wedge,
      smul_sub, Finset.sum_sub_distrib, smul_smul]
    rw [← Finset.sum_smul, ← hcs]
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = r
    · simp [ht, hct]
    · simp [hb', ht]
  have hcom : ∀ y, contract r (h y) = -h (contract r y) := fun y => by
    simp only [h, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = r
    · simp [ht, hct]
    · rw [eq_neg_of_add_eq_zero_left (contract_wedge_of_ne (Ne.symm ht) y), smul_neg]
  let n : (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) := h ∘ₗ contract r
  have hnn : n ∘ₗ n = 0 := LinearMap.ext fun x => by
    show h (contract r (h (contract r x))) = 0
    rw [hcom, contract_contract_self]
    simp
  let A : (Finset (Fin m) →₀ R) ≃ₗ[R] (Finset (Fin m) →₀ R) :=
    LinearEquiv.ofLinearMap (LinearMap.id - n) (LinearMap.id + n)
      (LinearMap.ext fun x => by
        simp [show n (n x) = 0 from LinearMap.congr_fun hnn x])
      (LinearMap.ext fun x => by
        simp [show n (n x) = 0 from LinearMap.congr_fun hnn x])
  have hlb : ∀ y, lowering b y = lowering b' y + b r • contract r y := fun y => by
    simp only [lowering, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
      ← Finset.sum_erase_add (f := fun t => b' t • contract t y) _ (Finset.mem_univ r)]
    simp only [hb', Function.update_self, zero_smul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  refine ⟨A, fun i x hx => ?_, fun x => ?_⟩
  · have hn : ∀ S, S.card ≠ i → n x S = 0 := fun S hS => by
      simp only [n, h, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t = r
      · simp [ht, hct]
      · rw [wedge_apply]
        split_ifs with htS
        · rw [contract_apply]
          split_ifs with hrS
          · simp
          · rw [hx, mul_zero, mul_zero, mul_zero]
            rw [Finset.card_insert_of_notMem hrS, Finset.card_erase_add_one htS]
            exact hS
        · simp
    exact ⟨fun S hS => by simp [A, hx S hS, hn S hS], fun S hS => by simp [A, hx S hS, hn S hS]⟩
  · show lowering b (x - h (contract r x)) = lowering b' x - h (contract r (lowering b' x))
    rw [map_sub, hlb x, hlb (h _), hlow, hcom, contract_contract_self, lowering_contract]
    simp only [map_neg, map_zero, neg_zero, smul_zero, add_zero, sub_neg_eq_add]
    abel

/-- All values outside `T` in the ideal of those on `T` are removed at once. -/
theorem exists_removed_all {b : Fin m → R} {T : Finset (Fin m)}
    (hb : ∀ r, b r ∈ Ideal.span (b '' T)) :
    ∃ A : (Finset (Fin m) →₀ R) ≃ₗ[R] (Finset (Fin m) →₀ R), KeepsSize A ∧
      ∀ x, lowering b (A x) = A (lowering ((T : Set (Fin m)).indicator b) x) := by
  classical
  suffices key : ∀ s : Finset (Fin m), Disjoint s T →
      ∃ A : (Finset (Fin m) →₀ R) ≃ₗ[R] (Finset (Fin m) →₀ R), KeepsSize A ∧
        ∀ x, lowering b (A x) = A (lowering ((sᶜ : Set (Fin m)).indicator b) x) by
    obtain ⟨A, hA, hA'⟩ := key Tᶜ disjoint_compl_left
    exact ⟨A, hA, by simpa using hA'⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨LinearEquiv.refl R _, fun i x hx => ⟨hx, hx⟩, fun x => by simp⟩
  | @insert r s hrs ih =>
    intro hd
    rw [Finset.disjoint_insert_left] at hd
    obtain ⟨A, hA, hA'⟩ := ih hd.2
    have hbT : ∀ t ∈ T, ((s : Set (Fin m))ᶜ).indicator b t = b t := fun t ht =>
      Set.indicator_of_mem (Finset.disjoint_right.1 hd.2 ht) b
    have himage : ((s : Set (Fin m))ᶜ).indicator b '' T = b '' T := Set.image_congr hbT
    obtain ⟨B, hB, hB'⟩ := exists_removed (b := ((s : Set (Fin m))ᶜ).indicator b) hd.1
      (by rw [himage, Set.indicator_of_mem (show r ∈ ((s : Set (Fin m))ᶜ) from hrs) b]; exact hb r)
    have e : Function.update (((s : Set (Fin m))ᶜ).indicator b) r 0 =
        ((insert r s : Finset (Fin m)) : Set (Fin m))ᶜ.indicator b := by
      funext t
      by_cases ht : t = r
      · subst ht
        simp
      · by_cases hts : t ∈ s <;> simp [ht, hts]
    refine ⟨B.trans A, fun i x hx => ?_, fun x => ?_⟩
    · exact ⟨(hA i _ (hB i x hx).1).1, (hB i _ (hA i x hx).2).2⟩
    · simp only [LinearEquiv.trans_apply]
      rw [hA', hB', e]

/-- **Koszul homology of a family in the ideal of an exact subfamily.**  If the lowering part is
exact on `T₀` and all values lie in the ideal of those on `T₀`, the cycles are spanned modulo
boundaries by homogeneous cycles that are free over the quotient by this ideal. -/
theorem exists_cycleBasis (b : Fin m → R) (T₀ : Finset (Fin m)) (h₀ : IsExactOn b T₀)
    (hmem : ∀ r, b r ∈ Ideal.span (b '' T₀)) :
    ∃ (s : ℕ) (ζ : Fin s → Finset (Fin m) →₀ R) (deg : Fin s → ℕ),
      (∀ j, InCard (deg j) (ζ j)) ∧ (∀ j, lowering b (ζ j) = 0) ∧
      (∀ x, lowering b x = 0 → ∃ (c : Fin s → R) (y : Finset (Fin m) →₀ R),
        x = ∑ j, c j • ζ j + lowering b y) ∧
      ∀ (c : Fin s → R) y, ∑ j, c j • ζ j = lowering b y → ∀ j, c j ∈ Ideal.span (b '' T₀) := by
  classical
  obtain ⟨A, hA, hA'⟩ := exists_removed_all hmem
  set b' := (T₀ : Set (Fin m)).indicator b with hb'
  have hzero : ∀ r ∉ T₀, b' r = 0 := fun r hr => Set.indicator_of_notMem hr b
  have hexact : IsExactOn b' T₀ := fun x hx hx0 hlx => by
    have same : ∀ y : Finset (Fin m) →₀ R, (∀ S, ¬ S ⊆ T₀ → y S = 0) →
        lowering b' y = lowering b y := fun y hy => by
      ext S
      rw [lowering_apply, lowering_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t ∈ T₀
      · rw [hb', Set.indicator_of_mem (by exact ht) b]
      · rw [hy _ fun h => ht (h (Finset.mem_insert_self t S)), mul_zero, mul_zero, mul_zero]
    obtain ⟨y, hy, hy'⟩ := h₀ x hx hx0 (by rw [← same x hx]; exact hlx)
    exact ⟨y, hy, by rw [same y hy]; exact hy'⟩
  let e := Fintype.equivFin {U : Finset (Fin m) // Disjoint U T₀}
  let U := fun j => (e.symm j).1
  have hU : ∀ j, Disjoint (U j) T₀ := fun j => (e.symm j).2
  have hinj : Function.Injective U := fun i j h => e.symm.injective (Subtype.ext h)
  have hcyc : ∀ j, lowering b' (Finsupp.single (U j) 1) = 0 := fun j => by
    ext S
    rw [lowering_apply, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h : insert t S = U j
    · rw [hzero t (Finset.disjoint_left.1 (hU j) (h ▸ Finset.mem_insert_self t S)), zero_mul]
    · rw [Finsupp.single_apply, if_neg (Ne.symm h), mul_zero, mul_zero]
  have hval : ∀ (c : Fin _ → R) j, (∑ i, c i • Finsupp.single (U i) (1 : R)) (U j) = c j :=
    fun c j => by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j (fun i _ hi => by
        rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg (hinj.ne hi), smul_zero])
        fun h => absurd (Finset.mem_univ j) h]
      simp
  have hsum : ∀ c : Fin _ → R, A (∑ i, c i • Finsupp.single (U i) (1 : R)) =
      ∑ i, c i • A (Finsupp.single (U i) 1) := fun c => by simp only [map_sum, map_smul]
  refine ⟨_, fun j => A (Finsupp.single (U j) 1), fun j => (U j).card, fun j S hS => ?_,
    fun j => by rw [hA', hcyc, map_zero], fun x hx => ?_, fun c y h j => ?_⟩
  · exact (hA _ _ fun S' hS' => by
      rw [Finsupp.single_apply, if_neg fun e => hS' (congrArg Finset.card e.symm)]).1 S hS
  · have hx' : lowering b' (A.symm x) = 0 := by
      refine A.injective ?_
      rw [← hA', A.apply_symm_apply, hx, map_zero]
    let c := fun j => A.symm x (U j)
    obtain ⟨y, -, hy⟩ := exists_lowering_eq_of_forall_zero hexact (s := T₀ᶜ)
      (fun r hr => ⟨Finset.mem_compl.1 hr, hzero r (Finset.mem_compl.1 hr)⟩)
      (x := A.symm x - ∑ j, c j • Finsupp.single (U j) 1) (fun S hS => absurd (by simp) hS)
      (by simp only [map_sub, map_sum, map_smul, hx', hcyc, smul_zero, Finset.sum_const_zero,
        sub_zero]) fun V hV => by
        have hd : Disjoint V T₀ := Finset.disjoint_left.2 fun t ht => Finset.mem_compl.1 (hV ht)
        obtain ⟨j, rfl⟩ : ∃ j, U j = V := ⟨e ⟨V, hd⟩, by simp [U]⟩
        rw [Finsupp.sub_apply, hval, sub_self]
        exact zero_mem _
    exact ⟨c, A y, by rw [← hsum, hA', hy, map_sub, A.apply_symm_apply, add_sub_cancel]⟩
  · obtain ⟨y, rfl⟩ := A.surjective y
    rw [← hsum, hA', A.injective.eq_iff] at h
    have hj := hval c j
    rw [h, lowering_apply] at hj
    rw [← hj]
    refine sum_mem fun t _ => Ideal.mul_mem_right _ _ ?_
    by_cases ht : t ∈ T₀
    · rw [hb', Set.indicator_of_mem (by exact ht) b]
      exact Ideal.subset_span ⟨t, ht, rfl⟩
    · rw [hzero t ht]
      exact zero_mem _

end Koszul

end FoamCat

end
