import Canon.Lemmas.AlgebraicSet.PlaceDegree
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan

/-!
# Curves of genus zero are rational

In genus zero every divisor of degree zero is principal, so there is a function with one simple
zero and one simple pole. The degree of the field over the field that a function generates is the
number of its poles, so this function generates the field.

## Main results

* `FurtherNotions.StableMap.exists_principal_eq`: divisors of degree zero are principal in genus zero.
* `FurtherNotions.StableMap.nonempty_algEquiv_ratFunc`: a field of genus zero is one of rational
  functions.
-/

open AlgebraicSet Module IntermediateField CurveField

namespace FurtherNotions.StableMap

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- **In genus zero every divisor of degree zero is principal.** -/
theorem exists_principal_eq (hg : genus k K = 0) {D : Place k K →₀ ℤ} (hD : degree D = 0) :
    ∃ f : K, f ≠ 0 ∧ principal f = D := by
  have hneg : degree (-D) = 0 := by
    rw [← zero_sub, degree_sub, hD, sub_zero, degree, Finsupp.sum_zero_index]
  have hchi := chi_divisorLattice (-D)
  rw [hneg, chi, hg] at hchi
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := H0 (divisorLattice (-D))) fun h => by
      rw [h, finrank_bot] at hchi
      omega
  have hord (x : Place k K) : D x ≤ ord x f := by
    simpa using (mem_H0.1 hf x).resolve_left hf0
  refine ⟨f, hf0, Finsupp.ext fun x => (hord x).antisymm' ?_⟩
  by_contra! hx
  have h1 : degree (-D - Finsupp.single x 1) < 0 := by
    rw [degree_sub, hneg, degree, Finsupp.sum_single_index rfl]
    norm_num
  refine hf0 ((Submodule.eq_bot_iff _).1 (H0_divisorLattice_eq_bot h1) f
    (mem_H0.2 fun y => Or.inr ?_))
  rcases eq_or_ne y x with rfl | hy
  · rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same]
    omega
  · simpa [Finsupp.single_eq_of_ne hy] using hord y

/-- In genus zero there is a function with a simple zero and a simple pole at given places. -/
theorem exists_principal_eq_sub (hg : genus k K = 0) (p q : Place k K) :
    ∃ f : K, f ≠ 0 ∧ principal f = Finsupp.single q 1 - Finsupp.single p 1 :=
  exists_principal_eq hg <| by
    rw [degree_sub, degree, degree, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      sub_self]

variable [CharZero k]

/-- A function with one simple zero and one simple pole generates the field. -/
theorem adjoin_eq_top {p q : Place k K} (hpq : p ≠ q) {f : K}
    (hf : principal f = Finsupp.single q 1 - Finsupp.single p 1) :
    Transcendental k f ∧ k⟮f⟯ = ⊤ := by
  have hord (x : Place k K) : ord x f = Finsupp.single q 1 x - Finsupp.single p 1 x :=
    DFunLike.congr_fun hf x
  have hp : ord p f = -1 := by
    rw [hord, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, zero_sub]
  have ht := exists_eq_algebraMap_of_forall_mem.transcendental_of_forall_ne (k := k) (f := f)
    fun c h => by simp [h] at hp
  have hmem (x : Place k K) : f ∉ x.ring ↔ x = p := by
    rw [mem_ring_iff x fun h => by simp [h] at hp, hord]
    rcases eq_or_ne x p with rfl | hx
    · simp [Finsupp.single_eq_of_ne hpq]
    · rw [Finsupp.single_eq_of_ne hx, sub_zero]
      simpa [hx] using Finsupp.single_nonneg.2 zero_le_one x
  obtain ⟨s, hs, hsum⟩ := Place.exists_sum_poleOrder_eq_finrank IsCurveField.trdeg_eq_one.le ht
  have hsp : s = {p} := by
    ext x
    rw [hs, hmem, Finset.mem_singleton]
  have h1 : p.poleOrder f = 1 := by
    rw [(p.poleOrder_of_notMem ((hmem p).2 rfl)).1]
    exact neg_eq_iff_eq_neg.2 hp
  rw [hsp, Finset.sum_singleton, h1] at hsum
  exact ⟨ht, finrank_eq_one_iff_eq_top.1 (by exact_mod_cast hsum.symm)⟩

/-- **The function field of a curve of genus zero is a field of rational functions.** -/
theorem nonempty_algEquiv_ratFunc (h : genus k K = 0) : Nonempty (K ≃ₐ[k] RatFunc k) := by
  have := infinite_place (k := k) (K := K)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (Place k K)
  obtain ⟨f, -, hf⟩ := exists_principal_eq_sub h p q
  obtain ⟨ht, htop⟩ := adjoin_eq_top hpq hf
  exact ⟨((RatFunc.algEquivOfTranscendental f ht).trans
    ((equivOfEq htop).trans topEquiv)).symm⟩

end FurtherNotions.StableMap
