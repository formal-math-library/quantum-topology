/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# A divisor without cohomology

On a curve there is a divisor `D` away from a place `x` such that every function is in one way the
sum of a function which is regular at `x` and one whose poles away from `x` are bounded by `D`.

## Main results

* `CurveField.exists_divisor_existsUnique`: the divisor.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The family of a larger divisor. -/
theorem divisorLattice_mono {D D' : Place k K →₀ ℤ} {y : Place k K} (h : D y ≤ D' y) :
    divisorLattice D y ≤ divisorLattice D' y := fun f hf => by
  rw [divisorLattice, mem_ordGE] at hf ⊢
  exact hf.imp id fun hf => by omega

/-- There are divisors away from a place without first cohomology. -/
theorem exists_adeles_le_principalPart (x : Place k K) : ∃ D : Place k K →₀ ℤ, D x = 0 ∧
    adeles (regular : Place k K → Submodule k K) ≤ principalPart (divisorLattice D) := by
  obtain ⟨-, hfin⟩ := isFiniteFamily_regular (k := k) (K := K)
  let b := Module.finBasis k (H1 (regular : Place k K → Submodule k K))
  choose a ha using fun i => Submodule.Quotient.mk_surjective _ (b i)
  let a' (i) (y : Place k K) : K := (a i).1 y - (a i).1 x
  have ha' (i) : {y | a' i y ∉ regular y}.Finite :=
    ((mem_adeles.1 (a i).2).union (finite_setOf_notMem (k := k) ((a i).1 x))).subset fun y hy => by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hy (sub_mem h.1 h.2)
  have hpos (i) (y : Place k K) (h : 0 < -ord y (a' i y)) : a' i y ∉ regular y :=
    notMem_ring_of_ord_neg y (by omega)
  let D : Place k K →₀ ℤ := Finsupp.ofSupportFinite (fun y => ∑ i, max 0 (-ord y (a' i y)))
    ((Set.finite_iUnion ha').subset fun y hy => by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      exact Set.mem_iUnion.2 ⟨i, hpos i y (by omega)⟩)
  have hD (y) : D y = ∑ i, max 0 (-ord y (a' i y)) := rfl
  refine ⟨D, ?_, ?_⟩
  · rw [hD]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show a' i x = 0 from sub_self _, ord_zero, neg_zero, max_self]
  let N := (principalPart (divisorLattice D)).comap
    (adeles (regular : Place k K → Submodule k K)).subtype
  suffices hN : N = ⊤ from fun c hc => by
    have h : (⟨c, hc⟩ : adeles (regular : Place k K → Submodule k K)) ∈ N := by
      rw [hN]
      exact Submodule.mem_top
    exact h
  let N₀ := (principalPart (regular : Place k K → Submodule k K)).comap (adeles regular).subtype
  have hN₀ : N₀ ≤ N := Submodule.comap_mono (sup_le_sup_right (fun c hc =>
    mem_boundedAdeles.2 fun y => ?_) _)
  · have hmap : N.map N₀.mkQ = ⊤ := by
      rw [← top_le_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨a i, Submodule.mem_sup.2 ⟨a' i, mem_boundedAdeles.2 fun y => ?_, _,
        ⟨(a i).1 x, rfl⟩, funext fun y => sub_add_cancel _ _⟩, ha i⟩
      rw [divisorLattice, mem_ordGE, hD]
      refine Or.inr (neg_le.1 ((le_max_right 0 _).trans ?_))
      exact Finset.single_le_sum (f := fun i => max 0 (-ord y (a' i y)))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ i)
    rw [← sup_eq_right.2 hN₀, ← Submodule.comap_map_mkQ, hmap, Submodule.comap_top]
  · have h := mem_boundedAdeles.1 hc y
    rw [← ordGE_zero, mem_ordGE] at h
    rw [divisorLattice, mem_ordGE, hD]
    refine h.imp id fun h => le_trans (neg_nonpos.2 ?_) h
    exact Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- If a divisor without first cohomology has a section, then another one, smaller at some place,
has fewer sections and no first cohomology either. -/
theorem exists_adeles_le_principalPart_sub (x : Place k K) {D : Place k K →₀ ℤ}
    (hD : adeles (regular : Place k K → Submodule k K) ≤ principalPart (divisorLattice D)) {c : K}
    (hc0 : c ≠ 0) (hc : c ∈ H0 (divisorLattice D)) : ∃ D' : Place k K →₀ ℤ, D' x = D x ∧
      H0 (divisorLattice D') < H0 (divisorLattice D) ∧
        adeles (regular : Place k K → Submodule k K) ≤ principalPart (divisorLattice D') := by
  classical
  have := infinite_place (k := k) (K := K)
  obtain ⟨y, hy⟩ := (((finite_setOf_ord_ne_zero (k := k) c).union D.hasFiniteSupport).union
    (Set.finite_singleton x)).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not,
    Set.mem_singleton_iff, Function.notMem_support] at hy
  obtain ⟨⟨hyc, hDy⟩, hyx⟩ := hy
  let D' := D - Finsupp.single y 1
  have hD'y : D' y = -1 := by simp [D', hDy]
  have hD' (z) (hz : z ≠ y) : D' z = D z := by simp [D', hz]
  have hlat (z) (hz : z ≠ y) : divisorLattice D' z = divisorLattice D z := by
    rw [divisorLattice, hD' z hz, divisorLattice]
  refine ⟨D', hD' x (Ne.symm hyx), lt_of_le_of_ne (iInf_mono fun z => divisorLattice_mono ?_) ?_,
    fun a ha => ?_⟩
  · rcases eq_or_ne z y with rfl | hz
    · omega
    · exact (hD' z hz).le
  · intro h
    have := (mem_H0.1 (h ▸ hc) y : c ∈ divisorLattice D' y)
    rw [divisorLattice, mem_ordGE] at this
    have := this.resolve_left hc0
    omega
  · obtain ⟨b, hb, -, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hD ha)
    have hb := mem_boundedAdeles.1 hb
    have hby : b y * c⁻¹ ∈ y.ring := by
      have h := hb y
      rw [divisorLattice, hDy, neg_zero, ordGE_zero, mem_regular] at h
      exact mul_mem h ((mem_ring_iff y (inv_ne_zero hc0)).2 (by rw [ord_inv, hyc, neg_zero]))
    obtain ⟨l, hl⟩ := exists_sub_algebraMap_ord_pos y hby
    refine Submodule.mem_sup.2 ⟨b - diag k K K (l • c), mem_boundedAdeles.2 fun z => ?_,
      diag k K K (l • c + f), ⟨_, rfl⟩, by rw [map_add]; abel⟩
    rw [Pi.sub_apply, diag_apply]
    rcases eq_or_ne z y with rfl | hz
    · have h : b z - l • c = (b z * c⁻¹ - algebraMap k K l) * c := by
        rw [sub_mul, inv_mul_cancel_right₀ hc0, Algebra.smul_def]
      rw [divisorLattice, mem_ordGE, hD'y, h]
      rcases eq_or_ne (b z * c⁻¹ - algebraMap k K l) 0 with h0 | h0
      · exact Or.inl (by rw [h0, zero_mul])
      · have := hl.resolve_left (sub_ne_zero.1 h0)
        exact Or.inr (by rw [ord_mul z h0 hc0, hyc]; omega)
    · rw [hlat z hz]
      exact sub_mem (hb z) (Submodule.smul_mem _ _ (mem_H0.1 hc z))

/-- **A general divisor of degree `g - 1`**: away from `x` there is a divisor `D` such that every
function is in one way the sum of a function regular at `x` and one whose poles away from `x` are
bounded by `D`. -/
theorem exists_divisor_existsUnique (x : Place k K) : ∃ D : Place k K →₀ ℤ, D x = 0 ∧
    ∀ f : K, ∃! c : K, (∀ y, y ≠ x → c ∈ divisorLattice D y) ∧ f - c ∈ x.ring := by
  classical
  obtain ⟨D, hDx, h1, h0⟩ : ∃ D : Place k K →₀ ℤ, D x = 0 ∧
      adeles (regular : Place k K → Submodule k K) ≤ principalPart (divisorLattice D) ∧
        H0 (divisorLattice D) = ⊥ := by
    obtain ⟨D, hDx, h1⟩ := exists_adeles_le_principalPart (k := k) x
    obtain ⟨n, hn⟩ : ∃ n, n = finrank k (H0 (divisorLattice D)) := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing D with
    | _ n ih =>
      by_cases h : H0 (divisorLattice D) = ⊥
      · exact ⟨D, hDx, h1, h⟩
      obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      obtain ⟨D', hD'x, hlt, h1'⟩ := exists_adeles_le_principalPart_sub x h1 hc0 hc
      have : FiniteDimensional k (H0 (divisorLattice D)) :=
        (isLatticeFamily_divisorLattice D).isFiniteFamily.1
      exact ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) D' (hD'x.trans hDx) h1' rfl
  refine ⟨D, hDx, fun f => ?_⟩
  have hx (c : K) : c ∈ divisorLattice D x ↔ c ∈ x.ring := by
    rw [divisorLattice, hDx, neg_zero, ordGE_zero, mem_regular]
  obtain ⟨b, hb, -, ⟨c, rfl⟩, hbc⟩ := Submodule.mem_sup.1 (h1 (single_mem_adeles_regular x f))
  have hb := mem_boundedAdeles.1 hb
  have hc (y) (hy : y ≠ x) : c ∈ divisorLattice D y := by
    have h := congrFun hbc y
    rw [Pi.single_eq_of_ne hy, Pi.add_apply, diag_apply] at h
    rw [eq_neg_of_add_eq_zero_right h]
    exact neg_mem (hb y)
  have hcx : f - c ∈ x.ring := by
    have h := congrFun hbc x
    rw [Pi.single_eq_same, Pi.add_apply, diag_apply] at h
    rw [← h, add_sub_cancel_right]
    exact (hx _).1 (hb x)
  refine ⟨c, ⟨hc, hcx⟩, fun c' hc' => sub_eq_zero.1 ((Submodule.mem_bot k).1 (h0 ▸ ?_))⟩
  refine mem_H0.2 fun y => ?_
  rcases eq_or_ne y x with rfl | hy
  · rw [hx, ← sub_sub_sub_cancel_left c c' f]
    exact sub_mem hcx hc'.2
  · exact sub_mem (hc'.1 y hy) (hc y hy)

end CurveField
