/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Division
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Halves
import Mathlib.GroupTheory.CosetCover

/-!
# Reduced divisors and sums over simple zeros

Every divisor class of large degree contains a divisor without multiple points that avoids a given
finite set.  As the classes of degree zero are divisible, a function of places whose sum over the
zeros of every function with simple zeros vanishes is zero.

## Main definitions

* `CurveField.IsReducedMember`: a finite set of places as a divisor in a class.

## Main statements

* `CurveField.finite_setOf_ord_sub`: a function takes all but finitely many values simply.
* `CurveField.exists_reduced_member`: the general member of a large class is reduced.
* `CurveField.eq_zero_of_forall_sum_eq_zero`: a function of places whose sum over simple zeros
  vanishes is zero.
-/

open AlgebraicSet KaehlerDifferential Module
open CurveField.Descent (mem_H0_divisorLattice finrank_H0_of_lt_degree)

namespace CurveField

section General

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An element has at most one value at a place. -/
theorem eq_of_ord_sub_pos (x : Place k K) {h : K} {c c' : k} (hc : 0 < ord x (h - algebraMap k K c))
    (hc' : 0 < ord x (h - algebraMap k K c')) : c = c' := by
  by_contra hne
  have e : (h - algebraMap k K c) + -(h - algebraMap k K c') = algebraMap k K (c' - c) := by
    rw [map_sub]
    ring
  have h0 : algebraMap k K (c' - c) ≠ 0 :=
    (map_ne_zero (algebraMap k K)).2 (sub_ne_zero.2 (Ne.symm hne))
  have := le_ord_add x (e ▸ h0)
  rw [e, ord_algebraMap, ord_neg] at this
  omega

/-- The points of `E`, counted once, are a divisor in the class of `D`. -/
def IsReducedMember (E : Finset (Place k K)) (D : Place k K →₀ ℤ) : Prop :=
  ∃ f : K, f ≠ 0 ∧ ∀ x, (x ∈ E → ord x f + D x = 1) ∧ (x ∉ E → ord x f + D x = 0)

/-- Disjoint reduced divisors add. -/
theorem IsReducedMember.union [DecidableEq (Place k K)] {E E' : Finset (Place k K)}
    {D D' : Place k K →₀ ℤ} (h : IsReducedMember E D) (h' : IsReducedMember E' D')
    (hE : Disjoint E E') : IsReducedMember (E ∪ E') (D + D') := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f', hf', h'⟩ := h'
  refine ⟨f * f', mul_ne_zero hf hf', fun x => ?_⟩
  have h₁ := h x
  have h₂ := h' x
  rw [ord_mul x hf hf', Finset.mem_union, Finsupp.add_apply, not_or]
  refine ⟨?_, fun hx => ?_⟩
  · rintro (hx | hx)
    · have := h₁.1 hx
      have := h₂.2 (Finset.disjoint_left.1 hE hx)
      omega
    · have := h₁.2 (Finset.disjoint_right.1 hE hx)
      have := h₂.1 hx
      omega
  · have := h₁.2 hx.1
    have := h₂.2 hx.2
    omega

variable [IsAlgClosed k] [IsCurveField k K] [CharZero k]

/-- A double value of a function is at a zero of its differential. -/
theorem formOrder_D_pos {x : Place k K} {h : K} (hh : D k K h ≠ 0) {c : k}
    (hc : 1 < ord x (h - algebraMap k K c)) : 0 < formOrder x (D k K h) := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  set f := h - algebraMap k K c
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, ord_zero] at hc; omega
  have hDf : D k K h = D k K f := by rw [map_sub, Derivation.map_algebraMap, sub_zero]
  have hu : f * π⁻¹ ^ 2 ∈ x.ring := mem_ring_of_ord_nonneg x (by
    rw [ord_mul x hf0 (pow_ne_zero 2 (inv_ne_zero hπ0)), ord_pow, ord_inv, hπ]
    push_cast
    omega)
  have e : f = π * (π * (f * π⁻¹ ^ 2)) := by field_simp
  have h₁ : π⁻¹ • D k K h ∈ regularForms x := by
    rw [hDf, e, Derivation.leibniz, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hπ0, one_smul]
    refine add_mem (D_mem_regularForms (mul_mem (mem_ring_of_ord_nonneg x (by omega)) hu)) ?_
    refine smul_mem_regularForms ?_ (D_mem_regularForms (mem_ring_of_ord_nonneg x (by omega)))
    rwa [← mul_assoc, inv_mul_cancel₀ hπ0, one_mul]
  rw [smul_mem_regularForms_iff x hh, mem_ordGE, ord_inv, hπ] at h₁
  have := h₁.resolve_left (inv_ne_zero hπ0)
  omega

/-- **A function takes all but finitely many values simply, and outside a finite set.** -/
theorem finite_setOf_ord_sub {h : K} (hh : Transcendental k h) (S : Finset (Place k K)) :
    {c : k | ∃ x, 0 < ord x (h - algebraMap k K c) ∧
      (x ∈ S ∨ 1 < ord x (h - algebraMap k K c))}.Finite := by
  have hD : D k K h ≠ 0 := fun h0 => by
    have h₁ := span_D_eq_top hh
    obtain ⟨x, -⟩ := exists_notMem_ring hh
    obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
    rw [h0, Submodule.span_zero_singleton] at h₁
    exact D_ne_zero_of_ord_eq_one x hπ ((Submodule.mem_bot K).1 (h₁ ▸ Submodule.mem_top))
  classical
  refine ((S ∪ (finite_setOf_formOrder_ne_zero (D k K h)).toFinset).finite_toSet.biUnion
    (t := fun x => {c : k | 0 < ord x (h - algebraMap k K c)}) fun x _ =>
      Set.Subsingleton.finite fun c hc c' hc' => eq_of_ord_sub_pos x hc hc').subset ?_
  rintro c ⟨x, hx, h₁⟩
  refine Set.mem_biUnion ?_ hx
  rw [Finset.mem_coe, Finset.mem_union, Set.Finite.mem_toFinset]
  exact h₁.imp id fun h₂ => (formOrder_D_pos hD h₂).ne'

/-- **The general member of a large divisor class is reduced.** -/
theorem exists_reduced_member {D : Place k K →₀ ℤ} (hD : 2 * (genus k K : ℤ) < degree D)
    (S : Finset (Place k K)) :
    ∃ f : K, f ≠ 0 ∧ ∀ x, 0 ≤ ord x f + D x ∧ ord x f + D x ≤ 1 ∧ (x ∈ S → ord x f + D x = 0) := by
  classical
  have hsub : ∀ x : Place k K, degree (D - Finsupp.single x 1) = degree D - 1 := fun x => by
    rw [degree_sub]
    congr 1
    exact Finsupp.sum_single_index rfl
  have hdim := finrank_H0_of_lt_degree (D := D) (by omega)
  have := Module.nontrivial_of_finrank_pos (R := k) (M := H0 (divisorLattice D)) (by omega)
  obtain ⟨⟨g, hg⟩, hne⟩ := exists_ne (0 : H0 (divisorLattice D))
  have hg0 : g ≠ 0 := fun h => hne (Subtype.ext h)
  have hgD := (mem_H0_divisorLattice.1 hg).resolve_left hg0
  let Z := (D + principal (k := k) g).support
  have hZ : ∀ x, x ∉ Z → ord x g + D x = 0 := fun x hx => by
    have := Finsupp.notMem_support_iff.1 hx
    rw [Finsupp.add_apply, principal_apply] at this
    omega
  have hZ' : ∀ x ∈ Z, ord x g + D x ≠ 0 := fun x hx h => Finsupp.mem_support_iff.1 hx (by
    rw [Finsupp.add_apply, principal_apply]
    omega)
  -- a section without zeros in `Z`
  let p : Z → Submodule k (H0 (divisorLattice D)) := fun x =>
    (H0 (divisorLattice (D - Finsupp.single x.1 1))).comap (Submodule.subtype _)
  have hp : ∀ x, p x ≠ ⊤ := fun x htop => by
    have := (isLatticeFamily_divisorLattice (D - Finsupp.single x.1 1)).isFiniteFamily.1
    have h₁ := Submodule.finrank_mono (Submodule.comap_subtype_eq_top.1 htop)
    have h₂ := finrank_H0_of_lt_degree (D := D - Finsupp.single x.1 1) (by rw [hsub]; omega)
    rw [hsub] at h₂
    omega
  obtain ⟨⟨f, hf⟩, hfp⟩ : ∃ f, ∀ x, f ∉ p x := by
    by_contra! h
    obtain ⟨x, hx⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p)
      (Set.eq_univ_of_forall fun f => Set.mem_iUnion.2 (h f))
    exact hp x hx
  have hfZ : ∀ x ∈ Z, f ≠ 0 ∧ ord x f + D x = 0 := fun x hx => by
    have h₁ : f ∉ H0 (divisorLattice (D - Finsupp.single x 1)) := hfp ⟨x, hx⟩
    rw [mem_H0_divisorLattice, not_or, not_forall] at h₁
    obtain ⟨hf0, y, hy⟩ := h₁
    have h₂ := (mem_H0_divisorLattice.1 hf).resolve_left hf0 y
    rw [Finsupp.sub_apply] at hy
    rcases eq_or_ne y x with rfl | hyx
    · rw [Finsupp.single_eq_same] at hy
      exact ⟨hf0, by omega⟩
    · rw [Finsupp.single_eq_of_ne hyx] at hy
      omega
  obtain ⟨z, hz⟩ : Z.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
    intro h0
    have h₁ : degree (D + principal (k := k) g) = degree D + degree (principal (k := k) g) :=
      Finsupp.sum_add_index (fun _ _ => rfl) fun _ _ _ _ => rfl
    rw [h0, degree_principal] at h₁
    change (0 : ℤ) = _ at h₁
    omega
  have hf0 := (hfZ z hz).1
  have hfg : ∀ c : k, f / g ≠ algebraMap k K c := fun c hc => by
    have hc0 : algebraMap k K c ≠ 0 := hc ▸ div_ne_zero hf0 hg0
    have h₁ := ord_mul z hc0 hg0
    rw [← hc, div_mul_cancel₀ f hg0, hc, ord_algebraMap] at h₁
    have := (hfZ z hz).2
    have := hZ' z hz
    omega
  have hh := exists_eq_algebraMap_of_forall_mem.transcendental_of_forall_ne hfg
  obtain ⟨c, hc⟩ :=
    ((finite_setOf_ord_sub hh S).union (Set.finite_singleton 0)).infinite_compl.nonempty
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hc
  obtain ⟨hc, hc0⟩ := hc
  have hu0 : f / g - algebraMap k K c ≠ 0 := sub_ne_zero.2 (hfg c)
  refine ⟨g * (f / g - algebraMap k K c), mul_ne_zero hg0 hu0, fun x => ?_⟩
  have hcK : algebraMap k K c ≠ 0 := (map_ne_zero (algebraMap k K)).2 hc0
  have hu : g * (f / g - algebraMap k K c) = f + -(algebraMap k K c * g) := by
    field_simp
    ring
  by_cases hx : x ∈ Z
  · have h₁ := (hfZ x hx).2
    have h₂ := hZ' x hx
    have h₃ := hgD x
    rw [hu, (ord_add_eq_of_lt x hf0 (neg_ne_zero.2 (mul_ne_zero hcK hg0)) (by
      rw [ord_neg, ord_mul x hcK hg0, ord_algebraMap]
      omega)).2]
    omega
  · have h₁ := hZ x hx
    have h₂ : g * (f / g - algebraMap k K c) ∈ H0 (divisorLattice D) := by
      rw [hu, ← Algebra.smul_def]
      exact add_mem hf (neg_mem (Submodule.smul_mem _ c hg))
    have h₃ := (mem_H0_divisorLattice.1 h₂).resolve_left (mul_ne_zero hg0 hu0) x
    rw [ord_mul x hg0 hu0] at h₃ ⊢
    refine ⟨h₃, ?_, fun hxS => ?_⟩
    · by_contra h
      exact hc ⟨x, by omega, Or.inr (by omega)⟩
    · by_contra h
      exact hc ⟨x, by omega, Or.inl hxS⟩

/-- Large classes have reduced members that avoid a finite set. -/
theorem exists_isReducedMember {D : Place k K →₀ ℤ} (hD : 2 * (genus k K : ℤ) < degree D)
    (S : Finset (Place k K)) : ∃ E, Disjoint E S ∧ IsReducedMember E D := by
  obtain ⟨f, hf, h⟩ := exists_reduced_member hD S
  refine ⟨(D + principal (k := k) f).support, Finset.disjoint_left.2 fun x hx hxS => ?_, f, hf,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [Finsupp.mem_support_iff, Finsupp.add_apply, principal_apply] at hx
    have := (h x).2.2 hxS
    omega
  · rw [Finsupp.mem_support_iff, Finsupp.add_apply, principal_apply] at hx
    have := h x
    omega
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, principal_apply] at hx
    omega

omit [CharZero k] in
/-- Only the class matters. -/
theorem IsReducedMember.of_eq {E : Finset (Place k K)} {D D' : Place k K →₀ ℤ}
    (h : IsReducedMember E D) (hD : (D : DivisorClass k K) = D') : IsReducedMember E D' := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, hgD⟩ := QuotientAddGroup.eq.1 hD
  refine ⟨f * g⁻¹, mul_ne_zero hf (inv_ne_zero hg), fun x => ?_⟩
  have h₁ := h x
  have h₂ := DFunLike.congr_fun hgD x
  rw [principal_apply, Finsupp.add_apply, Finsupp.neg_apply] at h₂
  rw [ord_mul x hf (inv_ne_zero hg), ord_inv]
  exact ⟨fun hx => by have := h₁.1 hx; omega, fun hx => by have := h₁.2 hx; omega⟩

end General

/-- **A function of places whose sum over simple zeros vanishes is zero.** -/
theorem eq_zero_of_forall_sum_eq_zero {F : Type} [Field F] [Algebra ℂ F] [IsCurveField ℂ F]
    (x : Place ℂ F) (n : Place ℂ F → ℤ)
    (hn : ∀ f : F, f ≠ 0 → (∀ y, y ≠ x → 0 ≤ ord y f ∧ ord y f ≤ 1) →
      ∑ᶠ y ∈ {y | y ≠ x ∧ ord y f = 1}, n y = 0) {y : Place ℂ F} (hy : y ≠ x) : n y = 0 := by
  classical
  have hsingle : ∀ (z : Place ℂ F) (a : ℤ), degree (Finsupp.single z a) = a := fun z a =>
    Finsupp.sum_single_index rfl
  -- members of the multiples of `x`
  have hx : ∀ (m : ℤ) (E : Finset (Place ℂ F)), x ∉ E → IsReducedMember E (Finsupp.single x m) →
      ∑ y ∈ E, n y = 0 := by
    rintro m E hxE ⟨f, hf, h⟩
    have h' : ∀ y, y ≠ x → (y ∈ E → ord y f = 1) ∧ (y ∉ E → ord y f = 0) := fun y hyx => by
      have := h y
      rwa [Finsupp.single_eq_of_ne hyx, add_zero] at this
    have e : {y | y ≠ x ∧ ord y f = 1} = (E : Set (Place ℂ F)) := Set.ext fun y => by
      refine ⟨fun ⟨h₁, h₂⟩ => by_contra fun h₃ => ?_, fun h₁ => ?_⟩
      · have := (h' y h₁).2 h₃
        omega
      · have h₂ : y ≠ x := fun h => hxE (h ▸ h₁)
        exact ⟨h₂, (h' y h₂).1 h₁⟩
    have h₁ := hn f hf fun y hyx => by
      have := h' y hyx
      by_cases hyE : y ∈ E
      · have := this.1 hyE
        omega
      · have := this.2 hyE
        omega
    rwa [e, finsum_mem_coe_finset] at h₁
  -- the sum only depends on the class
  have hclass : ∀ (D : Place ℂ F →₀ ℤ) (E E' : Finset (Place ℂ F)), x ∉ E → x ∉ E' →
      IsReducedMember E D → IsReducedMember E' D → ∑ y ∈ E, n y = ∑ y ∈ E', n y := by
    intro D E E' hE hE' h h'
    obtain ⟨G, hG, hGm⟩ := exists_isReducedMember
      (D := Finsupp.single x (degree D + 2 * genus ℂ F + 1) - D)
      (by rw [degree_sub, hsingle]; omega) (insert x (E ∪ E'))
    rw [Finset.disjoint_insert_right, Finset.disjoint_union_right] at hG
    have key : ∀ E₁, x ∉ E₁ → Disjoint G E₁ → IsReducedMember E₁ D →
        ∑ y ∈ E₁, n y + ∑ y ∈ G, n y = 0 := fun E₁ h₁ h₂ h₃ => by
      rw [← Finset.sum_union h₂.symm]
      refine hx (degree D + 2 * genus ℂ F + 1) _ (by simp [h₁, hG.1]) ?_
      have := h₃.union hGm h₂.symm
      rwa [add_sub_cancel] at this
    have h₁ := key E hE hG.2.1 h
    have h₂ := key E' hE' hG.2.2 h'
    omega
  have hdvd : ∀ N : ℕ, N ≠ 0 → (N : ℤ) ∣ n y := by
    intro N hN
    obtain ⟨c, hc⟩ := Complex.exists_nsmul_eq hN (D := Finsupp.single y 1 - Finsupp.single x 1)
      (d := 0) (by rw [degree_sub, hsingle, hsingle, sub_self, mul_zero])
    obtain ⟨C, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [← QuotientAddGroup.mk_nsmul] at hc
    have hC : degree C = 0 := by
      obtain ⟨g, -, hg⟩ := QuotientAddGroup.eq.1 hc
      have h₁ := congrArg degree hg
      rw [degree_principal, neg_add_eq_sub, degree_sub, degree_sub, hsingle, hsingle,
        Complex.degree_nsmul] at h₁
      have h₂ : (N : ℤ) * degree C = 0 := by omega
      exact (mul_eq_zero.1 h₂).resolve_left (Nat.cast_ne_zero.2 hN)
    let m : ℤ := 2 * genus ℂ F + 2
    let D := C + Finsupp.single x m
    have hD : 2 * (genus ℂ F : ℤ) < degree D := by
      have : degree D = degree C + degree (Finsupp.single x m) :=
        Finsupp.sum_add_index (fun _ _ => rfl) fun _ _ _ _ => rfl
      rw [this, hC, hsingle]
      omega
    obtain ⟨E₁, hE₁, hm₁⟩ := exists_isReducedMember hD {x}
    rw [Finset.disjoint_singleton_right] at hE₁
    have hmul : ∀ j : ℕ, ∃ E, x ∉ E ∧ IsReducedMember E (j • D) ∧
        ∑ z ∈ E, n z = j * ∑ z ∈ E₁, n z := by
      intro j
      induction j with
      | zero => exact ⟨∅, by simp, ⟨1, one_ne_zero, by simp⟩, by simp⟩
      | succ j ih =>
        obtain ⟨E, hE, hm, hs⟩ := ih
        obtain ⟨E', hE', hm'⟩ := exists_isReducedMember hD (insert x E)
        rw [Finset.disjoint_insert_right] at hE'
        refine ⟨E ∪ E', by simp [hE, hE'.1], succ_nsmul D j ▸ hm.union hm' hE'.2.symm, ?_⟩
        rw [Finset.sum_union hE'.2.symm, hs, hclass D E' E₁ hE'.1 hE₁ hm' hm₁]
        push_cast
        ring
    obtain ⟨E, hE, hm, hs⟩ := hmul N
    have hNm : m ≤ N * m := le_mul_of_one_le_left (by omega) (by omega)
    obtain ⟨G, hG, hGm⟩ := exists_isReducedMember (D := Finsupp.single x (N * m - 1))
      (by rw [hsingle]; omega) {x, y}
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right] at hG
    have hyG : IsReducedMember ({y} ∪ G) (Finsupp.single y 1 + Finsupp.single x (N * m - 1)) :=
      IsReducedMember.union ⟨1, one_ne_zero, fun z => by simp [Finsupp.single_apply, eq_comm]⟩ hGm
        (Finset.disjoint_singleton_left.2 hG.2)
    refine ⟨∑ z ∈ E₁, n z, ?_⟩
    rw [← hs, hclass _ E ({y} ∪ G) hE (by simp [hG.1, hy.symm]) (hm.of_eq ?_) hyG,
      Finset.sum_union (Finset.disjoint_singleton_left.2 hG.2), Finset.sum_singleton,
      hx _ G hG.1 hGm, add_zero]
    rw [nsmul_add, QuotientAddGroup.mk_add, hc, ← QuotientAddGroup.mk_add]
    congr 1
    rw [sub_add, sub_eq_add_neg, neg_sub, Finsupp.smul_single, ← Finsupp.single_sub, nsmul_eq_mul]
  have h := hdvd ((n y).natAbs + 1) (by omega)
  exact Int.eq_zero_of_abs_lt_dvd h (by rw [Int.abs_eq_natAbs]; omega)

end CurveField
