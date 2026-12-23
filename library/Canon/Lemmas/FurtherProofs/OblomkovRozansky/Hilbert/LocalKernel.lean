/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechLevels
import Canon.Lemmas.OblomkovRozansky.WeightedCechCover

/-!
# Čech complexes that are exact chart by chart

If every cycle of a differential module becomes a boundary after multiplication by a power of each
member of a cover, then the Čech complex of the cover is exact.  So a surjection of modules with
weights whose kernel has this property is bijective on the Čech homology.

## Main results

* `LocalizedCech.exactOn_cover`: the Čech complex is exact.
* `LocalizedCech.WeightedModule.nonempty_homology_equiv_of_local`: the homologies agree.
-/

noncomputable section

open Finset MvPolynomial

namespace LocalizedCech

section Exact

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}
  [LinearOrder ι] (g : ι → R) {N : Finset ι → Type*} [∀ J, AddCommGroup (N J)]
  [∀ J, Module R (N J)] (φ : ∀ J, M →ₗ[R] N J)
  [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ J)] {d : Module.End R M}
  {I : Finset ι} (h : ∀ i ∈ I, ∀ m, d m = 0 → ∃ (k : ℕ) (y : M), d y = g i ^ k • m)
include h

omit [LinearOrder ι] in
/-- The sections over an intersection that the differential kills are boundaries. -/
theorem exists_localEnd_eq {J : Finset ι} (hJ : J ∈ cover I) {x : N J}
    (hx : localEnd g φ J d x = 0) : ∃ y : N J, localEnd g φ J d y = x := by
  classical
  obtain ⟨i, hi⟩ := hJ.1
  obtain ⟨⟨m, s⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ J, g j)) (φ J) x
  have h0 : φ J (d m) = 0 := by
    rw [← localEnd_apply g φ J d m, ← hm, Submonoid.smul_def, map_smul, hx, smul_zero]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (∏ j ∈ J, g j)) (φ J)).1 h0
  obtain ⟨k, y, hy⟩ := h i (hJ.2 hi) (t • m) (by rw [Submonoid.smul_def, map_smul]; exact ht)
  let c : Submonoid.powers (∏ j ∈ J, g j) := ⟨(∏ j ∈ J, g j) ^ k, k, rfl⟩ * t * s
  refine ⟨IsLocalizedModule.mk' (φ J) ((∏ j ∈ J.erase i, g j) ^ k • y) c,
    IsLocalizedModule.smul_injective (φ J) c ?_⟩
  show c • _ = c • x
  rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, IsLocalizedModule.mk'_cancel',
    localEnd_apply, map_smul, hy, smul_smul, ← mul_pow, Finset.prod_erase_mul J g hi, map_smul,
    Submonoid.smul_def, map_smul, ← hm, Submonoid.smul_def, Submonoid.smul_def, smul_smul,
    smul_smul]
  simp [c, mul_assoc]

/-- **The Čech complex is exact** if it is so chart by chart. -/
theorem exactOn_cover (hd : d * d = 0) : ExactOn g φ d (cover I) := by
  have key : ∀ k : ℕ, ExactOn g φ d {J | J ∈ cover I ∧ J.card < k} := fun k => by
    induction k with
    | zero =>
      convert exactOn_empty g φ d
      ext J
      simp
    | succ k ih =>
      have heq : {J | J ∈ cover I ∧ J.card < k + 1} =
          {J | J ∈ cover I ∧ J.card < k} ∪ {J | J ∈ cover I ∧ J.card = k} := by
        ext J
        simp only [Set.mem_union, Set.mem_ofPred_eq, ← and_or_left, Nat.lt_succ_iff_lt_or_eq]
      rw [heq]
      refine ExactOn.union g φ hd (heq ▸ ⟨fun A hA C hC K hK =>
        ⟨(ordConnected_cover I).out hA.1 hC.1 hK, (card_le_card hK.2).trans_lt hC.2⟩⟩)
        (fun A hA J hJ hAJ => ?_) ih fun x hx hcyc => ?_
      · have := card_le_card hAJ
        have := hA.2
        have := hJ.2
        omega
      have hlow : ∀ y : ∀ J, N J, (∀ J ∉ {J | J ∈ cover I ∧ J.card = k}, y J = 0) →
          ∀ J, J.card = k → differential g φ d y J = (-1 : R) ^ J.card • localEnd g φ J d (y J) :=
        fun y hy J hJ => by
          rw [differential_apply, add_eq_left]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [hy _ fun h' => ?_, map_zero, smul_zero]
          have := h'.2
          have := card_erase_add_one hi
          omega
      have hy : ∀ J, ∃ y : N J, (J ∉ {J | J ∈ cover I ∧ J.card = k} → y = 0) ∧
          (J ∈ {J | J ∈ cover I ∧ J.card = k} → localEnd g φ J d y = (-1 : R) ^ J.card • x J) :=
        fun J => by
          by_cases hJ : J ∈ {J | J ∈ cover I ∧ J.card = k}
          · obtain ⟨y, hy⟩ := exists_localEnd_eq g φ h hJ.1 (x := (-1 : R) ^ J.card • x J)
              (by rw [map_smul, ← hlow x hx J hJ.2, hcyc J hJ])
            exact ⟨y, fun h' => absurd hJ h', fun _ => hy⟩
          · exact ⟨0, fun _ => rfl, fun h' => absurd h' hJ⟩
      choose y hy₀ hy using hy
      refine ⟨y, hy₀, fun J hJ => ?_⟩
      rw [hlow y hy₀ J hJ.2, hy J hJ, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  convert key (I.card + 1)
  ext J
  exact ⟨fun hJ => ⟨hJ, Nat.lt_succ_of_le (card_le_card hJ.2)⟩, And.left⟩

end Exact

namespace WeightedModule

variable {ι : Type} [LinearOrder ι] [Fintype ι] {Γ : Type*} [CommGroup Γ] {χ : ι → Γ →* ℂˣ}
  {δ : Γ →* ℂˣ} {M M' : WeightedModule χ δ} {I : Finset ι}

/-- A module with weights that is exact chart by chart has no Čech homology. -/
theorem isAcyclicOn_of_local (hsq : M.differential * M.differential = 0)
    (h : ∀ i ∈ I, ∀ m, M.differential m = 0 →
      ∃ (k : ℕ) (y : M.carrier), M.differential y = (X i : MvPolynomial ι ℂ) ^ k • m)
    (c : Γ →* ℂˣ) : M.IsAcyclicOn I c := fun j =>
  subsingleton_of_forall_eq 0 fun a => by
    induction a using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨y, hy, hyx⟩ := exactOn_cover (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal h hsq x.1
        x.2.1.1 fun J hJ => by
          rw [← proj_apply_of_mem (R := MvPolynomial ι ℂ) (x := M.cochainDifferential x.1) hJ]
          exact congrFun x.2.2 J
      obtain ⟨z, hz, -, hzx⟩ := M.exists_graded_primitive subset_rfl x.2.1 x.2.1.1 hy hyx
      refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map.2 ⟨z, hz, funext fun J => ?_⟩)
      by_cases hJ : J ∈ cover I
      · exact (proj_apply_of_mem hJ).trans (hzx J hJ)
      · exact (proj_apply_of_notMem hJ).trans (x.2.1.1 J hJ).symm

/-- **A surjection whose kernel is exact chart by chart is bijective on the homology.** -/
theorem nonempty_homology_equiv_of_local {f : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier}
    (hsurj : Function.Surjective f) (haction : ∀ s m, M'.action s (f m) = f (M.action s m))
    (hd : ∀ m, f (M.differential m) = M'.differential (f m))
    (hsq : M.differential * M.differential = 0)
    (h : ∀ i ∈ I, ∀ m, f m = 0 → M.differential m = 0 → ∃ (k : ℕ) (y : M.carrier),
      f y = 0 ∧ M.differential y = (X i : MvPolynomial ι ℂ) ^ k • m) (c : Γ →* ℂˣ) :
    Nonempty (M.Homology I c ≃ₗ[ℂ] M'.Homology I c) := by
  let K := M.subModule (LinearMap.ker f)
    (fun s m hm => LinearMap.mem_ker.2 (by rw [← haction, LinearMap.mem_ker.1 hm, map_zero]))
    fun m hm => LinearMap.mem_ker.2 (by rw [hd, LinearMap.mem_ker.1 hm, map_zero])
  have hK : K.differential * K.differential = 0 :=
    LinearMap.ext fun m => Subtype.ext (LinearMap.congr_fun hsq m.1)
  refine nonempty_homology_equiv_of_sub_acyclic (A := K) hsq (f := (LinearMap.ker f).subtype)
    (fun s m => (one_smul ℂ _).symm) Subtype.val_injective (fun _ => rfl) haction hsurj hd
    (LinearMap.ker f).range_subtype.symm c (isAcyclicOn_of_local hK (fun i hi m hm => ?_) c)
  obtain ⟨k, y, hy, hym⟩ := h i hi m.1 m.2 (congrArg Subtype.val hm)
  exact ⟨k, ⟨y, hy⟩, Subtype.ext hym⟩

end WeightedModule

end LocalizedCech
