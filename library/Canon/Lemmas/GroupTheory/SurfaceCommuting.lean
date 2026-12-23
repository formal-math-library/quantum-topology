/-
Commuting elements of surface groups.
-/
import Canon.Lemmas.GroupTheory.SurfaceDegree
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Lemmas.GroupTheory.TreeAction.SurfaceIndecomposable
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic.Linarith

/-!
# Commuting elements of surface groups

Let `π` present the group of a closed surface and let `H` be a subgroup of infinite index.  An
element of the kernel that is a product of commutators of elements over `H` bounds no translates
of the relator, so each homomorphism of the kernel invariant under conjugation over `H` kills it.
For `H` free abelian of rank two the commutator of lifts of a basis is not killed by the centre
coordinate of a lift to the Heisenberg group.  In genus at least two an abelian subgroup has
infinite index, as the group maps onto a free group of rank two, so two commuting elements have a
common power.

## Main results

* `SurfaceDegree.exists_zpow_mul_zpow_eq_one`: commuting elements are dependent.
* `SurfaceDegree.exists_zpow_mul_zpow_eq_one_coprod`: so also in the free product with a free
  group.

This file contains lemmas and auxiliary definitions only.
-/

open Subgroup Port.SurfaceWord
open scoped commutatorElement

universe u

namespace SurfaceDegree

/-- A map of translations of the plane lifts to functions that add like the Heisenberg group. -/
theorem exists_heisenberg {P : Type*} [Group P] [IsFreeGroup P]
    (v : P →* Multiplicative (ℤ × ℤ)) :
    ∃ k : P → ℤ, ∀ u w, k (u * w) = k u + k w + (v u).toAdd.1 * (v w).toAdd.2 := by
  let τ : ℤ × ℤ → Equiv.Perm (ℤ × ℤ × ℤ) := fun d =>
    { toFun := fun z => (z.1 + d.1, z.2.1 + d.2, z.2.2 + d.1 * z.2.1)
      invFun := fun z => (z.1 - d.1, z.2.1 - d.2, z.2.2 - d.1 * (z.2.1 - d.2))
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  let e := IsFreeGroup.toFreeGroup P
  let θ : P →* Equiv.Perm (ℤ × ℤ × ℤ) :=
    (FreeGroup.lift fun i => τ (v (e.symm (FreeGroup.of i))).toAdd).comp e.toMonoidHom
  let k : P → ℤ := fun u => (θ u (0, 0, 0)).2.2
  have key : ∀ u z, θ u z =
      (z.1 + (v u).toAdd.1, z.2.1 + (v u).toAdd.2, z.2.2 + (v u).toAdd.1 * z.2.1 + k u) := by
    intro u
    obtain ⟨w, rfl⟩ := e.symm.surjective u
    induction w using FreeGroup.induction_on with
    | C1 => intro z; simp [k]
    | of i => intro z; simp [k, θ, τ]
    | inv_of i hi =>
      intro z
      set x := e.symm (FreeGroup.of i)
      have h : ∀ z, θ x⁻¹ z = (z.1 - (v x).toAdd.1, z.2.1 - (v x).toAdd.2,
          z.2.2 - (v x).toAdd.1 * (z.2.1 - (v x).toAdd.2) - k x) := fun z => by
        apply (θ x).injective
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, hi]
        ext <;> simp
        ring
      rw [show e.symm (FreeGroup.of i)⁻¹ = x⁻¹ from map_inv e.symm _]
      have hk : k x⁻¹ = (v x).toAdd.1 * (v x).toAdd.2 - k x := by
        show (θ x⁻¹ (0, 0, 0)).2.2 = _
        rw [h]
        simp
      rw [h, hk, map_inv]
      ext <;> simp <;> ring
    | mul u w hu hw =>
      intro z
      have h : ∀ z, θ (e.symm (u * w)) z = θ (e.symm u) (θ (e.symm w) z) := fun z => by simp
      have hk : k (e.symm (u * w)) = k (e.symm w) + k (e.symm u) +
          (v (e.symm u)).toAdd.1 * (v (e.symm w)).toAdd.2 := by
        simp only [k] at hu hw ⊢
        rw [h, hu, hw]
        simp
        ring
      rw [h, hu, hw, hk]
      ext <;> simp <;> ring
  refine ⟨k, fun u w => ?_⟩
  show (θ (u * w) (0, 0, 0)).2.2 = _
  rw [map_mul, Equiv.Perm.mul_apply, key w, key u]
  simp
  ring

variable {g : ℕ} {C : Type*} [Group C] (π : FreeGroup (Fin g × Fin 2) →* C)

/-- **Over infinite index the relator subgroup meets the commutators in invisible elements.** -/
theorem eq_zero_of_invariant (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) (H : Subgroup C) (hH : H.index = 0)
    (κ : FreeGroup (Fin g × Fin 2) → ℤ)
    (hmul : ∀ u ∈ π.ker, ∀ w ∈ π.ker, κ (u * w) = κ u + κ w)
    (hconj : ∀ p ∈ H.comap π, ∀ u ∈ π.ker, κ (p * u * p⁻¹) = κ u)
    {w : FreeGroup (Fin g × Fin 2)} (hw : w ∈ ⁅H.comap π, H.comap π⁆) (hwk : w ∈ π.ker) :
    κ w = 0 := by
  set r := orientableWord g
  set o : C ⧸ H := ((1 : C) : C ⧸ H)
  have hr : π r = 1 := MonoidHom.mem_ker.1 (hker ▸ subset_normalClosure (Set.mem_singleton _))
  have hrk : ∀ t, t * r * t⁻¹ ∈ π.ker := fun t => by simp [hr]
  have hex : ∀ y : C ⧸ H, ∃ t, (π t)⁻¹ • o = y := fun y => by
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨t, ht⟩ := hπ c⁻¹
    exact ⟨t, by rw [ht, inv_inv, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]⟩
  choose t ht using hex
  let μ : C ⧸ H → ℤ := fun y => κ (t y * r * (t y)⁻¹)
  have hμ : ∀ s, κ (s * r * s⁻¹) = μ ((π s)⁻¹ • o) := fun s => by
    set y := (π s)⁻¹ • o with hy
    have hp : t y * s⁻¹ ∈ H.comap π := by
      have h : (π (t y))⁻¹ • o = (π s)⁻¹ • o := (ht y).trans hy
      rw [MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe, QuotientGroup.eq] at h
      simpa using h
    rw [← hconj _ hp _ (hrk s)]
    congr 1
    group
  have hzero : κ 1 = 0 := by
    have := hmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    omega
  let D : Subgroup (FreeGroup (Fin g × Fin 2)) :=
    { carrier := {u | π u = 1 ∧ ∃ f : (C ⧸ H) →₀ ℤ,
        boundary π H r f = chain π H u o ∧ f.sum (fun y n => n * μ y) = κ u}
      one_mem' := ⟨map_one π, 0, by simp, by simp [hzero]⟩
      mul_mem' := by
        rintro u v ⟨hu, f, hf, hf'⟩ ⟨hv, f', hg, hg'⟩
        refine ⟨by simp [hu, hv], f' + f, by simp [hf, hg, chain_mul, hv], ?_⟩
        rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), hf', hg',
          hmul u (MonoidHom.mem_ker.2 hu) v (MonoidHom.mem_ker.2 hv), add_comm]
      inv_mem' := by
        rintro u ⟨hu, f, hf, hf'⟩
        refine ⟨by simp [hu], -f, by simp [hf, chain_inv, hu], ?_⟩
        rw [Finsupp.sum_neg_index (fun _ => zero_mul _)]
        have := hmul u (MonoidHom.mem_ker.2 hu) u⁻¹ (by simp [hu])
        rw [mul_inv_cancel, hzero] at this
        simp only [neg_mul, Finsupp.sum, Finset.sum_neg_distrib] at hf' ⊢
        omega }
  have hD : π.ker ≤ D := by
    rw [hker]
    refine (closure_le D).2 fun u hu => ?_
    obtain ⟨a, rfl, ha⟩ := Group.mem_conjugatesOfSet_iff.1 hu
    obtain ⟨s, rfl⟩ := isConj_iff.1 ha
    refine ⟨hrk s, Finsupp.single ((π s)⁻¹ • o) 1, ?_, by simp [← hμ]⟩
    simp [boundary, chain_mul, chain_inv, hr]
  obtain ⟨-, f, hf, hsum⟩ := hD hwk
  rw [chain_eq_zero_of_mem_commutator π H hw] at hf
  have hgen : ∀ x p, f (π (.of x) • p) = f p := fun x p =>
    invariant_of_boundary_eq_zero H π (List.nodup_finRange g) f
      (fun i _ b p => by rw [handles_finRange, ← boundary_apply, hf]; simp) x.1
      (List.mem_finRange _) x.2 p
  have hall : ∀ (c : C) p, f (c • p) = f p := by
    intro c
    obtain ⟨u, rfl⟩ := hπ c
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of x => exact hgen x
    | inv_of x _ => intro p; rw [← hgen x, ← mul_smul, map_inv, mul_inv_cancel, one_smul]
    | mul u v hu hv => intro p; rw [map_mul, mul_smul, hu, hv]
  suffices f = 0 by rw [← hsum, this, Finsupp.sum_zero_index]
  by_contra hf0
  obtain ⟨q, hq⟩ := Finsupp.ne_iff.1 hf0
  have hfull : (f.support : Set (C ⧸ H)) = Set.univ := Set.eq_univ_of_forall fun p => by
    obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq C q p
    simpa [hall c q] using hq
  have : Finite (C ⧸ H) := Set.finite_univ_iff.1 (hfull ▸ f.support.finite_toSet)
  exact Subgroup.index_ne_zero_of_finite hH

/-- **Commuting elements of a surface group of genus at least two are dependent.** -/
theorem exists_zpow_mul_zpow_eq_one (hg : 2 ≤ g) (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) {a b : C} (hab : Commute a b) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ a ^ m * b ^ n = 1 := by
  by_contra! hne
  let φ : Multiplicative (ℤ × ℤ) →* C :=
    MonoidHom.mk' (fun z => a ^ z.toAdd.1 * b ^ z.toAdd.2) fun x y => by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, mul_assoc]
      rw [← mul_assoc (a ^ y.toAdd.1), ← mul_assoc (b ^ x.toAdd.2),
        ((hab.zpow_zpow _ _).symm).eq, mul_assoc]
  have hφ : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun z hz => by
    by_contra hz1
    refine hne z.toAdd.1 z.toAdd.2 ?_ hz
    by_contra! h0
    exact hz1 (Multiplicative.toAdd.injective (Prod.ext h0.1 h0.2))
  set H := φ.range
  -- an abelian subgroup has infinite index
  have hidx : H.index = 0 := by
    by_contra hfin
    have := (⟨hfin⟩ : H.FiniteIndex)
    obtain ⟨q, hq⟩ : ∃ q : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin 2),
        π.ker ≤ q.ker ∧ ∀ i, ∃ x, q x = FreeGroup.of i := by
      let i₀ : Fin g := ⟨0, by omega⟩
      let i₁ : Fin g := ⟨1, by omega⟩
      refine ⟨FreeGroup.lift fun x => if x = (i₀, 0) then FreeGroup.of 0 else
        if x = (i₁, 0) then FreeGroup.of 1 else 1, hker ▸ normalClosure_le_normal
          (Set.singleton_subset_iff.2 ?_), fun i => ?_⟩
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, orientableWord, map_list_prod, List.map_ofFn]
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        simp [commutatorElement_def]
      · fin_cases i
        exacts [⟨FreeGroup.of (i₀, 0), by simp⟩, ⟨FreeGroup.of (i₁, 0), by simp [i₀, i₁]⟩]
    let ψ := π.liftOfSurjective hπ ⟨q, hq.1⟩
    have hψ : ∀ u, ψ (π u) = q u := MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨q, hq.1⟩
    obtain ⟨z, hza, hzb⟩ := IsFreeGroup.exists_mem_zpowers_of_commute (hab.map ψ)
    have hz : ∀ c ∈ H, ψ c ∈ zpowers z := by
      rintro _ ⟨x, rfl⟩
      simpa [φ] using mul_mem (zpow_mem hza _) (zpow_mem hzb _)
    let ab : FreeGroup (Fin 2) →* Multiplicative (Fin 2 → ℤ) :=
      FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)
    have hpow : ∀ i : Fin 2, ∃ (k : ℕ) (n : ℤ), k ≠ 0 ∧
        n • (ab z).toAdd = (k : ℤ) • Pi.single i (1 : ℤ) := fun i => by
      obtain ⟨x, hx⟩ := hq.2 i
      obtain ⟨k, hk, -, hmem⟩ := exists_pow_mem_of_index_ne_zero hfin (π x)
      obtain ⟨n, hn⟩ := hz _ hmem
      refine ⟨k, n, hk.ne', ?_⟩
      rw [map_pow, hψ, hx] at hn
      simpa [ab] using congrArg (fun u => (ab u).toAdd) hn
    obtain ⟨k, n, hk, hn⟩ := hpow 0
    obtain ⟨l, m, hl, hm⟩ := hpow 1
    have h00 := congrFun hn 0
    have h01 := congrFun hn 1
    have h11 := congrFun hm 1
    simp at h00 h01 h11
    rcases h01 with h | h <;> simp [h] at h00 h11 <;> omega
  let e := MonoidHom.ofInjective hφ
  let P := H.comap π
  let v : P →* Multiplicative (ℤ × ℤ) := e.symm.toMonoidHom.comp (π.subgroupComap H)
  have hv : ∀ u : P, φ (v u) = π u := fun u =>
    congrArg Subtype.val (e.apply_symm_apply (π.subgroupComap H u))
  have hkerP : π.ker ≤ P := fun u hu => by simp [P, MonoidHom.mem_ker.1 hu]
  have hv0 : ∀ u (hu : u ∈ π.ker), v ⟨u, hkerP hu⟩ = 1 := fun u hu => hφ (by
    rw [hv, map_one]; exact hu)
  obtain ⟨k, hk⟩ := exists_heisenberg v
  classical
  let κ : FreeGroup (Fin g × Fin 2) → ℤ := fun u => if h : u ∈ P then k ⟨u, h⟩ else 0
  have hκ : ∀ u (h : u ∈ P), κ u = k ⟨u, h⟩ := fun u h => dif_pos h
  obtain ⟨A, hA⟩ := hπ a
  obtain ⟨B, hB⟩ := hπ b
  have hAP : A ∈ P := ⟨Multiplicative.ofAdd (1, 0), by simp [φ, hA]⟩
  have hBP : B ∈ P := ⟨Multiplicative.ofAdd (0, 1), by simp [φ, hB]⟩
  have hvA : v ⟨A, hAP⟩ = Multiplicative.ofAdd (1, 0) := hφ (by rw [hv]; simp [φ, hA])
  have hvB : v ⟨B, hBP⟩ = Multiplicative.ofAdd (0, 1) := hφ (by rw [hv]; simp [φ, hB])
  have h1 : k 1 = 0 := by
    have := hk 1 1
    simp at this
    omega
  have hinv : ∀ u, k u⁻¹ = -k u + (v u).toAdd.1 * (v u).toAdd.2 := fun u => by
    have := hk u u⁻¹
    simp [h1] at this
    linarith
  have hconj : ∀ p u : P, v u = 1 → k (p * u * p⁻¹) = k u := fun p u hu => by
    rw [hk, hk, hinv]
    simp [hu]
    ring
  have hcomm : ∀ u w : P, v u = Multiplicative.ofAdd (1, 0) → v w = Multiplicative.ofAdd (0, 1) →
      k (u * w * u⁻¹ * w⁻¹) = 1 := fun u w hu hw => by
    rw [hk, hk, hk, hinv, hinv]
    simp [hu, hw]
    ring
  have h := eq_zero_of_invariant π hπ hker H hidx κ
    (fun u hu w hw => by
      rw [hκ u (hkerP hu), hκ w (hkerP hw), hκ _ (mul_mem (hkerP hu) (hkerP hw))]
      exact (hk ⟨u, hkerP hu⟩ ⟨w, hkerP hw⟩).trans (by simp [hv0 u hu]))
    (fun p hp u hu => by
      rw [hκ u (hkerP hu), hκ _ (mul_mem (mul_mem hp (hkerP hu)) (inv_mem hp))]
      exact hconj ⟨p, hp⟩ ⟨u, hkerP hu⟩ (hv0 u hu))
    (w := ⁅A, B⁆) (commutator_mem_commutator hAP hBP) (by
      rw [MonoidHom.mem_ker, map_commutatorElement, hA, hB]
      exact commutatorElement_eq_one_iff_commute.2 hab)
  rw [hκ ⁅A, B⁆ (mul_mem (mul_mem (mul_mem hAP hBP) (inv_mem hAP)) (inv_mem hBP))] at h
  change k (⟨A, hAP⟩ * ⟨B, hBP⟩ * ⟨A, hAP⟩⁻¹ * ⟨B, hBP⟩⁻¹) = 0 at h
  exact one_ne_zero ((hcomm _ _ hvA hvB).symm.trans h)

/-- **No free abelian group of rank two in `B * F`, `B` of genus at least two.** -/
theorem exists_zpow_mul_zpow_eq_one_coprod {B α : Type u} [Group B] (hg : 2 ≤ g)
    (π : FreeGroup (Fin g × Fin 2) →* B) (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) {a b : Monoid.Coprod B (FreeGroup α)}
    (hab : Commute a b) : ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ a ^ m * b ^ n = 1 := by
  by_contra! hne
  let φ : FreeGroup (Fin 1 × Fin 2) →* Monoid.Coprod B (FreeGroup α) :=
    FreeGroup.lift fun x => ![a, b] x.2
  set r := orientableWord 1
  have hr : r = ⁅FreeGroup.of ((0 : Fin 1), (0 : Fin 2)), FreeGroup.of (0, 1)⁆ := by
    simp [r, orientableWord, List.ofFn_succ]
  have hφr : φ r = 1 := by
    rw [hr, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    simpa [φ] using hab
  let q := QuotientGroup.mk' (normalClosure ({r} : Set (FreeGroup (Fin 1 × Fin 2))))
  have hq : Commute (q (.of (0, 0))) (q (.of (0, 1))) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ← hr]
    exact (QuotientGroup.eq_one_iff r).2 (subset_normalClosure (Set.mem_singleton r))
  -- exponents of both images
  have hexp : ∀ u, ∃ m n : ℤ,
      q u = q (.of (0, 0)) ^ m * q (.of (0, 1)) ^ n ∧ φ u = a ^ m * b ^ n := fun u => by
    induction u using FreeGroup.induction_on with
    | C1 => exact ⟨0, 0, by simp, by simp⟩
    | of x =>
      obtain ⟨i, j⟩ := x
      obtain rfl := Fin.eq_zero i
      fin_cases j
      exacts [⟨1, 0, by simp, by simp [φ]⟩, ⟨0, 1, by simp, by simp [φ]⟩]
    | inv_of x hx =>
      obtain ⟨m, n, h₁, h₂⟩ := hx
      exact ⟨-m, -n, by rw [map_inv, h₁, mul_inv_rev, ← zpow_neg, ← zpow_neg,
        (hq.zpow_zpow _ _).eq], by rw [map_inv, h₂, mul_inv_rev, ← zpow_neg, ← zpow_neg,
        (hab.zpow_zpow _ _).eq]⟩
    | mul u w hu hw =>
      obtain ⟨m, n, h₁, h₂⟩ := hu
      obtain ⟨m', n', h₁', h₂'⟩ := hw
      exact ⟨m + m', n + n', by
        rw [map_mul, h₁, h₁', zpow_add, zpow_add]
        exact hq.symm.zpow_zpow n m' |>.mul_mul_mul_comm _ _, by
        rw [map_mul, h₂, h₂', zpow_add, zpow_add]
        exact hab.symm.zpow_zpow n m' |>.mul_mul_mul_comm _ _⟩
  have hφker : φ.rangeRestrict.ker = normalClosure {r} := by
    rw [φ.ker_rangeRestrict]
    refine le_antisymm (fun u hu => ?_)
      (normalClosure_le_normal (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 hφr)))
    obtain ⟨m, n, h₁, h₂⟩ := hexp u
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by
      by_contra h0
      exact hne m n (by omega) (h₂.symm.trans (MonoidHom.mem_ker.1 hu))
    refine (QuotientGroup.eq_one_iff u).1 (h₁.trans (by simp))
  obtain ⟨x, hx⟩ := TreeAction.exists_conj_mem_range_inl_orientableWord one_ne_zero φ.rangeRestrict
    φ.rangeRestrict_surjective hφker φ.range.subtype φ.range.subtype_injective
  obtain ⟨a', ha'⟩ := hx ⟨a, .of (0, 0), by simp [φ]⟩
  obtain ⟨b', hb'⟩ := hx ⟨b, .of (0, 1), by simp [φ]⟩
  simp only [Subgroup.subtype_apply] at ha' hb'
  have hcomm : Commute a' b' := Commute.of_map Monoid.Coprod.inl_injective (by
    rw [ha', hb']
    simpa using hab.conj x⁻¹)
  obtain ⟨m, n, hmn, hprod⟩ := exists_zpow_mul_zpow_eq_one π hg hπ hker hcomm
  refine hne m n hmn ?_
  have h := congrArg (Monoid.Coprod.inl : B →* Monoid.Coprod B (FreeGroup α)) hprod
  rw [map_mul, map_zpow, map_zpow, ha', hb', map_one] at h
  rw [show a = x * (x⁻¹ * a * x) * x⁻¹ by group, show b = x * (x⁻¹ * b * x) * x⁻¹ by group,
    conj_zpow, conj_zpow, conj_mul, h, mul_one, mul_inv_cancel]

end SurfaceDegree
