/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.Casimir
import Canon.Lemmas.Lie.HighestWeightCharacter.Simple
import Canon.Lemmas.RootSystem.Freudenthal
import Canon.Lemmas.RootSystem.RootSum

/-!
# Weyl's character formula for semisimple Lie algebras

Let `b` be a base of the roots of a semisimple Lie algebra, numbered by `e : I ≃ b.support`, and
`C` a Cartan datum with the Cartan matrix of the base.  A map `ω` from `I → ℤ` to the forms on the
Cartan subalgebra with `ω y (α_i^∨) = y i` carries the simple reflections and the roots of `C` to
those of the Lie algebra.  The Killing form of the Lie algebra gives symmetrizers, in which
Freudenthal's formula says that the character of a simple module is the Weyl character.

## Main results

* `LieAlgebra.IsKilling.exists_weightHom`: the map `ω`.
* `LieAlgebra.IsKilling.exists_cartanDatum_killingForm`: the symmetrizers of the Killing form.
* `LieAlgebra.IsKilling.highestWeightCharacter_eq_mapDomain_weylCharacter`: Weyl's formula.
* `LieAlgebra.IsKilling.single_mul_prod_mul_highestWeightCharacter`: Weyl's formula with the
  product over the positive roots.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra QuantumGroup

namespace QuantumGroup.CartanDatum

variable {I : Type*} {C C' : CartanDatum I}

/-- The Weyl group depends only on the Cartan matrix. -/
theorem weylGroup_congr (h : C.cartan = C'.cartan) : C.weylGroup = C'.weylGroup := by
  unfold weylGroup simpleReflection simpleRoot
  rw [h]

/-- The alternants depend only on the Cartan matrix. -/
theorem weylAlternant_congr (h : C.cartan = C'.cartan) (x : I → ℤ) :
    C.weylAlternant x = C'.weylAlternant x := by
  rw [weylAlternant, weylAlternant, weylGroup_congr h]

open scoped Classical in
/-- The Weyl characters depend only on the Cartan matrix. -/
theorem weylCharacter_congr (h : C.cartan = C'.cartan) (x : I → ℤ) :
    C.weylCharacter x = C'.weylCharacter x := by
  unfold weylCharacter
  suffices key : ∀ A A' B B' : AddMonoidAlgebra ℤ (I → ℤ), A = A' → B = B' →
      (if h : A ≠ 0 ∧ ∃ χ, A * χ = B then h.2.choose else 0) =
        (if h : A' ≠ 0 ∧ ∃ χ, A' * χ = B' then h.2.choose else 0) from
    key _ _ _ _ (weylAlternant_congr h _) (weylAlternant_congr h _)
  rintro A A' B B' rfl rfl
  rfl

end QuantumGroup.CartanDatum

namespace LieAlgebra.IsKilling

open formalCharacter

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {I : Type*} [Fintype I] {e : I ≃ ↥b.support}
  {C : CartanDatum I}

omit [Fintype I] in
variable (H) in
/-- The fundamental weights give a map of the weight lattice to the forms on the Cartan
subalgebra. -/
theorem exists_weightHom (e : I ≃ ↥b.support) :
    ∃ ω : (I → ℤ) →+ Dual K H,
      ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i := by
  let F : (I → ℤ) → Dual K H := fun y => b.toCoweightBasis.constr K fun j => (y (e.symm j) : K)
  have hF : ∀ y i, F y ((rootSystem H).coroot (e i : H.root)) = y i := fun y i => by
    rw [← b.toCoweightBasis_apply (e i), Basis.constr_basis, Equiv.symm_apply_apply]
  refine ⟨AddMonoidHom.mk' F fun y z => b.toCoweightBasis.ext fun j => ?_, hF⟩
  simp only [LinearMap.add_apply, F, Basis.constr_basis, Pi.add_apply, Int.cast_add]

omit [Fintype I] in
/-- A form is determined by its values at the simple coroots. -/
theorem dual_ext_simpleCoroots {ν ν' : Dual K H} (e : I ≃ ↥b.support)
    (h : ∀ i, ν ((rootSystem H).coroot (e i : H.root)) =
      ν' ((rootSystem H).coroot (e i : H.root))) : ν = ν' := by
  refine b.toCoweightBasis.ext fun j => ?_
  rw [b.toCoweightBasis_apply, ← e.apply_symm_apply j]
  exact h _

section Dictionary

variable {ω : (I → ℤ) →+ Dual K H}

omit [Fintype I] in
/-- The map of the weight lattice is injective. -/
theorem weightHom_injective (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i) :
    Function.Injective ω := fun y z h => funext fun i => Int.cast_injective (α := K) (by
  rw [← hω y, ← hω z, h])

variable (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
  (hC : ∀ i i', (rootSystem H).pairing (e i' : H.root) (e i : H.root) = (C.cartan i i' : K))
include hω hC

omit [Fintype I] in
/-- The simple roots. -/
theorem weightHom_simpleRoot (i : I) :
    ω (C.simpleRoot i) = (rootSystem H).root (e i : H.root) :=
  dual_ext_simpleCoroots e fun j => by
    rw [hω]
    exact (hC j i).symm

omit [Fintype I] in
/-- The simple reflections. -/
theorem weightHom_simpleReflection (i : I) (y : I → ℤ) :
    ω (C.simpleReflection i y) = (rootSystem H).reflection (e i : H.root) (ω y) := by
  rw [CartanDatum.simpleReflection, map_sub, map_zsmul, weightHom_simpleRoot hω hC,
    RootPairing.reflection_apply, show (rootSystem H).coroot' (e i : H.root) (ω y) = (y i : K) from
      hω y i, Int.cast_smul_eq_zsmul]

/-- The weight of an element of the root lattice is the combination of the simple roots. -/
theorem weightHom_toWeight (β : I → ℤ) :
    ω (C.toWeight β) = ∑ i, β i • (rootSystem H).root (e i : H.root) := by
  simp only [CartanDatum.toWeight, map_sum, map_zsmul, weightHom_simpleRoot hω hC]

/-- The map of the root lattice is injective. -/
theorem weightHom_toWeight_injective : Function.Injective fun β => ω (C.toWeight β) := by
  intro β γ h
  simp only [weightHom_toWeight hω hC, ← Int.cast_smul_eq_zsmul K] at h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  refine funext fun i => Int.cast_injective (α := K) (sub_eq_zero.1 ?_)
  exact Fintype.linearIndependent_iff.1 (b.linearIndepOn_root.comp e e.injective) _ h i

/-- Every root is the weight of an element of the root lattice, which is nonnegative exactly for
the positive roots. -/
theorem exists_toWeight_eq_root (α : H.root) :
    ∃ β : I → ℤ, ω (C.toWeight β) = (rootSystem H).root α ∧ (b.IsPos α ↔ 0 ≤ β) := by
  obtain ⟨f, -, hsign, hf⟩ := b.exists_root_eq_sum_int α
  have hsum : (rootSystem H).root α = ω (C.toWeight fun i => f (e i : H.root)) := by
    rw [weightHom_toWeight hω hC, hf, ← Finset.sum_coe_sort]
    exact (e.sum_comp fun j : b.support => f (j : H.root) • (rootSystem H).root (j : H.root)).symm
  refine ⟨_, hsum.symm, ?_, fun h0 => ?_⟩
  · intro hα i
    rcases hsign with h | h
    · exact h.le _
    · exfalso
      have h1 : b.height α ≤ 0 := by
        rw [b.height_eq_sum hf]
        exact Finset.sum_nonpos fun j _ => h.le j
      exact absurd hα (by rw [RootPairing.Base.isPos_iff]; omega)
  · rw [RootPairing.Base.isPos_iff', b.height_eq_sum hf, ← Finset.sum_coe_sort]
    exact Finset.sum_nonneg fun j _ => by simpa using h0 (e.symm j)

/-- The element of the root lattice of a root is a root. -/
theorem mem_roots_of_weightHom_eq {α : H.root} {β : I → ℤ}
    (hβ : ω (C.toWeight β) = (rootSystem H).root α) : β ∈ C.roots := by
  classical
  induction α using b.induction_reflect generalizing β with
  | h₀ α ih =>
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, ← neg_eq_iff_eq_neg,
      ← map_neg, ← CartanDatum.toWeight_neg] at hβ
    have h := CartanDatum.neg_mem_roots (ih hβ)
    rwa [neg_neg] at h
  | h₁ α hα =>
    obtain ⟨i, hi⟩ := e.surjective ⟨α, hα⟩
    rw [show α = (e i : H.root) from (congrArg Subtype.val hi).symm,
      ← weightHom_simpleRoot hω hC, ← CartanDatum.toWeight_single] at hβ
    rw [weightHom_toWeight_injective hω hC hβ]
    exact C.single_mem_roots i
  | h₂ α j ih hj =>
    obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
    rw [show j = (e i : H.root) from (congrArg Subtype.val hi).symm,
      RootPairing.root_reflectionPerm] at hβ
    have h : ω (C.toWeight (C.rootReflection i β)) = (rootSystem H).root α := by
      rw [CartanDatum.toWeight_rootReflection, weightHom_simpleReflection hω hC, hβ,
        RootPairing.reflection_same]
    have h2 := C.rootReflection_mem_roots i (ih h)
    rwa [C.rootReflection_rootReflection] at h2

/-- The roots of the datum are roots. -/
theorem exists_root_eq_weightHom {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ α : H.root, ω (C.toWeight β) = (rootSystem H).root α := by
  classical
  refine C.roots_induction (P := fun β => ∃ α : H.root, ω (C.toWeight β) = (rootSystem H).root α)
    (fun i => ⟨e i, by rw [CartanDatum.toWeight_single, weightHom_simpleRoot hω hC]⟩)
    (fun i γ _ ⟨α, hα⟩ => ⟨(rootSystem H).reflectionPerm (e i : H.root) α, ?_⟩) hβ
  rw [CartanDatum.toWeight_rootReflection, weightHom_simpleReflection hω hC, hα,
    RootPairing.root_reflectionPerm]

variable (hfin : C.IsFiniteType)
include hfin

open scoped Classical in
/-- The positive roots correspond to the positive roots of the datum. -/
theorem sum_positiveRoots_eq {M : Type*} [AddCommMonoid M] (F : Dual K H → M) :
    ∑ β ∈ hfin.finite_positiveRoots.toFinset, F (ω (C.toWeight β)) =
      ∑ α : H.root with b.IsPos α, F ((rootSystem H).root α) := by
  choose β hβ hpos using exists_toWeight_eq_root hω hC
  refine (Finset.sum_nbij β (fun α hα => ?_) (fun α _ α' _ h => ?_) (fun γ hγ => ?_)
    fun α _ => by rw [hβ]).symm
  · exact (Set.Finite.mem_toFinset _).2 ⟨mem_roots_of_weightHom_eq hω hC (hβ α),
      (hpos α).1 (Finset.mem_filter.1 hα).2⟩
  · exact (rootSystem H).root.injective (by rw [← hβ, ← hβ, h])
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hγ
    obtain ⟨α, hα⟩ := exists_root_eq_weightHom hω hC hγ.1
    have h : β α = γ := weightHom_toWeight_injective hω hC ((hβ α).trans hα.symm)
    exact ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpos α).2 (h ▸ hγ.2)⟩, h⟩

end Dictionary

open scoped Classical in
/-- **The symmetrizers of the Killing form.**  The Cartan matrix of a base has a datum of finite
type whose form is, up to one positive number, the Killing form on the dual of the Cartan
subalgebra. -/
theorem exists_cartanDatum_killingForm {ω : (I → ℤ) →+ Dual K H}
    (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
    (hC : ∀ i i', (rootSystem H).pairing (e i' : H.root) (e i : H.root) = (C.cartan i i' : K)) :
    ∃ (C' : CartanDatum I) (N : ℕ), C'.cartan = C.cartan ∧ C'.IsFiniteType ∧ 0 < N ∧
      ∀ y β, (N : K) * ω y ((cartanEquivDual H).symm (ω (C'.toWeight β))) =
        2 * (C'.form β y : K) := by
  classical
  have hbil : ∀ h h' : H, cartanEquivDual H h h' =
      ∑ α : H.root, (rootSystem H).root α h * (rootSystem H).root α h' := by
    intro h h'
    have h1 : cartanEquivDual H h h' = ((killingForm K L).restrict H.toSubmodule) h h' := by
      rw [cartanEquivDual_apply_apply]
      rfl
    rw [h1, show (killingForm K L).restrict H.toSubmodule = _ from restrict_killingForm_eq_sum,
      ← Finset.sum_coe_sort, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  let t : Dual K H →ₗ[K] H := (cartanEquivDual H).symm.toLinearMap
  have htinv : ∀ ν, cartanEquivDual H (t ν) = ν := fun ν =>
    (cartanEquivDual H).apply_symm_apply ν
  have hcomm : ∀ ν ν' : Dual K H, ν (t ν') = ν' (t ν) := fun ν ν' => by
    conv_lhs => rw [← htinv ν]
    conv_rhs => rw [← htinv ν']
    rw [hbil, hbil]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let n : I → ℕ := fun i =>
    ∑ α : H.root, ((rootSystem H).pairingIn ℤ α (e i : H.root)).natAbs ^ 2
  have hn : ∀ i, 0 < n i := fun i =>
    Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨(e i : H.root), Finset.mem_univ _, by rw [RootPairing.pairingIn_same]; norm_num⟩
  -- the element that represents a simple root
  have ht : ∀ i, (n i : K) • t ((rootSystem H).root (e i : H.root)) =
      (2 : K) • (rootSystem H).coroot (e i : H.root) := by
    intro i
    set α : H.root := (e i : H.root)
    set a := (rootSystem H).root α (t ((rootSystem H).root α))
    have ha : a ≠ 0 := root_apply_cartanEquivDual_symm_ne_zero (Finset.mem_filter.1 α.2).2
    have hcor : (rootSystem H).coroot α = (2 * a⁻¹) • t ((rootSystem H).root α) := by
      rw [mul_smul, two_smul, ← two_nsmul]
      rfl
    have h1 : cartanEquivDual H ((rootSystem H).coroot α) ((rootSystem H).coroot α) =
        (n i : K) := by
      rw [hbil, Nat.cast_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [show (rootSystem H).root β ((rootSystem H).coroot α) =
          (rootSystem H).pairing β α from rfl,
        ← RootPairing.algebraMap_pairingIn (P := rootSystem H) ℤ, algebraMap_int_eq, eq_intCast,
        ← sq, ← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast, Nat.cast_pow]
    have h2 : (n i : K) = 4 * a⁻¹ := by
      rw [← h1, hcor, map_smul, map_smul, LinearMap.smul_apply, htinv, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [h2, hcor, smul_smul]
    congr 1
    ring
  let P : ℕ := ∏ i, n i
  have hP : ∀ i, (∏ k ∈ Finset.univ.erase i, n k) * n i = P := fun i =>
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hPpos : 0 < P := Finset.prod_pos fun i _ => hn i
  have hd : ∀ y i, (P : K) * ω y (t ((rootSystem H).root (e i : H.root))) =
      2 * (((∏ k ∈ Finset.univ.erase i, n k : ℕ) : K) * (y i : K)) := by
    intro y i
    have h := congrArg (ω y) (ht i)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hω] at h
    rw [← hP i, Nat.cast_mul]
    linear_combination ((∏ k ∈ Finset.univ.erase i, n k : ℕ) : K) * h
  have hroot := weightHom_simpleRoot hω hC
  have hsymm : ∀ i j, ((∏ k ∈ Finset.univ.erase i, n k : ℕ) : ℤ) * C.cartan i j =
      ((∏ k ∈ Finset.univ.erase j, n k : ℕ) : ℤ) * C.cartan j i := by
    intro i j
    refine Int.cast_injective (α := K) ((mul_right_inj' (two_ne_zero' K)).1 ?_)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      show C.cartan i j = C.simpleRoot j i from rfl, ← hd,
      show C.cartan j i = C.simpleRoot i j from rfl, ← hd, hroot, hroot, hcomm]
  obtain ⟨C₁, hcart, hd₁⟩ : ∃ C₁ : CartanDatum I, C₁.cartan = C.cartan ∧
      C₁.d = fun i => ∏ k ∈ Finset.univ.erase i, n k :=
    ⟨⟨C.cartan, fun i => ∏ k ∈ Finset.univ.erase i, n k, C.cartan_diag, C.cartan_nonpos,
      fun i => Finset.prod_pos fun k _ => hn k, hsymm⟩, rfl, rfl⟩
  have hC₁ : ∀ i i', (rootSystem H).pairing (e i' : H.root) (e i : H.root) =
      (C₁.cartan i i' : K) := by rw [hcart]; exact hC
  have hform : ∀ y γ, (P : K) * ω y (t (ω (C₁.toWeight γ))) = 2 * (C₁.form γ y : K) := by
    intro y γ
    rw [weightHom_toWeight hω hC₁, map_sum, map_sum, Finset.mul_sum, CartanDatum.form,
      Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul K, map_smul, map_smul, smul_eq_mul, mul_left_comm, hd, hd₁]
    push_cast
    ring
  refine ⟨C₁, P, hcart, fun β hβ => ?_, hPpos, hform⟩
  -- positive definite
  choose γ hγ _ using exists_toWeight_eq_root hω hC₁
  set ν := ω (C₁.toWeight β) with hν
  have hpair : ∀ α : H.root, (P : K) * (rootSystem H).root α (t ν) =
      2 * (C₁.form β (C₁.toWeight (γ α)) : K) := fun α => by
    rw [← hγ α]
    exact hform _ _
  have hkey : (P : ℤ) * C₁.rootNorm β = 2 * ∑ α : H.root,
      C₁.form β (C₁.toWeight (γ α)) ^ 2 := by
    refine Int.cast_injective (α := K) ((mul_right_inj' (two_ne_zero' K)).1 ?_)
    push_cast
    calc (2 : K) * (P * C₁.rootNorm β) = P * (P * ν (t ν)) := by
          rw [hν, hform, CartanDatum.rootNorm]; ring
      _ = ∑ α : H.root, ((P : K) * (rootSystem H).root α (t ν)) ^ 2 := by
          conv_lhs => rw [← htinv ν, hbil, htinv]
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by rw [hpair]; ring
  have hPpos' : (0 : ℤ) < P := by exact_mod_cast hPpos
  by_contra hle
  rw [not_lt] at hle
  have hsum : ∑ α : H.root, C₁.form β (C₁.toWeight (γ α)) ^ 2 = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at hsum
  have hν0 : ν = 0 := LinearMap.ext fun h => by
    conv_lhs => rw [← htinv ν]
    rw [hbil, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun α _ => mul_eq_zero_of_left ?_ _
    have h1 := hpair α
    rw [eq_zero_of_pow_eq_zero (hsum α (Finset.mem_univ _)), Int.cast_zero, mul_zero,
      mul_eq_zero] at h1
    exact h1.resolve_left (Nat.cast_ne_zero.2 hPpos.ne')
  refine hβ (weightHom_toWeight_injective hω hC₁ ?_)
  show ν = ω (C₁.toWeight 0)
  rw [hν0, CartanDatum.toWeight_zero, map_zero]

variable (b) in
/-- **Weyl's character formula.**  For a dominant integral weight with the values `x i` at the
simple coroots the character of the simple module is the Weyl character of `x`, moved to the
forms on the Cartan subalgebra by the map of the fundamental weights. -/
theorem highestWeightCharacter_eq_mapDomain_weylCharacter {ω : (I → ℤ) →+ Dual K H}
    (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
    (hC : ∀ i i', (rootSystem H).pairing (e i' : H.root) (e i : H.root) = (C.cartan i i' : K))
    {x : I → ℤ} (hμ : IsDominantWeight H b (ω x)) :
    highestWeightCharacter H b (ω x) = AddMonoidAlgebra.mapDomain ω (C.weylCharacter x) := by
  classical
  obtain ⟨C', N, hcart, hfin, hN, hform⟩ := exists_cartanDatum_killingForm hω hC
  have hC' : ∀ i i', (rootSystem H).pairing (e i' : H.root) (e i : H.root) =
      (C'.cartan i i' : K) := by rw [hcart]; exact hC
  rw [← CartanDatum.weylCharacter_congr hcart x]
  obtain ⟨g, hg, hn, hh⟩ := exists_highest_shiftedSimpleModule H b (ω x)
  have := isSimpleModule_shiftedSimpleModule H b (ω x + halfSumPos H b)
  have := finiteDimensional_shiftedSimpleModule H hμ
  let V := ShiftedSimpleModule H b (ω x + halfSumPos H b)
  have hgen : ∀ m : V, ∃ u : UniversalEnvelopingAlgebra K L, u • g = m := fun m =>
    IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m
  have hcoeff : ∀ ν, (highestWeightCharacter H b (ω x)).coeff ν =
      finrank K (weightSpace H V ν) := fun ν => coeff_formalCharacter ν
  have hinj := weightHom_injective hω
  have hx : ∀ i, 0 ≤ x i := fun i => by
    obtain ⟨m, hm⟩ := hμ _ (RootPairing.Base.isPos_of_mem_support (e i).2)
    have h := (hω x i).symm.trans hm
    rw [← Int.cast_natCast (R := K)] at h
    rw [Int.cast_injective h]
    exact Int.natCast_nonneg m
  -- the weights lie below `x`
  have hlow : ∀ n w, IsLowered H b g n w →
      ∃ γ : I → ℤ, 0 ≤ γ ∧ w ∈ weightSpace H V (ω (x - C'.toWeight γ)) := by
    intro n w hw
    induction hw with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      rw [CartanDatum.toWeight_zero, sub_zero]
      exact mem_weightSpace_iff.2 hh
    | @step n w α y hα hy _ ih =>
      obtain ⟨γ, hγ, hwm⟩ := ih
      obtain ⟨β, hβ, hpos⟩ := exists_toWeight_eq_root hω hC' α
      have hβneg : β ≤ 0 := by
        rcases hfin.nonneg_or_nonpos_of_mem_roots
          (mem_roots_of_weightHom_eq hω hC' hβ) with h | h
        · exact absurd (hpos.2 h) hα
        · exact h
      refine ⟨γ - β, le_trans hγ (le_sub_self_iff γ |>.2 hβneg), ?_⟩
      have h := ι_smul_mem_weightSpace hy hwm
      rwa [← hβ, ← map_add, sub_add, ← CartanDatum.toWeight_sub] at h
  have hweights : ∀ {ν}, weightSpace H V ν ≠ ⊥ →
      ∃ γ : I → ℤ, 0 ≤ γ ∧ ν = ω (x - C'.toWeight γ) := by
    intro ν hν
    refine mem_of_weightSpace_ne_bot (S := {ν | ∃ γ : I → ℤ, 0 ≤ γ ∧ ν = ω (x - C'.toWeight γ)})
      (eq_top_iff.2 ?_) hν
    rw [← span_isLowered_eq_top H b hn hh hgen, Submodule.span_le]
    rintro w ⟨n, hw⟩
    obtain ⟨γ, hγ, hwm⟩ := hlow n w hw
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨γ, hγ, rfl⟩ hwm)
  let χ : AddMonoidAlgebra ℤ (I → ℤ) :=
    AddMonoidAlgebra.ofCoeff ((highestWeightCharacter H b (ω x)).coeff.comapDomain ω hinj.injOn)
  have hχ : ∀ z, χ.coeff z = finrank K (weightSpace H V (ω z)) := fun z => by
    simp [χ, hcoeff]
  have hback : AddMonoidAlgebra.mapDomain ω χ = highestWeightCharacter H b (ω x) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    by_cases hν : ∃ z, ω z = ν
    · obtain ⟨z, rfl⟩ := hν
      exact (Finsupp.mapDomain_apply hinj χ.coeff z).trans ((hχ z).trans (hcoeff _).symm)
    · rw [show (AddMonoidAlgebra.mapDomain ω χ).coeff ν = 0 from
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hν ⟨z, hz⟩, hcoeff]
      by_contra h
      have hne : weightSpace H V ν ≠ ⊥ := fun hbot => h (by
        erw [hbot, finrank_bot, Nat.cast_zero])
      obtain ⟨γ, -, hγ⟩ := hweights hne
      exact hν ⟨_, hγ.symm⟩
  rw [← hback]
  congr 1
  -- Freudenthal's recursion
  obtain ⟨T, hT0, hTrec, hTsum⟩ := exists_traces_of_highest hn hh hgen
  let F : Dual K H → Dual K H → K := fun r ν =>
    if h : ∃ a : H.root, (rootSystem H).root a = r then (N : K) / 2 * T h.choose ν else 0
  have hF : ∀ (a : H.root) ν, F ((rootSystem H).root a) ν = (N : K) / 2 * T a ν := fun a ν => by
    have h : ∃ a' : H.root, (rootSystem H).root a' = (rootSystem H).root a := ⟨a, rfl⟩
    simp only [F, dif_pos h]
    rw [(rootSystem H).root.injective h.choose_spec]
  refine (hfin.weylCharacter_eq_of_freudenthal hx ?_ ?_ ?_
    (fun β ν => F (ω (C'.toWeight β)) (ω (x - C'.toWeight ν))) ?_ ?_ ?_).symm
  · intro i
    refine AddMonoidAlgebra.ext (Finsupp.ext fun z => ?_)
    rw [C'.coeff_mapDomain_simpleReflection, hχ, hχ, weightHom_simpleReflection hω hC',
      finrank_weightSpace_reflection]
  · intro z hz
    rw [hχ] at hz
    obtain ⟨γ, hγ, h⟩ := hweights (ν := ω z) fun hbot => hz (by simp [hbot])
    exact ⟨γ, hγ, hinj h⟩
  · rw [hχ, finrank_weightSpace_highest hn hh hgen hg, Nat.cast_one]
  · intro β hβ
    obtain ⟨a, ha⟩ := exists_root_eq_weightHom hω hC' hβ.1
    refine Set.Finite.subset ((finite_setOf_weightSpace_ne_bot (H := H) (M := V)).preimage
      (f := fun ν => ω (x - C'.toWeight ν)) ?_) fun ν hν => ?_
    · exact (hinj.comp (sub_right_injective.comp hfin.toWeight_injective)).injOn
    · intro hbot
      refine hν ?_
      simp only [ha, hF, hT0 a _ hbot, mul_zero]
  · intro β hβ ν
    obtain ⟨a, ha⟩ := exists_root_eq_weightHom hω hC' hβ.1
    have hadd : ω (x - C'.toWeight (ν - β)) =
        ω (x - C'.toWeight ν) + (rootSystem H).root a := by
      rw [← ha, ← map_add, CartanDatum.toWeight_sub]
      congr 1
      abel
    simp only [ha, hF, hχ, Int.cast_natCast]
    rw [hadd, ← mul_sub, hTrec a, ← ha]
    linear_combination ((finrank K (weightSpace H V (ω (x - C'.toWeight ν))) : K) / 2) *
      hform (x - C'.toWeight ν) β
  · intro ν
    set z := x - C'.toWeight ν with hz
    have hsum := sum_positiveRoots_eq hω hC' hfin (fun r => 2 * F r (ω z))
    rw [hsum, hχ, Int.cast_natCast]
    simp only [hF]
    rw [show ∑ a : H.root with b.IsPos a, 2 * ((N : K) / 2 * T a (ω z)) =
      (N : K) / 2 * ∑ a : H.root with b.IsPos a, 2 * T a (ω z) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _, hTsum]
    rw [← sum_positiveRoots_eq hω hC' hfin
      (fun r => (ω x + ω z) ((cartanEquivDual H).symm r))]
    have h1 : (N : K) / 2 * (ω x ((cartanEquivDual H).symm (ω x)) -
        ω z ((cartanEquivDual H).symm (ω z))) = (C'.defect x ν : K) := by
      have hl := hform x ν
      have hr := hform (C'.toWeight ν) ν
      have hs : ω (C'.toWeight ν) ((cartanEquivDual H).symm (ω x)) =
          ω x ((cartanEquivDual H).symm (ω (C'.toWeight ν))) := by
        conv_lhs => rw [← (cartanEquivDual H).apply_symm_apply (ω (C'.toWeight ν))]
        conv_rhs => rw [← (cartanEquivDual H).apply_symm_apply (ω x)]
        simp only [cartanEquivDual_apply_apply]
        exact LinearMap.trace_mul_comm K _ _
      simp only [hz, map_sub, LinearMap.sub_apply, CartanDatum.defect, CartanDatum.rootNorm,
        Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hs]
      linear_combination hl - hr / 2
    have h2 : ∀ β, (N : K) / 2 * (ω x + ω z) ((cartanEquivDual H).symm (ω (C'.toWeight β))) =
        (C'.form β (x + z) : K) := fun β => by
      rw [← map_add]
      linear_combination (hform (x + z) β) / 2
    rw [Int.cast_add, Int.cast_sum, ← Finset.sum_congr rfl fun β _ => h2 β, ← Finset.mul_sum,
      ← h1]
    ring

variable (b) in
open scoped Classical in
/-- **Weyl's character formula with the product over the positive roots**:
`e^ρ ∏ (1 - e^(-α)) ch V_μ = ∑ sgn(w) e^(w (μ + ρ))`, the right hand side being the alternant of
the Weyl group. -/
theorem single_mul_prod_mul_highestWeightCharacter {ω : (I → ℤ) →+ Dual K H}
    (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
    (hC : ∀ i i', (rootSystem H).pairing (e i' : H.root) (e i : H.root) = (C.cartan i i' : K))
    {x : I → ℤ} (hμ : IsDominantWeight H b (ω x)) :
    AddMonoidAlgebra.single (halfSumPos H b) (1 : ℤ) *
        (∏ α : H.root with b.IsPos α,
          (1 - AddMonoidAlgebra.single (-(rootSystem H).root α) 1)) *
      highestWeightCharacter H b (ω x) =
        AddMonoidAlgebra.mapDomain ω (C.weylAlternant (x + C.rho)) := by
  obtain ⟨C', N, hcart, hfin, -, -⟩ := exists_cartanDatum_killingForm hω hC
  have hC' : ∀ i i', (rootSystem H).pairing (e i' : H.root) (e i : H.root) =
      (C'.cartan i i' : K) := by rw [hcart]; exact hC
  rw [highestWeightCharacter_eq_mapDomain_weylCharacter b hω hC' hμ,
    ← CartanDatum.weylAlternant_congr hcart, show C.rho = C'.rho from rfl,
    ← hfin.weylAlternant_rho_mul_weylCharacter x, hfin.weylAlternant_rho_eq_prod]
  have hρ : ω C'.rho = halfSumPos H b := by
    have h := congrArg ω hfin.finsum_toWeight_positiveRoots
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin.finite_positiveRoots, map_sum, map_nsmul,
      sum_positiveRoots_eq hω hC' hfin fun r => r] at h
    rw [halfSumPos, h, ← Nat.cast_smul_eq_nsmul K, smul_smul]
    norm_num
  rw [← show ⇑(AddMonoidAlgebra.mapDomainRingHom ℤ ω) = AddMonoidAlgebra.mapDomain ω from rfl]
  simp only [map_mul, map_prod, map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, hρ, map_neg]
  congr 2
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  congr 1
  have hinjW := weightHom_toWeight_injective (C := C') hω hC'
  have himg : hfin.finite_positiveRoots.toFinset.image (fun β => ω (C'.toWeight β)) =
      (Finset.univ.filter fun α : H.root => b.IsPos α).image (rootSystem H).root := by
    refine Finset.ext fun r => ?_
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      obtain ⟨a, ha⟩ := exists_root_eq_weightHom hω hC' hβ.1
      obtain ⟨γ, hγ, hpos⟩ := exists_toWeight_eq_root hω hC' a
      rw [← ha] at hγ
      exact ⟨a, hpos.2 (hinjW hγ ▸ hβ.2), ha.symm⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨γ, hγ, hpos⟩ := exists_toWeight_eq_root hω hC' a
      exact ⟨γ, ⟨mem_roots_of_weightHom_eq hω hC' hγ, hpos.1 ha⟩, hγ⟩
  have h3 := congrArg (fun s : Finset (Dual K H) => s.val.map
    fun r => (1 : AddMonoidAlgebra ℤ (Dual K H)) - AddMonoidAlgebra.single (-r) 1) himg
  simp only [Finset.image_val_of_injOn hinjW.injOn,
    Finset.image_val_of_injOn (rootSystem H).root.injective.injOn, Multiset.map_map,
    Function.comp_def] at h3
  exact h3.symm

end LieAlgebra.IsKilling

end
