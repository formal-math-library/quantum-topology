/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Parabolic
import Canon.Lemmas.Lie.HighestWeightCharacter.Expansion
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots

/-!
# Weights for the centraliser of an element of the Cartan subalgebra

Let `θ` be an element of the Cartan subalgebra at which the simple roots take natural numbers.  The
roots that vanish at `θ` are the roots of its centraliser.

## Main statements

* `coroot_mem_closure`: the coroots of the centraliser are sums of simple ones.
* `sub_mem_closure_of_weightSpace_ne_bot`: the weights of a highest weight module.
* `IsLeviInvariant.mem_of_forall_dominant`: expansions of invariant families of coefficients.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {θ : H}
  (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n)

include hθ

/-- The coroot of a positive root that vanishes at a dominant integral coweight is a sum of simple
coroots of the same kind. -/
theorem coroot_mem_closure {α : H.root} (hα : b.IsPos α) (h0 : (rootSystem H).root α θ = 0) :
    coroot α.1 ∈ AddSubmonoid.closure ((fun i : H.root => (coroot i.1 : H)) ''
      {i | i ∈ b.support ∧ (rootSystem H).root i θ = 0}) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (b.height α).natAbs = N := ⟨_, rfl⟩
  induction N using Nat.strongRecOn generalizing α with
  | ind N ih =>
    obtain ⟨j, hj, hjα⟩ := hα.exists_mem_support_pos_pairingIn
    rcases eq_or_ne α j with rfl | hne
    · exact AddSubmonoid.subset_closure ⟨α, ⟨hj, h0⟩, rfl⟩
    let P := rootSystem H
    set k := P.reflectionPerm j α with hk
    have hkpos : b.IsPos k := hα.reflectionPerm hj hne
    have hroot : P.root k = P.root α + (-P.pairingIn ℤ α j) • P.root j := by
      rw [hk, RootPairing.root_reflectionPerm, neg_smul, RootPairing.reflection_apply_root' ℤ,
        sub_eq_add_neg]
    have hheight : b.height k = b.height α + -P.pairingIn ℤ α j * b.height j :=
      b.height_add_zsmul hroot
    have hαj := (P.zero_lt_pairingIn_iff' ℤ).1 hjα
    have hlt : (b.height k).natAbs < N := by
      have h2 : 0 < b.height k := hkpos
      rw [RootPairing.Base.height_one_of_mem_support hj, mul_one] at hheight
      rw [← hN]
      omega
    obtain ⟨m, hm⟩ := exists_nat_root_apply hθ hkpos
    obtain ⟨r, hr⟩ := hθ j hj
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le hαj.le
    have hsum : m + z * r = 0 := by
      have h1 := LinearMap.congr_fun hroot θ
      rw [hm, LinearMap.add_apply, LinearMap.smul_apply, h0, hr, hz, zsmul_eq_mul] at h1
      refine Nat.cast_injective (R := K) ?_
      push_cast at h1 ⊢
      linear_combination h1
    have hr0 : r = 0 := by
      refine (mul_eq_zero.1 (Nat.eq_zero_of_add_eq_zero_left hsum)).resolve_left fun hz0 => ?_
      rw [hz, hz0] at hαj
      exact lt_irrefl _ hαj
    rw [Nat.eq_zero_of_add_eq_zero_right hsum, Nat.cast_zero] at hm
    rw [hr0, Nat.cast_zero] at hr
    have hcor : P.coroot k = P.coroot α - (P.pairingIn ℤ j α : K) • P.coroot j := by
      rw [hk, RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot,
        ← RootPairing.algebraMap_pairingIn (P := P) ℤ, algebraMap_int_eq, eq_intCast]
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hjα.le
    rw [hq, Int.cast_natCast, Nat.cast_smul_eq_nsmul, eq_sub_iff_add_eq] at hcor
    rw [← rootSystem_coroot_apply, ← hcor]
    refine add_mem (ih _ hlt hkpos hm rfl) (nsmul_mem ?_ q)
    exact AddSubmonoid.subset_closure ⟨j, ⟨hj, hr⟩, rfl⟩

/-- The values of a form at the coroots of the positive roots that vanish at `θ` are sums of those
at the simple ones. -/
theorem apply_coroot_mem {S : AddSubmonoid K} {ν : Dual K H}
    (hν : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → ν (coroot i.1) ∈ S) {α : H.root}
    (hα : b.IsPos α) (h0 : (rootSystem H).root α θ = 0) : ν (coroot α.1) ∈ S := by
  have h := coroot_mem_closure hθ hα h0
  suffices hle : AddSubmonoid.closure ((fun i : H.root => (coroot i.1 : H)) ''
      {i | i ∈ b.support ∧ (rootSystem H).root i θ = 0}) ≤ S.comap ν.toAddMonoidHom from hle h
  rw [AddSubmonoid.closure_le]
  rintro _ ⟨i, ⟨hi, hi0⟩, rfl⟩
  exact hν i hi hi0

omit hθ

variable (b θ) in
open scoped Classical in
/-- The sum of the coroots of the positive roots that vanish at `θ`. -/
def leviCorootSum : H :=
  ∑ α : H.root with b.IsPos α ∧ (rootSystem H).root α θ = 0, coroot α.1

/-- A simple root that vanishes at `θ` takes the value `2` at the sum of the coroots of the
positive roots that do. -/
theorem root_leviCorootSum {i : H.root} (hi : i ∈ b.support) (h0 : (rootSystem H).root i θ = 0) :
    (rootSystem H).root i (leviCorootSum b θ) = 2 := by
  classical
  have key : ∀ j : H.root, (rootSystem H).root i (coroot ((rootSystem H).reflectionPerm i j).1) =
      -(rootSystem H).root i (coroot j.1) := fun j => by
    have h := (rootSystem H).pairing_reflectionPerm i i j
    rw [RootPairing.pairing_reflectionPerm_self_left] at h
    exact h
  have hipos : b.IsPos i := RootPairing.Base.isPos_of_mem_support hi
  rw [leviCorootSum, map_sum, ← Finset.add_sum_erase _ _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hipos, h0⟩),
    show (rootSystem H).root i (coroot i.1) = 2 from (rootSystem H).root_coroot_two i, add_eq_left]
  refine Finset.sum_involution (fun j _ => (rootSystem H).reflectionPerm i j) (fun j _ => ?_)
    (fun j _ h => ?_) (fun j hj => ?_) fun j _ => (rootSystem H).reflectionPerm_self i j
  · rw [key, add_neg_cancel]
  · intro e
    have := key j
    rw [e] at this
    exact h (self_eq_neg.1 this)
  · obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    obtain ⟨hjpos, hj0⟩ := (Finset.mem_filter.1 hj).2
    refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hjpos.reflectionPerm hi hji, ?_⟩⟩
    · have hj' : j = (rootSystem H).reflectionPerm i i :=
        ((rootSystem H).reflectionPerm_self i j).symm.trans (congrArg _ e)
      have hneg : b.height ((rootSystem H).reflectionPerm i i) = -b.height i :=
        b.height_reflectionPerm_self i
      rw [hj', RootPairing.Base.isPos_iff, hneg,
        RootPairing.Base.height_one_of_mem_support hi] at hjpos
      omega
    · rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, hj0, h0, smul_zero, sub_zero]

/-- The value of a form at the sum of the coroots of the positive roots that vanish at `θ`. -/
theorem apply_leviCorootSum_mem (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n)
    {S : AddSubmonoid K} {ν : Dual K H}
    (hν : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → ν (coroot i.1) ∈ S) :
    ν (leviCorootSum b θ) ∈ S := by
  classical
  rw [leviCorootSum, map_sum]
  refine sum_mem fun α hα => ?_
  obtain ⟨hpos, h0⟩ := (Finset.mem_filter.1 hα).2
  exact apply_coroot_mem hθ hν hpos h0

/-- The negative of a root that is not positive is a sum of simple roots. -/
theorem neg_root_mem_closure {α : H.root} (hα : ¬ b.IsPos α) :
    -(rootSystem H).root α ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support) := by
  let := (rootSystem H).indexNeg
  have hneg : b.IsPos (-α) := (RootPairing.Base.IsPos.neg_iff_not b α).2 hα
  have h := hneg.induction_on_add
    (p := fun i => (rootSystem H).root i ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support))
    (fun i hi => AddSubmonoid.subset_closure ⟨i, hi, rfl⟩) fun i j k hk hi hj => by
      rw [hk]
      exact add_mem hi (AddSubmonoid.subset_closure ⟨j, hj, rfl⟩)
  exact ((rootSystem H).root_reflectionPerm α α).trans ((rootSystem H).reflection_apply_self α) ▸ h

section HighestWeight

open formalCharacter UniversalEnvelopingAlgebra

variable {V : Type*} [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K L) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] {g : V} {μ : Dual K H}
  (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
  (hh : ∀ h : H, ι K (h : L) • g = μ h • g)
  (hgen : ∀ m : V, ∃ u : UniversalEnvelopingAlgebra K L, u • g = m)

include hn hh hgen

/-- The highest weight of a highest weight module differs from every other by a sum of simple
roots. -/
theorem sub_mem_closure_of_weightSpace_ne_bot {ν : Dual K H} (hν : weightSpace H V ν ≠ ⊥) :
    μ - ν ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support) := by
  refine mem_of_weightSpace_ne_bot (M := V) (S := {ν | μ - ν ∈ AddSubmonoid.closure
    ((rootSystem H).root '' b.support)}) ?_ hν
  rw [eq_top_iff, ← span_isLowered_eq_top H b hn hh hgen, Submodule.span_le]
  rintro w ⟨n, hw⟩
  suffices ∃ ν : Dual K H, μ - ν ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support) ∧
      w ∈ weightSpace H V ν by
    obtain ⟨ν, hν, hw⟩ := this
    exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν hw)
  induction hw with
  | zero => exact ⟨μ, by rw [sub_self]; exact zero_mem _, mem_weightSpace_iff.2 hh⟩
  | step α x hα hx _ ih =>
    obtain ⟨ν, hν, hw⟩ := ih
    refine ⟨_, ?_, ι_smul_mem_weightSpace hx hw⟩
    rw [← sub_sub, sub_eq_add_neg]
    exact add_mem hν (neg_root_mem_closure hα)

end HighestWeight

/-- A sum of simple roots takes a natural number at `θ`; when it vanishes there, its value at the
sum of the coroots of the centraliser is twice the number of the roots. -/
theorem exists_nat_apply_of_mem_closure (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n)
    {x : Dual K H} (hx : x ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support)) :
    ∃ m : ℕ, x θ = m ∧ (m = 0 → ∃ k : ℕ, x (leviCorootSum b θ) = 2 * k ∧ (k = 0 → x = 0)) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨m, hm⟩ := hθ i hi
    refine ⟨m, hm, fun h0 => ⟨1, ?_, fun h => absurd h one_ne_zero⟩⟩
    rw [root_leviCorootSum hi (by rw [hm, h0, Nat.cast_zero]), Nat.cast_one, mul_one]
  | zero => exact ⟨0, by simp, fun _ => ⟨0, by simp, fun _ => rfl⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, h⟩ := hx
    obtain ⟨m', hm', h'⟩ := hy
    refine ⟨m + m', by rw [LinearMap.add_apply, hm, hm', Nat.cast_add], fun h0 => ?_⟩
    obtain ⟨k, hk, hk0⟩ := h (Nat.eq_zero_of_add_eq_zero_right h0)
    obtain ⟨k', hk', hk0'⟩ := h' (Nat.eq_zero_of_add_eq_zero_left h0)
    refine ⟨k + k', by rw [LinearMap.add_apply, hk, hk', Nat.cast_add, mul_add], fun h0 => ?_⟩
    rw [hk0 (Nat.eq_zero_of_add_eq_zero_right h0), hk0' (Nat.eq_zero_of_add_eq_zero_left h0),
      add_zero]

section Expansion

variable (b θ) in
/-- A linear form that takes natural numbers at the simple coroots of the centraliser of `θ`. -/
def IsLeviDominant (ν : Dual K H) : Prop :=
  ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → ∃ n : ℕ, ν (coroot i.1) = n

variable (b θ) in
/-- A finite family of coefficients of linear forms that are integral for the centraliser of `θ`,
invariant under its simple reflections. -/
structure IsLeviInvariant (F : Dual K H →₀ K) : Prop where
  /-- the forms take integers at the simple coroots -/
  exists_int : ∀ ν, F ν ≠ 0 → ∀ i ∈ b.support, (rootSystem H).root i θ = 0 →
    ∃ z : ℤ, ν (coroot i.1) = z
  /-- the coefficients are invariant -/
  apply_reflection : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → ∀ ν,
    F ((rootSystem H).reflection i ν) = F ν

variable (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n) {F : Dual K H →₀ K}

include hθ

/-- An invariant family of coefficients without dominant forms is zero. -/
theorem IsLeviInvariant.eq_zero (hF : IsLeviInvariant b θ F)
    (hdom : ∀ ν, IsLeviDominant b θ ν → F ν = 0) : F = 0 := by
  by_contra hne
  have hz : ∀ ν, F ν ≠ 0 → ∃ z : ℤ, (z : K) = ν (leviCorootSum b θ) := fun ν hν =>
    apply_leviCorootSum_mem hθ (S := AddMonoidHom.mrange (Int.castAddHom K)) fun i hi hi0 =>
      (hF.exists_int ν hν i hi hi0).imp fun _ h => h.symm
  choose! z hz using hz
  obtain ⟨ν, hν, hmax⟩ := Finset.exists_max_image F.support z (Finsupp.support_nonempty_iff.2 hne)
  rw [Finsupp.mem_support_iff] at hν
  refine hν (hdom ν fun i hi hi0 => ?_)
  obtain ⟨w, hw⟩ := hF.exists_int ν hν i hi hi0
  suffices 0 ≤ w from ⟨w.toNat, by rw [hw, ← Int.cast_natCast (R := K), Int.toNat_of_nonneg this]⟩
  have hν' : F ((rootSystem H).reflection i ν) ≠ 0 := by rwa [hF.apply_reflection i hi hi0]
  have h1 : ((z ((rootSystem H).reflection i ν) : ℤ) : K) = ((z ν - 2 * w : ℤ) : K) := by
    rw [hz _ hν', RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      root_leviCorootSum hi hi0, show (rootSystem H).coroot' i ν = (w : K) from hw, smul_eq_mul,
      Int.cast_sub, hz _ hν]
    push_cast
    ring
  have h2 := hmax _ (Finsupp.mem_support_iff.2 hν')
  rw [Int.cast_injective h1] at h2
  omega

/-- **Expansion of invariant families of coefficients.**  A space of families that contains, for
every dominant form of the centraliser, an invariant family with this form as its highest one
contains all invariant families. -/
theorem IsLeviInvariant.mem_of_forall_dominant {S : Submodule K (Dual K H →₀ K)}
    (hS : ∀ ν, IsLeviDominant b θ ν → ∃ E ∈ S, IsLeviInvariant b θ E ∧ E ν = 1 ∧ ∀ τ, E τ ≠ 0 →
      τ = ν ∨ ∃ k : ℕ, 0 < k ∧ τ (leviCorootSum b θ) = ν (leviCorootSum b θ) - 2 * k)
    (hF : IsLeviInvariant b θ F) : F ∈ S := by
  classical
  have hnat : ∀ ν, IsLeviDominant b θ ν → ∃ m : ℕ, (m : K) = ν (leviCorootSum b θ) := fun ν hν =>
    apply_leviCorootSum_mem hθ (S := AddMonoidHom.mrange (Nat.castAddMonoidHom K)) fun i hi hi0 =>
      (hν i hi hi0).imp fun _ h => h.symm
  choose! m hm using hnat
  choose! E hES hEinv hE1 hE using hS
  suffices ∀ (M : ℕ) (F : Dual K H →₀ K), IsLeviInvariant b θ F →
      (∀ ν, F ν ≠ 0 → IsLeviDominant b θ ν → m ν < M) → F ∈ S from
    this (F.support.sup m + 1) F hF fun ν hν _ =>
      Nat.lt_succ_of_le (Finset.le_sup (Finsupp.mem_support_iff.2 hν))
  intro M
  induction M with
  | zero =>
    intro F hF hlt
    rw [hF.eq_zero hθ fun ν hd => by_contra fun hν => absurd (hlt ν hν hd) (Nat.not_lt_zero _)]
    exact zero_mem S
  | succ M ih =>
    intro F hF hlt
    set T := F.support.filter fun ν => IsLeviDominant b θ ν ∧ m ν = M with hT
    have hTd := fun τ (hτ : τ ∈ T) => (Finset.mem_filter.1 hτ).2
    have hcoeff : ∀ ν, (F - ∑ τ ∈ T, F τ • E τ) ν = F ν - ∑ τ ∈ T, F τ * E τ ν := fun ν => by
      rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, smul_eq_mul]
    suffices F - ∑ τ ∈ T, F τ • E τ ∈ S by
      simpa using add_mem this (sum_mem fun τ hτ => S.smul_mem (F τ) (hES τ (hTd τ hτ).1))
    refine ih _ ⟨fun ν hν i hi hi0 => ?_, fun i hi hi0 ν => ?_⟩ fun ν hν hd => ?_
    · rw [hcoeff] at hν
      by_cases h : F ν = 0
      · rw [h, zero_sub, neg_ne_zero] at hν
        obtain ⟨τ, hτ, hτν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
        exact (hEinv τ (hTd τ hτ).1).exists_int ν (right_ne_zero_of_mul hτν) i hi hi0
      · exact hF.exists_int ν h i hi hi0
    · rw [hcoeff, hcoeff, hF.apply_reflection i hi hi0]
      exact congrArg (F ν - ·) (Finset.sum_congr rfl fun τ hτ => by
        rw [(hEinv τ (hTd τ hτ).1).apply_reflection i hi hi0])
    · by_contra hle
      refine hν ?_
      rw [hcoeff]
      have key : ∀ τ ∈ T, τ ≠ ν → E τ ν = 0 := by
        intro τ hτ hne
        by_contra h
        rcases hE τ (hTd τ hτ).1 ν h with rfl | ⟨k, hk, hval⟩
        · exact hne rfl
        · rw [← hm ν hd, ← hm τ (hTd τ hτ).1, (hTd τ hτ).2] at hval
          have : ((m ν + 2 * k : ℕ) : K) = (M : ℕ) := by push_cast; linear_combination hval
          have := Nat.cast_injective this
          omega
      by_cases hνT : ν ∈ T
      · rw [Finset.sum_eq_single_of_mem ν hνT fun τ hτ hne => by rw [key τ hτ hne, mul_zero],
          hE1 ν hd, mul_one, sub_self]
      · rw [Finset.sum_eq_zero fun τ hτ => by
          rw [key τ hτ fun e => hνT (e ▸ hτ), mul_zero], sub_zero]
        by_contra h
        have := hlt ν h hd
        exact hνT (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hd, by omega⟩)

end Expansion

end FurtherTheory.GinzburgKazhdan.Generation
