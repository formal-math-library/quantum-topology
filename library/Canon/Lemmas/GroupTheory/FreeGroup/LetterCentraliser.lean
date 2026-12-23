import Canon.Lemmas.Algebra.Lie.FreeCentralizer
import Canon.Lemmas.GroupTheory.LowerCentralFreeLie

/-!
# The centraliser of a generator modulo the lower central series

An element of a free group that commutes with a generator modulo the term `k + 1` of the lower
central series, numbered from `0`, is a power of the generator modulo the term `k`.  By induction
this is the statement that in the free Lie ring only the multiples of a generator have bracket
zero with it.

## Main results

* `FreeLieAlgebra.exists_eq_smul_of_of_lie_eq_zero`: the centraliser of a generator of the free
  Lie ring in each degree.
* `FreeGroup.exists_mul_zpow_mem_lowerCentralSeries`: the centraliser of a generator of the free
  group modulo the lower central series.
-/

noncomputable section

open scoped commutatorElement

namespace FreeLieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable {X : Type*}

/-- A homogeneous element of the free Lie ring that commutes with a generator is a multiple of
it; in degree at least two it is zero. -/
theorem exists_eq_smul_of_of_lie_eq_zero {n : ℕ} {ℓ : FreeLieAlgebra ℤ X}
    (hℓ : ℓ ∈ gradedPart ℤ X (n + 1)) {a : X} (h : ⁅of ℤ a, ℓ⁆ = 0) :
    ∃ c : ℤ, ℓ = c • of ℤ a ∧ (n ≠ 0 → c = 0) := by
  have h1 := congrArg (toFreeAlgebra ℤ X) h
  rw [toFreeAlgebra_lie, toFreeAlgebra_of, map_zero, sub_eq_zero] at h1
  have h2 := FreeAlgebra.mem_adjoin_ι_of_ι_mul_eq h1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨p, hp⟩ := h2
  change Polynomial.aeval (FreeAlgebra.ι ℤ a) p = _ at hp
  have h3 : toFreeAlgebra ℤ X ℓ = toFreeAlgebra ℤ X (coeffSum ℤ X ℓ • of ℤ a) := by
    have hp' : p = coeffSum ℤ X ℓ • Polynomial.X := by
      rw [← toOneVariable_toFreeAlgebra, ← hp]
      exact (FreeAlgebra.toOneVariable_aeval_ι a p).symm
    rw [← hp, hp', map_smul, map_smul, toFreeAlgebra_of, Polynomial.aeval_X]
  cases n with
  | zero =>
    exact ⟨_, eq_of_toFreeAlgebra_eq_of_charZero hℓ
      (Submodule.smul_mem _ _ (of_mem_gradedPart_one a)) h3, fun h => absurd rfl h⟩
  | succ n =>
    have hc : coeffSum ℤ X ℓ = 0 := by
      rw [gradedPart_succ_eq_leftNormed, leftNormed] at hℓ
      clear h h1 h3 hp
      induction hℓ using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨⟨t, x⟩, -, rfl⟩ := hu
        exact coeffSum_lie _ _
      | zero => exact map_zero _
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul r u _ hu => rw [map_smul, hu, smul_zero]
    refine ⟨0, ?_, fun _ => rfl⟩
    rw [hc, zero_smul, map_zero, ← map_zero (toFreeAlgebra ℤ X)] at h3
    rw [zero_smul]
    exact eq_of_toFreeAlgebra_eq_of_charZero hℓ (Submodule.zero_mem _) h3

end FreeLieAlgebra

namespace FreeGroup

variable {X : Type*}

/-- **The centraliser of a letter.**  If the commutator of `y` and the generator `a` lies in the
term `k + 1` of the lower central series, then `y` times a power of `a` lies in the term `k`. -/
theorem exists_mul_zpow_mem_lowerCentralSeries {k : ℕ} {y : FreeGroup X} {a : X}
    (h : ⁅y, of a⁆ ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) :
    ∃ t : ℤ, y * of a ^ t ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k := by
  induction k with
  | zero => exact ⟨0, Subgroup.mem_top _⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _) h)
    have hz : ⁅y * of a ^ t, of a⁆ = ⁅y, of a⁆ := by
      simp only [commutatorElement_def]
      group
    let z : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k := ⟨y * of a ^ t, ht⟩
    have hl := leadsIn_leadingLie z
    have hbr : ⁅((leadingLie X k z).toAdd : FreeLieAlgebra ℤ X), FreeLieAlgebra.of ℤ a⁆ = 0 :=
      LeadsIn.eq_of_charZero (hl.commutator (leadsIn_of a))
        (leadsIn_zero_of_mem_lowerCentralSeries_succ (k := k + 1)
          (g := ⁅y * of a ^ t, of a⁆) (by rwa [hz]))
    obtain ⟨c, hc, hc0⟩ := FreeLieAlgebra.exists_eq_smul_of_of_lie_eq_zero
      (leadingLie X k z).toAdd.2 (a := a) (by rw [← lie_skew, hbr, neg_zero])
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨t - c, ?_⟩
      let b : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 0 := ⟨of a, Subgroup.mem_top _⟩
      have hker : z * (b ^ c)⁻¹ ∈ (leadingLie X 0).ker := by
        rw [MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv, map_zpow, mul_inv_eq_one]
        refine Multiplicative.toAdd.injective (Subtype.ext ?_)
        rw [toAdd_zpow]
        refine hc.trans (Eq.trans ?_
          (map_zsmul (FreeLieAlgebra.gradedPart ℤ X 1).subtype.toAddMonoidHom c _).symm)
        exact congrArg (c • ·) (leadingLie_of a).symm
      rw [leadingLie_ker, Subgroup.mem_subgroupOf] at hker
      rw [zpow_sub, ← mul_assoc]
      exact hker
    · refine ⟨t, ?_⟩
      have hker : z ∈ (leadingLie X k).ker := by
        rw [MonoidHom.mem_ker]
        refine Multiplicative.toAdd.injective (Subtype.ext ?_)
        rw [hc, hc0 hk.ne', zero_smul]
        rfl
      rwa [leadingLie_ker, Subgroup.mem_subgroupOf] at hker

end FreeGroup

end
