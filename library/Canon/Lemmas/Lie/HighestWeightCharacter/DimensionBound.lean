/-
Dimensions of irreducible modules in terms of the highest weight.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.Simple
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots
import Mathlib.Algebra.Lie.LieTheorem

/-!
# A lower bound for the dimension of a module of given highest weight

Let `g` be a semisimple Lie algebra with a Cartan subalgebra and a base.  A finite-dimensional
module has a highest weight vector, and the values `n α` of the highest weight at the simple
coroots are natural numbers.  For exponents `k α ≤ n α` the products of powers of the negative
simple root vectors, taken in a fixed order, do not kill the highest weight vector: when the root
vector of `α` is applied, the vector at hand is still killed by the positive root vector of `α`
and its value at the coroot of `α` has not dropped below `n α`.  These vectors have pairwise
different weights, so the dimension is at least `∏ (n α + 1)`.

## Main results

* `LieAlgebra.IsKilling.exists_highest_of_finiteDimensional`: a highest weight vector.
* `LieAlgebra.IsKilling.exists_nat_apply_coroot`: dominance of the highest weight.
* `LieAlgebra.IsKilling.prod_succ_le_finrank`: the bound.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

open formalCharacter

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {V : Type*} [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K L) V] [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]
  [FiniteDimensional K V]

omit [CharZero K] [IsTriangularizable K H L] in
/-- A nonzero module over an algebraically closed field has a weight. -/
theorem exists_weightSpace_ne_bot [IsAlgClosed K] [Nontrivial V] :
    ∃ ν : Dual K H, weightSpace H V ν ≠ ⊥ := by
  let _ := LieRingModule.compLieHom V ((envelopingAction K L V).comp H.incl)
  have _ := LieModule.compLieHom (R := K) V ((envelopingAction K L V).comp H.incl)
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isNilpotent K H V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  refine ⟨χ, (Submodule.ne_bot_iff _).2 ⟨v, mem_weightSpace_iff.2 fun h => ?_,
    fun h => hv0 (Subtype.ext h)⟩⟩
  exact (LieModule.mem_weightSpace _ _).1 hv h

/-- A nonzero finite-dimensional module has a vector of highest weight. -/
theorem exists_highest_of_finiteDimensional [IsAlgClosed K] [Nontrivial V]
    (b : (rootSystem H).Base) :
    ∃ (g : V) (μ : Dual K H), g ≠ 0 ∧
      (∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0) ∧
      ∀ h : H, ι K (h : L) • g = μ h • g := by
  set S := {ν : Dual K H | weightSpace H V ν ≠ ⊥}
  have : Finite S := finite_setOf_weightSpace_ne_bot.to_subtype
  obtain ⟨ν₀, hν₀⟩ := exists_weightSpace_ne_bot (H := H) (V := V)
  let r : S → S → Prop := fun x y =>
    ∃ m : ℕ, 0 < m ∧ x.1 (sumPosCoroot H b) = y.1 (sumPosCoroot H b) + 2 * m
  have : IsTrans S r := ⟨fun x y z ⟨m, hm, h⟩ ⟨m', _, h'⟩ =>
    ⟨m + m', by omega, by rw [h, h', Nat.cast_add]; ring⟩⟩
  have : Std.Irrefl r := ⟨fun x ⟨m, hm, h⟩ => by
    have h0 : ((m : ℕ) : K) = 0 := by linear_combination -h / 2
    exact absurd (Nat.cast_eq_zero.1 h0) (by omega)⟩
  obtain ⟨⟨μ, hμ⟩, -, hmax⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ ⟨⟨ν₀, hν₀⟩, trivial⟩
  obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).1 hμ
  refine ⟨g, μ, hg0, fun α hα x hx => ?_, mem_weightSpace_iff.1 hg⟩
  by_contra hne
  have hw := ι_smul_mem_weightSpace hx hg
  refine hmax ⟨μ + (rootSystem H).root α, (Submodule.ne_bot_iff _).2 ⟨_, hw, hne⟩⟩ trivial
    ⟨(b.height α).toNat, ?_, ?_⟩
  · have : 0 < b.height α := hα
    omega
  · have hc : (((b.height α).toNat : ℕ) : K) = (b.height α : K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt hα)]
    rw [hc, LinearMap.add_apply, root_apply_sum_coroot]

variable {g : V} {μ : Dual K H} (hg : g ≠ 0)
  (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
  (hh : ∀ h : H, ι K (h : L) • g = μ h • g)

include hg hn hh

/-- The highest weight of a finite-dimensional module takes natural numbers at the positive
coroots. -/
theorem exists_nat_apply_coroot {α : H.root} (hα : b.IsPos α) :
    ∃ n : ℕ, μ (coroot α.1) = n := by
  obtain ⟨e, f, t, he, -⟩ := exists_sl2_of_root α
  let _ := LieRingModule.compLieHom V (envelopingAction K L V)
  have _ := LieModule.compLieHom (R := K) V (envelopingAction K L V)
  exact (IsSl2Triple.HasPrimitiveVectorWith.mk (t := t) (m := g) (μ := μ (coroot α.1))
    hg (hh _) (hn α hα e he)).exists_nat

/-- The dimension is at least the product of the values of the highest weight at the simple
coroots, each increased by one. -/
theorem prod_succ_le_finrank (n : b.support → ℕ)
    (hμ : ∀ α : b.support, μ (coroot (α : H.root).1) = n α) :
    ∏ α, (n α + 1) ≤ finrank K V := by
  classical
  let P := rootSystem H
  choose e f t he hf using fun α : H.root => exists_sl2_of_root α
  -- distinct simple root vectors of opposite sign commute
  have hcomm : ∀ α β : b.support, α ≠ β → ⁅e α, f β⁆ = 0 := by
    intro α β hne
    have hef := lie_mem_genWeightSpace_of_mem_genWeightSpace (he α) (hf β)
    rw [coe_reflectionPerm_self] at hef
    by_cases hbot : rootSpace H (((α : H.root).1 : H → K) + -((β : H.root).1 : H → K)) = ⊥
    · exact (LieSubmodule.eq_bot_iff _).1 hbot _ hef
    · exfalso
      let γ' : Weight K H L := ⟨_, hbot⟩
      have hγ' : γ'.IsNonZero := fun hz => hne <| Subtype.ext <| Subtype.ext <| Weight.ext
        fun x => by
          have := congrFun (show (γ' : H → K) = 0 from hz) x
          exact eq_of_sub_eq_zero (by simpa [γ', sub_eq_add_neg] using this)
      exact b.sub_notMem_range_root α.2 β.2 ⟨⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩,
        LinearMap.ext fun x => (sub_eq_add_neg ((α : H.root).1 x) ((β : H.root).1 x)).symm⟩
  let vec : List b.support → (b.support → ℕ) → V := fun l k =>
    l.foldr (fun (α : b.support) v => (ι K (f (α : H.root))) ^ k α • v) g
  have hkill : ∀ (l : List b.support) (k : b.support → ℕ) (α : b.support), α ∉ l →
      ι K (e α) • vec l k = 0 := by
    intro l
    induction l with
    | nil => exact fun k α _ => hn α (RootPairing.Base.isPos_of_mem_support α.2) _ (he α)
    | cons β l ih =>
      intro k α hα
      have hαβ : α ≠ β := fun h => hα (h ▸ List.mem_cons_self)
      have hαl : α ∉ l := fun h => hα (List.mem_cons_of_mem _ h)
      show ι K (e α) • (ι K (f β)) ^ k β • vec l k = 0
      induction k β with
      | zero => rw [pow_zero, one_smul]; exact ih k α hαl
      | succ m hm =>
        rw [pow_succ', mul_smul, ι_smul_ι_smul, hm, smul_zero, hcomm α β hαβ, map_zero,
          zero_smul, add_zero]
  let wt : List b.support → (b.support → ℕ) → Dual K H := fun l k =>
    μ - (l.map fun α : b.support => k α • P.root (α : H.root)).sum
  have hmem : ∀ (l : List b.support) (k : b.support → ℕ),
      vec l k ∈ weightSpace H V (wt l k) := by
    intro l
    induction l with
    | nil => exact fun k => mem_weightSpace_iff.2 (by simpa [wt, vec] using hh)
    | cons β l ih =>
      intro k
      have h1 := pow_ι_smul_mem_weightSpace (hf β) (ih k) (k β)
      have h2 : wt l k + k β • (rootSystem H).root (P.reflectionPerm β β) = wt (β :: l) k := by
        rw [P.root_reflectionPerm, P.reflection_apply_self]
        simp only [wt, List.map_cons, List.sum_cons, smul_neg]
        abel
      rw [← h2]
      exact h1
  -- the values at the coroots of the simple roots not yet used do not drop
  have hval : ∀ (l : List b.support) (k : b.support → ℕ) (α : b.support), α ∉ l →
      ∃ m : ℕ, n α ≤ m ∧ wt l k (coroot (α : H.root).1) = m := by
    intro l
    induction l with
    | nil => exact fun k α _ => ⟨n α, le_rfl, by simpa [wt] using hμ α⟩
    | cons β l ih =>
      intro k α hα
      have hαβ : (β : H.root) ≠ α := fun h => hα (Subtype.ext h ▸ List.mem_cons_self)
      obtain ⟨m, hm, hmv⟩ := ih k α fun h => hα (List.mem_cons_of_mem _ h)
      have hp0 : P.pairingIn ℤ β α ≤ 0 := b.pairingIn_le_zero_of_ne hαβ β.2 α.2
      obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hp0)
      refine ⟨m + k β * z, by omega, ?_⟩
      have hp : P.root (β : H.root) (coroot (α : H.root).1) = -(z : K) := by
        have : ((P.pairingIn ℤ β α : ℤ) : K) = P.root (β : H.root) (coroot (α : H.root).1) := by
          rw [← eq_intCast (algebraMap ℤ K), RootPairing.algebraMap_pairingIn]
          rfl
        rw [← this, show P.pairingIn ℤ β α = -(z : ℤ) by omega, Int.cast_neg, Int.cast_natCast]
      simp only [wt, List.map_cons, List.sum_cons, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, hp] at hmv ⊢
      push_cast
      simp only [nsmul_eq_mul]
      linear_combination hmv
  have hne : ∀ (l : List b.support), l.Nodup → ∀ k : b.support → ℕ, (∀ α, k α ≤ n α) →
      vec l k ≠ 0 := by
    intro l
    induction l with
    | nil => exact fun _ _ _ => hg
    | cons β l ih =>
      intro hl k hk
      rw [List.nodup_cons] at hl
      obtain ⟨m, hm, hmv⟩ := hval l k β hl.1
      have hw := mem_weightSpace_iff.1 (hmem l k) (coroot (β : H.root).1)
      rw [hmv] at hw
      have h1 := pow_ι_f_smul_ne_zero (t β) (ih hl.2 k hk) hw
        ⟨1, by rw [pow_one]; exact hkill l k β hl.1⟩
      intro h0
      apply h1
      rw [show m = (m - k β) + k β by have := hk β; omega, pow_add, mul_smul]
      exact (congrArg _ h0).trans (smul_zero _)
  set l₀ := (Finset.univ : Finset b.support).toList with hl₀
  let v : (∀ α : b.support, Fin (n α + 1)) → V := fun k => vec l₀ fun α => k α
  have hwinj : Function.Injective
      fun k : ∀ α : b.support, Fin (n α + 1) => wt l₀ fun α => k α := by
    intro k k' hkk
    have h0 : ∑ α : b.support, ((k α : ℕ) : K) • P.root (α : H.root) =
        ∑ α : b.support, ((k' α : ℕ) : K) • P.root (α : H.root) := by
      simpa [wt, hl₀, Finset.sum_map_toList, Nat.cast_smul_eq_nsmul] using hkk
    have hli : LinearIndependent K fun α : b.support => P.root (α : H.root) := b.linearIndepOn_root
    funext α
    exact Fin.ext (Nat.cast_injective (congrFun
      (hli.fintypeLinearCombination_injective (a₁ := fun α => ((k α : ℕ) : K))
        (a₂ := fun α => ((k' α : ℕ) : K))
        (by simpa [Fintype.linearCombination_apply] using h0)) α))
  have hli : LinearIndependent K v :=
    iSupIndep.linearIndependent _ ((iSupIndep_weightSpace H V).comp hwinj)
      (fun k => hmem l₀ _)
      fun k => hne l₀ (Finset.nodup_toList _) _ fun α => Nat.lt_succ_iff.1 (k α).2
  simpa [Fintype.card_pi] using hli.fintype_card_le_finrank

end LieAlgebra.IsKilling

end
