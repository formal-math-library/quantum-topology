/-
The root lattice inside the weights of modules over the Borel algebra.
-/
import Canon.Lemmas.RootSystem.FiniteType
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.Data.Pi.Interval

/-!
# The root lattice inside the weights

An element `β` of the root lattice gives the weight `ᾱ^β = ∏ i, ᾱ_i ^ β i`, `ᾱ_i` the weight of
the simple root.  For `C` of finite type and `q` not a root of unity `β ↦ ᾱ^β` is injective, so
`ω ≤ ν`, meaning `ν = ω ᾱ^n` with `n` nonnegative, is a partial order on the weights.

## Main statements

* `GarsideBaxter.Borel.rootWeight_injective`
* `GarsideBaxter.Borel.Below.antisymm`
* `GarsideBaxter.Borel.finite_setOf_below`: an object of category `O` has finitely many weights
  above a given one.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Borel

variable {I : Type} [Fintype I] (C : CartanDatum I) (q : ℂˣ)

/-- The weight `∏ i, ᾱ_i ^ β i` of an element of the root lattice. -/
def rootWeight (β : I → ℤ) : I → ℂˣ :=
  QuantumAffine.Borel.weightCharacter C q (C.toWeight β)

/-- `ω ≤ ν`: the weight `ν` is `ω` times a product of simple roots. -/
def Below (ω ν : I → ℂˣ) : Prop :=
  ∃ n : I → ℕ, ν = ω * rootWeight C q fun i => (n i : ℤ)

variable {C q}

/-- The components of `rootWeight`. -/
theorem rootWeight_apply (β : I → ℤ) (j : I) :
    rootWeight C q β j = qPow C q j ^ C.toWeight β j := rfl

/-- The weight of zero is trivial. -/
@[simp]
theorem rootWeight_zero : rootWeight C q (0 : I → ℤ) = 1 := by
  ext j
  simp [rootWeight_apply, C.toWeight_zero]

/-- `rootWeight` turns sums into products. -/
theorem rootWeight_add (β γ : I → ℤ) :
    rootWeight C q (β + γ) = rootWeight C q β * rootWeight C q γ := by
  ext j
  simp [rootWeight_apply, C.toWeight_add, zpow_add]

/-- The weight of the opposite element is the inverse weight. -/
theorem rootWeight_neg (β : I → ℤ) : rootWeight C q (-β) = (rootWeight C q β)⁻¹ := by
  ext j
  simp [rootWeight_apply, C.toWeight_neg]

/-- The weight of a simple root. -/
theorem rootWeight_single [DecidableEq I] (i : I) :
    rootWeight C q (Pi.single i 1) =
      QuantumAffine.Borel.weightCharacter C q fun j => C.cartan j i := by
  rw [rootWeight, C.toWeight_single]
  rfl

/-- The products of the simple roots in the definition of category `O`. -/
theorem rootWeight_natCast [DecidableEq I] (n : I → ℕ) :
    rootWeight C q (fun i => (n i : ℤ)) =
      ∏ i, QuantumAffine.Borel.weightCharacter C q (fun j => C.cartan j i) ^ n i := by
  ext j
  have h : ∀ s : Finset I, qPow C q j ^ (∑ i ∈ s, (n i : ℤ) * C.cartan j i) =
      ∏ i ∈ s, (qPow C q j ^ C.cartan j i) ^ n i := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih, mul_comm (n a : ℤ), zpow_mul,
        zpow_natCast]
  simp only [rootWeight_apply, C.toWeight_apply, h, Finset.prod_apply, Pi.pow_apply,
    QuantumAffine.Borel.weightCharacter]

/-- **The root lattice embeds in the weights.** -/
theorem rootWeight_injective (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    Function.Injective (rootWeight C q) := fun β γ h =>
  hC.toWeight_injective <| funext fun j => by
    exact injective_zpow_iff_not_isOfFinOrder.2
      (fun h' => hq (h'.of_pow (C.d_pos j).ne')) (congrFun h j)

/-- `≤` is reflexive. -/
theorem Below.refl (ω : I → ℂˣ) : Below C q ω ω :=
  ⟨0, by rw [show (fun i => ((0 : I → ℕ) i : ℤ)) = 0 from rfl, rootWeight_zero, mul_one]⟩

/-- A weight lies below its product with a simple root. -/
theorem below_mul_rootWeight_single [DecidableEq I] (ω : I → ℂˣ) (i : I) :
    Below C q ω (ω * rootWeight C q (Pi.single i 1)) :=
  ⟨Pi.single i 1, by congr 2; ext j; simp [Pi.single_apply]⟩

/-- `≤` is transitive. -/
theorem Below.trans {ω ν μ : I → ℂˣ} : Below C q ω ν → Below C q ν μ → Below C q ω μ := by
  rintro ⟨n, rfl⟩ ⟨m, rfl⟩
  refine ⟨n + m, ?_⟩
  rw [mul_assoc, ← rootWeight_add]
  rfl

/-- `≤` is antisymmetric for `C` of finite type and `q` not a root of unity. -/
theorem Below.antisymm (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {ω ν : I → ℂˣ}
    (h : Below C q ω ν) (h' : Below C q ν ω) : ω = ν := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨m, hm⟩ := h'
  rw [mul_assoc, eq_comm, mul_eq_left, ← rootWeight_add, ← rootWeight_zero (C := C) (q := q)] at hm
  have h0 := rootWeight_injective hC hq hm
  have hn : (fun i => (n i : ℤ)) = 0 := funext fun i => by
    have := congrFun h0 i
    simp at this ⊢
    omega
  rw [hn, rootWeight_zero, mul_one]

/-- Multiplication preserves `≤`. -/
theorem Below.mul {ω ν ω' ν' : I → ℂˣ} :
    Below C q ω ν → Below C q ω' ν' → Below C q (ω * ω') (ν * ν') := by
  rintro ⟨n, rfl⟩ ⟨m, rfl⟩
  refine ⟨n + m, ?_⟩
  rw [mul_mul_mul_comm, ← rootWeight_add]
  rfl

/-- Between two weights lie only finitely many. -/
theorem finite_setOf_between (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (ω μ : I → ℂˣ) :
    {ν | Below C q ω ν ∧ Below C q ν μ}.Finite := by
  by_cases h : Below C q ω μ
  · obtain ⟨N, rfl⟩ := h
    classical
    refine ((Set.finite_Icc 0 N).image fun n : I → ℕ =>
      ω * rootWeight C q fun i => (n i : ℤ)).subset ?_
    rintro _ ⟨⟨n, rfl⟩, m, hm⟩
    rw [mul_assoc, mul_right_inj, ← rootWeight_add] at hm
    refine ⟨n, ⟨fun _ => Nat.zero_le _, fun i => ?_⟩, rfl⟩
    have := congrFun (rootWeight_injective hC hq hm) i
    simp only [Pi.add_apply] at this
    change @LE.le ℕ instLENat (n i) (N i)
    omega
  · refine Set.finite_empty.subset ?_
    rintro ν ⟨h₁, h₂⟩
    exact h (h₁.trans h₂)

variable [DecidableEq I] {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- Membership of a weight space. -/
theorem mem_weightSpace_iff {ω : I → ℂˣ} {v : V} :
    v ∈ QuantumAffine.Borel.weightSpace C q V ω ↔
      ∀ i, QuantumAffine.Borel.k C q 1 i • v = (ω i : ℂ) • v := by
  simp [QuantumAffine.Borel.weightSpace]

/-- The weights of an object of category `O` lie below finitely many weights. -/
theorem exists_tops (hV : QuantumAffine.Borel.IsCategoryO C q V) :
    ∃ S : Finset (I → ℂˣ), ∀ ω, QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ →
      ∃ top ∈ S, Below C q ω top := by
  obtain ⟨S, hS⟩ := hV.2.2
  refine ⟨S, fun ω hω => ?_⟩
  obtain ⟨top, htop, n, rfl⟩ := hS ω hω
  exact ⟨top, htop, n, by rw [Finset.prod_inv_distrib, rootWeight_natCast, inv_mul_cancel_right]⟩

/-- An object of category `O` has finitely many weights above a given one. -/
theorem finite_setOf_below (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hV : QuantumAffine.Borel.IsCategoryO C q V) (ω : I → ℂˣ) :
    {ν | Below C q ω ν ∧ QuantumAffine.Borel.weightSpace C q V ν ≠ ⊥}.Finite := by
  obtain ⟨S, hS⟩ := exists_tops hV
  refine ((S.finite_toSet).biUnion fun μ _ => finite_setOf_between hC hq ω μ).subset ?_
  rintro ν ⟨hν, hne⟩
  obtain ⟨μ, hμ, hνμ⟩ := hS ν hne
  exact Set.mem_biUnion hμ ⟨hν, hνμ⟩

end GarsideBaxter.Borel
