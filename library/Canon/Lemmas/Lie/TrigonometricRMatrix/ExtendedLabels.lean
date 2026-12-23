import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric
import Mathlib.Algebra.Lie.Weights.IsSimple
import Canon.Lemmas.Lie.TrigonometricRMatrix.HighestRoot

/-!
# The labels of the extended diagram

Let `θ` be a root of maximal height of an irreducible root system. Its coordinates in the simple
roots are positive. Hence the simple roots and `-θ` satisfy one relation up to a factor, any
proper subset of them is linearly independent and no difference of two of them is a root. In
particular neither set of labels of a Belavin-Drinfeld triple contains every label and both are
independent.

## Main results

* `LieAlgebra.BelavinDrinfeld.repr_highest_ne_zero`: the support of the highest root.
* `LieAlgebra.BelavinDrinfeld.eq_zero_of_sum_extendedSimpleRoot`: the relations of the labels.
* `LieAlgebra.BelavinDrinfeld.sub_extendedSimpleRoot_notMem_range`: differences of labels.
* `LieAlgebra.BelavinDrinfeldTriple.exists_notMem_source`: a label outside the first set.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}

/-- The roots of the labels of the extended diagram. -/
def labelIndex (b : (rootSystem H).Base) (θ : H.root) (o : Option b.support) : H.root :=
  o.elim ((rootSystem H).reflectionPerm θ θ) fun γ ↦ γ.1

theorem root_labelIndex {hθ : ∀ β : H.root, b.height β ≤ b.height θ} (o : Option b.support) :
    (rootSystem H).root (labelIndex b θ o) = extendedSimpleRoot b θ hθ o :=
  match o with
  | none => (rootSystem H).root_reflectionPerm θ θ |>.trans
      (RootPairing.reflection_apply_self _ _)
  | some _ => rfl

variable (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
include hθ

theorem one_le_height_highest : 1 ≤ b.height θ :=
  b.isPos_iff.mp (isPos_of_forall_height_le hθ)

/-- Adding a simple root to the highest root does not give a root. -/
theorem highest_add_simple_notMem_range (γ : b.support) :
    (rootSystem H).root θ + simpleRoot b γ ∉ Set.range (rootSystem H).root := by
  rintro ⟨k, hk⟩
  have := b.height_add (i := θ) (j := γ.1) hk
  rw [b.height_one_of_mem_support γ.2] at this
  linarith [hθ k]

/-- The highest root has all simple roots in its support. -/
theorem repr_highest_ne_zero (γ : b.support) :
    b.toWeightBasis.repr ((rootSystem H).root θ) γ ≠ 0 := by
  rw [← rootCoef_cast]
  have := one_le_rootCoef_highest hθ γ
  exact Int.cast_ne_zero.mpr (by omega)

/-- A relation of the labels with one coefficient zero is trivial. -/
theorem eq_zero_of_sum_extendedSimpleRoot (c : Option b.support → ℂ)
    (hsum : ∑ o, c o • extendedSimpleRoot b θ hθ o = 0) {o₀ : Option b.support} (h0 : c o₀ = 0) :
    c = 0 := by
  classical
  have key : ∀ j : b.support,
      c (some j) = c none * b.toWeightBasis.repr ((rootSystem H).root θ) j := by
    intro j
    have h := congrArg (fun v ↦ b.toWeightBasis.repr v j) hsum
    simp only [Fintype.sum_option, extendedSimpleRoot, Option.elim_none, Option.elim_some,
      smul_neg, map_add, map_neg, map_sum, map_smul, map_zero, Finsupp.add_apply,
      Finsupp.neg_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.zero_apply] at h
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by
        rw [simpleRoot, b.toWeightBasis_repr_root, Finsupp.single_eq_of_ne hk.symm, mul_zero])
        (by simp)] at h
    rw [simpleRoot, b.toWeightBasis_repr_root, Finsupp.single_eq_same, mul_one] at h
    linear_combination h
  have hnone : c none = 0 := by
    cases o₀ with
    | none => exact h0
    | some j =>
      exact (mul_eq_zero.mp ((key j).symm.trans h0)).resolve_right (repr_highest_ne_zero hθ j)
  funext o
  cases o with
  | none => exact hnone
  | some j => rw [key, hnone, zero_mul]; rfl

/-- A proper subset of the labels is linearly independent. -/
theorem linearIndependent_extendedSimpleRoot {s : Finset (Option b.support)}
    (hs : ∃ o, o ∉ s) : LinearIndependent ℂ fun γ : s ↦ extendedSimpleRoot b θ hθ γ := by
  classical
  obtain ⟨o₀, ho₀⟩ := hs
  refine Fintype.linearIndependent_iff.mpr fun c hc γ ↦ ?_
  let c' : Option b.support → ℂ := fun o ↦ if h : o ∈ s then c ⟨o, h⟩ else 0
  have h' := eq_zero_of_sum_extendedSimpleRoot hθ c' ?_ (o₀ := o₀) (by simp [c', ho₀])
  · simpa [c'] using congrFun h' γ.1
  rw [← hc, ← Finset.sum_subset (Finset.subset_univ s) (fun o _ ho ↦ by simp [c', ho]),
    ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun o _ ↦ by simp [c']

/-- The labels are distinct roots and no difference of two of them is a root. -/
theorem sub_extendedSimpleRoot_notMem_range {o o' : Option b.support} (h : o ≠ o') :
    extendedSimpleRoot b θ hθ o - extendedSimpleRoot b θ hθ o' ∉ Set.range (rootSystem H).root := by
  rcases o with _ | i <;> rcases o' with _ | j
  · exact absurd rfl h
  · rintro ⟨k, hk⟩
    refine highest_add_simple_notMem_range hθ j
      ⟨(rootSystem H).reflectionPerm k k, ?_⟩
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hk]
    simp [extendedSimpleRoot, add_comm]
  · simpa [extendedSimpleRoot, add_comm] using highest_add_simple_notMem_range hθ i
  · exact b.sub_notMem_range_root i.2 j.2

theorem extendedSimpleRoot_injective : Function.Injective (extendedSimpleRoot b θ hθ) := by
  let := (rootSystem H).indexNeg
  have key : ∀ j : b.support, simpleRoot b j ≠ -(rootSystem H).root θ := by
    intro j hj
    refine (RootPairing.Base.IsPos.neg_iff_not b θ).mp ?_ (isPos_of_forall_height_le hθ)
    rw [show -θ = j.1 from (rootSystem H).root.injective (by
      rw [RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self, ← hj]; rfl)]
    exact RootPairing.Base.isPos_of_mem_support j.2
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h.symm (key j)
  · exact absurd h (key i)
  · exact congrArg some (Subtype.ext ((rootSystem H).root.injective h))

end LieAlgebra.BelavinDrinfeld

namespace LieAlgebra.BelavinDrinfeldTriple

variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V] {Φ : LinearMap.BilinForm K V}
  {α : ι → V} (T : BelavinDrinfeldTriple Φ α)

/-- The first set of labels of a triple is proper. -/
theorem exists_notMem_source [Nonempty ι] : ∃ o, o ∉ T.source := by
  by_contra! h
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨k, c, -, -, hout⟩ := T.nilpotent ⟨o, h o⟩
  exact hout (h _)

/-- The second set of labels of a triple is proper. -/
theorem exists_notMem_target [Nonempty ι] : ∃ o, o ∉ T.target := by
  by_contra! h
  obtain ⟨o, ho⟩ := T.exists_notMem_source
  have hsurj : Function.Surjective fun γ : T.source ↦ ((T.map γ : ι)) := fun p ↦
    ⟨T.map.symm ⟨p, h p⟩, by simp⟩
  have : Finite ι := Finite.of_surjective _ hsurj
  have hbij : Function.Bijective (Subtype.val : T.source → ι) :=
    Subtype.val_injective.bijective_of_nat_card_le (Nat.card_le_card_of_surjective _ hsurj)
  obtain ⟨⟨p, hp⟩, rfl⟩ := hbij.2 o
  exact ho hp

end LieAlgebra.BelavinDrinfeldTriple

end
