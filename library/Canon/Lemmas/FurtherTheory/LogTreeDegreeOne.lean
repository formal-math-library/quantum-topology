/-
The tree part of degree one of the logarithm of the Kontsevich integral.
-/
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Kontsevich.Milnor.TreeLevelCompare
import Canon.Lemmas.Kontsevich.Milnor.TreePart
import Canon.Lemmas.Kontsevich.MilnorFiniteType.WordExists
import Canon.Lemmas.Tangle.TwoHelixMilnor

/-!
# The tree part of degree one is the linking matrix

The Milnor invariants of length two of a string link are the linking numbers of its strings. In
degree one the tree part of the logarithm of the Kontsevich integral, every string with the zero
framing, is half the sum of the chords between two colours with these coefficients.

## Main results

* `FreeGroup.intCast_wordCoeffL_singleton_magnus`: the coefficient of a single variable in the
  Magnus expansion of a word is the coefficient of the generator in its class of degree one.
* `FurtherTheory.LogTree.sub_half_sum_strandChord_mem_cyclePart`: the element of degree one with a
  given value of the Milnor map.
-/

open TensorProduct

namespace FreeGroup

variable {K : Type*} [Field K] [CharZero K] {X : Type*} [Fintype X] [DecidableEq X]

/-- The coefficient of a single variable in the Magnus expansion of a word is the coefficient of
the generator in its class of degree one, an exponent sum. -/
theorem intCast_wordCoeffL_singleton_magnus (i : X) (g : FreeGroup X) :
    ((FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList [i]) (magnus ℤ X g :
      GradedCompletion (FreeAlgebra.gradedPart ℤ X)) : ℤ) : K) =
      FreeLieAlgebra.genCoeff K i (lieClass K 1 g) := by
  classical
  have h1 := (leadsIn_one_sum (K := K) g).2.2
  have h2 : GradedCompletion.component (FreeAlgebra.gradedPart K X) 1
      (1 : GradedCompletion (FreeAlgebra.gradedPart K X)) = 0 := by
    rw [GradedCompletion.component_apply]
    simp
  have h3 : ∀ x : X, FreeAlgebra.ι K x = FreeAlgebra.basisFreeMonoid K X (FreeMonoid.of x) :=
    fun x => by rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  rw [map_sub, h2, sub_zero] at h1
  rw [← wordCoeffL_magnus_intCast K, FreeAlgebra.wordCoeffL_apply_of_length (d := 1) rfl, ← h1,
    lieClass_one_eq_sum, map_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, Finsupp.smul_apply, FreeLieAlgebra.genCoeff_of,
    FreeLieAlgebra.toFreeAlgebra_of, h3, Module.Basis.repr_self, Finsupp.single_apply]
  refine congrArg _ (if_congr ?_ rfl rfl)
  exact ⟨fun h => List.head_eq_of_cons_eq (congrArg FreeMonoid.toList h), fun h => by rw [h]; rfl⟩

end FreeGroup

namespace FurtherTheory.LogTree

open Jacobi

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

/-- Let the tree map take an element of degree one to the value of the Milnor map on the words
`w j`. Modulo diagrams with a cycle it is half the sum of the chords between the colours `i` and
`j`, with the exponent sum of the generator `i` in `w j` as coefficient. -/
theorem sub_half_sum_strandChord_mem_cyclePart
    {x : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ TangleSpace.degreePart K _ 1) {w : Fin m → FreeGroup (Fin m)}
    (h : treeMap K m x = FreeGroup.milnorMap K 1 w) :
    x - (1 / 2 : K) • ∑ i, ∑ j, FreeLieAlgebra.genCoeff K i (FreeGroup.lieClass K 1 (w j)) •
      TangleSpace.of K (fun _ : Fin m => SiteKind.asterisk) (SmallDiagram.strandChord i j) ∈
        TangleSpace.cyclePart K _ := by
  obtain ⟨r, -, hr⟩ := TangleSpace.exists_sum_strandChord_of_mem_degreePart_one K hx
  rw [treeMap_eq_of_sub_mem_cyclePart K m hr] at h
  -- the coefficients of the tensors `a_i ⊗ A_j` on both sides
  let φ : Fin m → Fin m → ((Fin m →₀ K) ⊗[K] FreeLieAlgebra K (Fin m) →ₗ[K] K) := fun i j =>
    TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (Finsupp.lapply i)
      (FreeLieAlgebra.genCoeff K j : FreeLieAlgebra K (Fin m) →ₗ[K] K))
  have hφ : ∀ i j (a : Fin m →₀ K) (ℓ : FreeLieAlgebra K (Fin m)),
      φ i j (a ⊗ₜ ℓ) = a i * FreeLieAlgebra.genCoeff K j ℓ := fun _ _ _ _ => rfl
  have hr2 : ∀ i j, r (i, j) + r (j, i) =
      FreeLieAlgebra.genCoeff K j (FreeGroup.lieClass K 1 (w i)) := by
    intro i j
    replace h := congrArg (φ i j) h
    rw [map_sum, map_sum, FreeGroup.milnorMap, map_sum] at h
    simp only [map_smul, treeMap_strandChord, map_add, hφ, FreeLieAlgebra.genCoeff_of] at h ⊢
    simp only [Finsupp.single_apply, Fintype.sum_prod_type, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rwa [Fintype.sum_eq_single j fun x hx => by simp only [if_neg hx, Finset.sum_const_zero],
      Fintype.sum_eq_single i fun x hx => by rw [if_pos rfl, if_neg hx], if_pos rfl,
      if_pos rfl] at h
  -- the chords do not depend on the order of their colours
  have hcomm : ∀ i j : Fin m, TangleSpace.of K (fun _ : Fin m => SiteKind.asterisk)
      (SmallDiagram.strandChord i j) = TangleSpace.of K (fun _ : Fin m => SiteKind.asterisk)
      (SmallDiagram.strandChord j i) := fun i j =>
    TangleSpace.of_iso (SmallDiagram.iso_strandChord_comm (fun _ => rfl) j i)
  have hsum : ∑ i, ∑ j, FreeLieAlgebra.genCoeff K i (FreeGroup.lieClass K 1 (w j)) •
      TangleSpace.of K (fun _ : Fin m => SiteKind.asterisk) (SmallDiagram.strandChord i j) =
      (2 : K) • ∑ i, ∑ j, r (i, j) •
        TangleSpace.of K (fun _ : Fin m => SiteKind.asterisk) (SmallDiagram.strandChord i j) := by
    simp only [← hr2, add_smul, Finset.sum_add_distrib, two_smul]
    rw [add_comm, Finset.sum_comm (f := fun i j => r (j, i) • TangleSpace.of K
      (fun _ : Fin m => SiteKind.asterisk) (SmallDiagram.strandChord i j))]
    simp only [hcomm]
  rw [hsum, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
  rwa [Fintype.sum_prod_type] at hr

end FurtherTheory.LogTree
