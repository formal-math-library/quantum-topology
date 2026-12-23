/-
The products of the winding classes of the three-torus with its Massey products of two classes.
-/
import Canon.Lemmas.Checks.FundamentalOrientation
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.ThreeTorus
import Canon.Lemmas.FurtherTheorems.TreeLevel.MasseyUnique
import Canon.FurtherTheorems.Hurewicz

/-!
# Triple products of the three-torus

For a free basis of the free group on the three coordinate loops of the three-torus, the values of
the products of a winding class with the products of two dual classes on the cube are the
coefficients of the commutator of the two other letters.

## Main results

* `FurtherTheorems.ThreeTorus.exists_isFundamentalClass_cubeClass`: the cube is a fundamental class.
* `FurtherTheorems.ThreeTorus.sum_kronecker_cupProduct_eq`: the triple products.
-/

open CategoryTheory Simplicial AlgebraicTopology Manifold
open scoped commutatorElement

namespace FurtherTheorems.ThreeTorus

attribute [local instance] FlatTorus.isPathConnected_torus

/-- The class of the cube is a fundamental class of the three-torus. -/
theorem exists_isFundamentalClass_cubeClass :
    ∃ o, Export.Manifold.IsFundamentalClass (n := 3) o cubeClass := by
  let Y : BordismB.ClosedOrientedManifold 3 :=
    { carrier := FlatTorus 3, orientation := FlatTorus.orientation 3 }
  obtain ⟨o, ho, -⟩ := Checks.FundamentalOrientation.existsUnique_rOrientation Y
  refine ⟨o, ?_⟩
  rwa [Y.fundamentalClass_eq_cycleClass (FlatTorus.isFundamentalCycle_cubeCycle 2)] at ho

/-- **The triple products of the three-torus.** -/
theorem sum_kronecker_cupProduct_eq {r : ℕ} {b : FreeGroupBasis (Fin r) (FreeGroup (Fin 3))}
    {Φ : Additive (Group.lowerCentralPiece (FreeGroup (Fin 3)) 1) ≃+
      FreeLieAlgebra.gradedPart ℤ (Fin r) 2} (hΦ : b.IsLieClassEquiv 1 Φ)
    {v : Fin r → singularCohomologyB ℤ (FlatTorus 3) ℤ 1}
    (hv : ∀ i j, singularCohomologyB.kronecker ℤ (FlatTorus 3) ℤ 1 (v i)
      (hurewicz 0 (.ofMul (loops (b j)))) = if i = j then 1 else 0)
    {m : (Fin 2 → Fin r) → singularCohomologyB ℤ (FlatTorus 3) ℤ 2}
    (hm : ∀ I, IsMasseyProduct (fun s => v (I s)) (m I)) (i : Fin 3)
    {y : Additive (Group.lowerCentralPiece (FreeGroup (Fin 3)) 1)}
    (hy : y.toMul.1 = QuotientGroup.mk ⁅FreeGroup.of (i + 1), FreeGroup.of (i + 2)⁆) :
    ∑ I, singularCohomologyB.kronecker ℤ (FlatTorus 3) ℤ 3
        (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) (windingClass i) (m I)) cubeClass •
          (List.ofFn fun s => FreeAlgebra.ι ℤ (I s)).prod =
      FreeLieAlgebra.toFreeAlgebra ℤ (Fin r) (Φ y) := by
  obtain ⟨ℓ, hℓ⟩ := EdgeLabel.exists_isLifting bijective_map_loops
  obtain ⟨K, hK⟩ := EdgeLabel.exists_hom_of_mem (F := FreeGroup (Fin 3)) (n := 1)
    fun σ : (TopCat.toSSet.obj (TopCat.of (FlatTorus 3))) _⦋2⦌ =>
      (Group.mk_mem_lowerCentralPiece_iff 1 _).2 (hℓ.2 σ)
  refine (TreeLevel.sum_kronecker_cupProduct_eq b le_rfl bijective_map_loops hΦ hℓ hK
    (fun i j => (congrArg _ (loopHomologyClass_eq_loopClass _).symm).trans
      ((hv i j).trans (if_congr eq_comm rfl rfl))) hm (boundary_coordTorusChain i)
    (isCapProduct_winding i)).trans ?_
  have h : K (FlatTorus.coordTorusChain i) = -y := Subtype.ext <|
    ((apply_coordTorusChain hK i).trans (mk_commutator_eq (mk_apply_edge hℓ.1 (i + 2))
      (mk_apply_edge hℓ.1 (i + 1)))).trans <| by
        rw [← commutatorElement_inv, QuotientGroup.mk_inv, ← hy]
        rfl
  rw [h, map_neg Φ, ← map_neg]
  exact congrArg _ (neg_neg _)

end FurtherTheorems.ThreeTorus
