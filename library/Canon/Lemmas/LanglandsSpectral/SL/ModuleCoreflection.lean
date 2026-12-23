import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.LanglandsSpectral.SL.FibreOverInitial

/-!
# Forgetting to complexes

The ground ring is initial among semifree algebras, so restriction of scalars to it is a map from
the family of modules to the complexes, over pointed finite sets, with a transformation to the
identity whose components are Cartesian quasi-isomorphisms.

## Main results

* `LanglandsSpectral.exists_moduleCoreflection`: the map and the transformation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- Restriction of scalars to the ground ring, over pointed finite sets, with its transformation
to the identity. -/
theorem exists_moduleCoreflection :
    ∃ (G : moduleFamily k ⟶ (Vect k : SSet.{u + 1}))
      (H : moduleFamily k ⊗ Δ[1] ⟶ moduleFamily k),
      ι₀ ≫ H = G ≫ (Mod (algebraVertex (groundSemifree k))).ι ∧ ι₁ ≫ H = 𝟙 _ ∧
        H ≫ moduleFamilyToNFin k = fst _ _ ≫ moduleFamilyToNFin k ∧
          ∀ x, SSet.IsCartesianEdge (moduleFamilyProj k) (homotopyTrace H x) ∧
            IsQuasiIsoEdge (homotopyTrace H x) := by
  have : InnerFibration (lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)) :=
    innerFibration_moduleFamilyProj k
  refine exists_cartesian_coreflection (isStronglyInitial_groundSemifree k) IsQuasiIsoEdge
    fun x => ?_
  let Y := tupleOf x
  have hx : tupleVertex Y = x :=
    (CoherentNerve.eq_vertexOf_obj.{u} (C := (moduleTuples k).Obj) x).symm
  obtain ⟨e, h₁, h₂, h₀, h₃, h₄⟩ := exists_cartesianEdge_restriction (R := groundSemifree k) Y
    (fromGround Y.alg.1)
  refine ⟨e, ?_, h₀.trans hx, h₂.trans ?_, h₃, h₄⟩
  · exact (δ_naturality_apply (moduleFamilyToAlgebra k) 1 e).trans
      ((congrArg ((DGAlgebra k).δ 1) h₁).trans
        (algebraEdge (R := groundSemifree k) (fromGround Y.alg.1)).src_eq)
  · rw [← hx]
    refine Eq.trans ?_ (congrArg ((NFin.{u + 1}).σ 0)
      (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k) 0
        (ComposableArrows.mk₀ Y))).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end LanglandsSpectral
