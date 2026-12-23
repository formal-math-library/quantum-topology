import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveFamily
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Sections
import Canon.Lemmas.Links3.InfinityCat.DeltaAlgebraVertex
import Canon.Other.Proofs.HigherCategory.Morita.Pointed
import Canon.Published3.InfinityCat.DeltaAlgebraMap

/-!
# `E_n`-algebras in diagrams of quasicategories

For a diagram of quasicategories on `(Δᵒᵖ)ⁿ` the proofs take an `E_n`-algebra to be a section of the
relative nerve.  These sections are the vertices of the official simplicial set of algebras.  A map
of diagrams induces a lax monoidal functor, and pushing an algebra forward along the map of diagrams
is taking its image under this functor.

## Main definitions

* `Published3.Links.EnAlgebras.vertexEquiv`: the algebras correspond.

## Main results

* `Published3.Links.EnAlgebras.isDeltaAlg_mapNat`: the lax monoidal functor of a map of diagrams.
* `Published3.Links.EnAlgebras.vertexEquiv_map`: the images of an algebra agree.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open HigherCat.Bridge (diagramBase downFunctor mapNat_diagramBase)
open Canon (EnAlgebra MultiSimplex NerveSection relativeNerve)
open Canon.RelativeNerve (isCocartesianEdge_mapNat mapNat sectionEquiv sectionEquiv_comp_mapNat)

noncomputable section

namespace Published3.Links.EnAlgebras

variable {n : ℕ} {F F' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The chains of objects of `(Δᵒᵖ)ⁿ` in the two universes. -/
def chainIso (n : ℕ) :
    NDelta.{u} n ≅ SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex n)ᵒᵖ) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨x ⋙ (downFunctor n).op⟩
      invFun := fun y => y.down ⋙ (DeltaN.lift.{u} n).op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

/-- The map to the relative nerve given by a section over the base. -/
def sectionMap (s : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) F) :
    NDelta.{u} n ⟶ relativeNerve F :=
  (chainIso n).hom ≫ (sectionEquiv s).1

/-- A section is determined by its map. -/
theorem sectionMap_injective : Function.Injective (sectionMap (F := F)) := fun _ _ h =>
  sectionEquiv.injective (Subtype.ext ((cancel_epi _).1 h))

/-- Every map over the base to the relative nerve comes from a section. -/
theorem exists_sectionMap_eq {A : NDelta.{u} n ⟶ relativeNerve F}
    (hA : A ≫ diagramBase F = 𝟙 (NDelta.{u} n)) : ∃ s, sectionMap s = A := by
  refine ⟨sectionEquiv.symm ⟨(chainIso n).inv ≫ A, fun m x => ?_⟩, ?_⟩
  · exact congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len => y ⋙ (downFunctor n).op)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA m) ((chainIso n).inv.app m x))
  · rw [sectionMap, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

/-- The map of a section pushed forward is the composite with the map of relative nerves. -/
theorem sectionMap_push (s : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) F) (φ : F ⟶ F') :
    sectionMap (s.push φ) = sectionMap s ≫ mapNat φ := by
  rw [sectionMap, ← sectionEquiv_comp_mapNat, sectionMap, Category.assoc]

variable [∀ c, Quasicategory (F.obj c)] [∀ c, Quasicategory (F'.obj c)]

/-- A map of diagrams of quasicategories induces a lax monoidal functor of the relative nerves. -/
theorem isDeltaAlg_mapNat (φ : F ⟶ F') :
    IsDeltaAlg (diagramBase F) (diagramBase F') (mapNat φ) :=
  ⟨mapNat_diagramBase φ, fun _ he _ => (isCoCartesianEdge_diagramBase_iff _).2
    (isCocartesianEdge_mapNat φ ((isCoCartesianEdge_diagramBase_iff _).1 he))⟩

/-- The map of a section is an official algebra exactly when the section is an `E_n`-algebra. -/
theorem isDeltaAlg_sectionMap_iff (s : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) F) :
    IsDeltaAlg (𝟙 (NDelta.{u} n)) (diagramBase F) (sectionMap s) ↔
      s.PreservesCocartesian (MultiSimplex.inert n) :=
  ⟨fun h e _ he => (isCocartesianEdge_ofSectionApp_iff s e).1
      ((isCoCartesianEdge_diagramBase_iff _).1 (h.2 (e ⋙ (DeltaN.lift.{u} n).op)
        (isCoCartesianEdge_id _) ((DeltaN.isInert_iff_multiSimplex _).2 he))),
    fun h => ⟨rfl, fun e _ he => (isCoCartesianEdge_diagramBase_iff _).2
      ((isCocartesianEdge_ofSectionApp_iff s (e ⋙ (downFunctor n).op : ComposableArrows _ 1)).2
        (h _ (isStronglyCocartesian_id _) ((DeltaN.isInert_iff_multiSimplex _).1 he)))⟩⟩

/-- The `E_n`-algebras are the vertices of the official simplicial set of algebras. -/
def vertexEquiv :
    EnAlgebra F ≃ (DeltaAlg (𝟙 (NDelta.{u} n)) (diagramBase F) : SSet.{u}) _⦋0⦌ :=
  Equiv.ofBijective (fun A => deltaAlgVertex ((isDeltaAlg_sectionMap_iff A.1).2 A.2))
    ⟨fun _ _ h => Subtype.ext (sectionMap_injective (eq_of_deltaAlgVertex_eq h)), fun x => by
      obtain ⟨A, hA, rfl⟩ := exists_deltaAlgVertex_eq x
      obtain ⟨s, rfl⟩ := exists_sectionMap_eq hA.1
      exact ⟨⟨s, (isDeltaAlg_sectionMap_iff s).1 hA⟩, rfl⟩⟩

/-- **Images of algebras.** Pushing an `E_n`-algebra forward along a map of diagrams of
quasicategories is taking its image under the official map of simplicial sets of algebras. -/
theorem vertexEquiv_map (A : EnAlgebra F) (φ : F ⟶ F') :
    vertexEquiv (A.map φ) =
      (deltaAlgMap (𝟙 (NDelta.{u} n)) (isDeltaAlg_mapNat φ)).app _ (vertexEquiv A) :=
  Subtype.ext (congrArg (homVertexEquiv _ _) (sectionMap_push A.1 φ))

end Published3.Links.EnAlgebras
