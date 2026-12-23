import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsTheory.Spherical.ConstantEdge
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.Restriction

/-!
# The empty diagram of points

Sheaves with homology in different degrees are not equivalent, while the limit over the empty
diagram has one object.  So restriction to it is not an equivalence, unless every algebra of a point
is acyclic.

## Main results

* `FurtherNotions.homologyVanishes_of_invertibleEdge`
* `FurtherNotions.not_isEquivalence_diagramRestriction_of_isEmpty`
* `FurtherNotions.not_isEquivalence_diagramRestriction_point`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)

/-- The module at a dg point, as a map to the family of modules. -/
theorem exists_valueMap (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ φ : (Prestack.QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k,
      φ ≫ moduleFamilyToAlgebra k = SSet.const ((Prestack.dgPoints.algebra Y).app _ y) ∧
      φ ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) ∧
      ∀ F, tupleOf (φ.app _ F) = Prestack.valueTuple Y F y := by
  let v := (Prestack.dgPoints.algebra Y).app _ y
  have h : (DerivedGeometry.Mod v).ι ≫ moduleFamilyToAlgebra k = SSet.const v := fibre_ι_comp _ _
  refine ⟨Prestack.underlyingEvaluation Y y ≫ (underlying (modProj v)).ι ≫
    (DerivedGeometry.Mod v).ι, ?_, ?_, fun F => rfl⟩
  · rw [Category.assoc, Category.assoc, h, SSet.comp_const, SSet.comp_const]
  · rw [Category.assoc, Category.assoc, ← modProj, fibre_ι_comp, SSet.comp_const]

/-- Equivalent sheaves have homology in the same degrees. -/
theorem homologyVanishes_of_invertibleEdge [Quasicategory (Prestack.QCoh Y : SSet.{u + 1})]
    {F F' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : Edge F F') (he : IsInvertibleEdge e)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) {n : ℤ}
    (h : ∀ a, ((Prestack.valueTuple Y F y).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((Prestack.valueTuple Y F' y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨φ, h₁, h₂, hφ⟩ := exists_valueMap Y y
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  rw [← hφ] at h ⊢
  exact LanglandsTheory.homologyVanishes_of_constantEdge (e.map φ)
    (isCoCartesianEdge_of_invStruct _ ⟨(I.map φ).ofEq rfl⟩)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e.edge).trans
      (SSet.const_app_one _ _))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) e.edge).trans
      (SSet.const_app_one _ _)) h

/-- **The empty diagram** does not determine the sheaves on a prestack with a point over an algebra
that is not acyclic. -/
theorem not_isEquivalence_diagramRestriction_of_isEmpty {K : SSet.{u + 1}} (a : K ⟶ Y.points)
    [∀ d, IsEmpty (K.obj d)] (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hy : ∀ e ∈ (algebraOf ((Prestack.dgPoints.algebra Y).app _ y)).1.obj.deg 1,
      (algebraOf ((Prestack.dgPoints.algebra Y).app _ y)).1.obj.d e ≠ 1) :
    ¬ InfinityCat.IsEquivalence (Prestack.diagramRestriction Y a) := by
  rintro ⟨h, -, G, hG, -⟩
  have hsub : Subsingleton ((Prestack.diagramModules Y a) _⦋0⦌) := by
    refine ⟨fun b c => Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
    · apply (homVertexEquiv _ _).symm.injective
      ext d p
      exact isEmptyElim p.1.1.1.1
    · exact ((vertex_mem_fibre_iff _ _ _).1 b.2).trans ((vertex_mem_fibre_iff _ _ _).1 c.2).symm
  obtain ⟨e₀, he₀⟩ := hG.symm.exists_edge (Prestack.freeSheaf Y 0)
  obtain ⟨e₁, he₁⟩ := hG.exists_edge (Prestack.freeSheaf Y 1)
  refine Prestack.not_homologyVanishes_freeSheaf Y 0 y hy
    (homologyVanishes_of_invertibleEdge Y e₀ he₀ y ?_)
  have h₁ := homologyVanishes_of_invertibleEdge Y e₁ he₁ y
    (Prestack.homologyVanishes_freeSheaf_of_lt Y 1 y Int.zero_lt_one)
  have h₂ : (Prestack.diagramRestriction Y a ≫ G).app _ (Prestack.freeSheaf Y 1) =
      (Prestack.diagramRestriction Y a ≫ G).app _ (Prestack.freeSheaf Y 0) :=
    congrArg (G.app _) (Subsingleton.elim _ _)
  rwa [h₂] at h₁

/-- The empty diagram does not determine the sheaves on the point over a nonzero ring. -/
theorem not_isEquivalence_diagramRestriction_point [Nontrivial k] {K : SSet.{u + 1}}
    (a : K ⟶ (Prestack.point k).points) [∀ d, IsEmpty (K.obj d)] :
    ¬ InfinityCat.IsEquivalence (Prestack.diagramRestriction (Prestack.point k) a) :=
  not_isEquivalence_diagramRestriction_of_isEmpty _ a
    ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩ fun e he h => by
    obtain rfl := eq_zero_of_mem_groundDeg k one_ne_zero he
    exact zero_ne_one (α := k) ((map_zero _).symm.trans h)

end FurtherNotions
