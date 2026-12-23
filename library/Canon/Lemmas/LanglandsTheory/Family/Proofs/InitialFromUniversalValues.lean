import Canon.Lemmas.LanglandsTheory.Family.CrossingUniversal
import Canon.Lemmas.LanglandsTheory.Family.GlobalFromLifts
import Canon.Lemmas.LanglandsTheory.Family.InitialEdgeOfBoxes
import Canon.Lemmas.LanglandsTheory.Family.Proofs.ModuleSectionsInitial
import Canon.Lemmas.LanglandsTheory.Family.SectionPushes
import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites

/-!
# Edges with universal values are initial

For families of modules over a field of characteristic zero on spaces over operations, an output
with a universal value has a strongly initial crossing, so an edge with universal values at all
outputs is initial.

## Main results

* `LanglandsTheory.isBoxInitial_of_isUniversalValue`
* `LanglandsTheory.isInitialGlobalEdge_of_isUniversalGlobalEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry Limits DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

section Parts

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {σ : ComposableArrows O 1}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {s : partPoints ω σ ⟶ moduleFamily k}

/-- **An output with a universal value has a strongly initial crossing.** -/
theorem isBoxInitial_of_isUniversalValue (hW : leftFibrations (lift ω β))
    (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) (c : Fin (π.obj (σ.obj 1)).card)
    (hu : IsUniversalValue hs (pushHom c) (𝟙 _)) :
    IsBoxInitial β (moduleFamilyProj k) s c := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨x, y, θ, hy, hyn, hθ, hθp, hθu⟩ := exists_crossing_isUniversalOver
    (isCoCartesianFibration_moduleFamilyProj k) hW hs c hu
  refine ⟨x, y, θ, hy, hyn, hθ, hθp, isStronglyInitial_arrowVertex_moduleSections (toOutput ω c)
    (toOutput_base ω β c) (toFinPtd_endPart c) θ ?_ hθu⟩
  refine (hθp.trans (yonedaEquiv_partsPositions _)).trans ?_
  obtain ⟨e, he⟩ := toFinPtd_map_of_eq (endHom c) rfl rfl
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [show pushHom c = crossHom c ≫ endHom c from
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _, Functor.map_comp, he]
  exact ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)))).symm

end Parts

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **A global edge with universal values at its outputs is initial.** -/
theorem isInitialGlobalEdge_of_isUniversalGlobalEdge
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (e : (globalHeckeSheaves χ hχ) _⦋1⦌)
    (he : IsUniversalEdge (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      e) :
    IsInitialGlobalEdge χ hχ e := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hW := leftFibrations_globalOperations χ hχ hG
  exact isInitialEdge_of_isBoxInitial hW (isCoCartesianFibration_moduleFamilyProj k)
    (hasPartitionExtensions_moduleFamilyProj k) e fun c =>
      isBoxInitial_of_isUniversalValue hW e.2.2 c (he c)

end LanglandsTheory

end
