/-
Anomalous theories with values in vector spaces are symmetric monoidal.
-/
import Canon.Bordism.Higher.DBrane
import Canon.Lemmas.Checks.StateSpaceProduct.BraidedReading
import Canon.Lemmas.FurtherNotions.AnomalousTheory.GammaMonoidal
import Canon.Lemmas.PrTensor.UnitTransformation
import Canon.FurtherNotions.AnomalousTheory

/-!
# Anomalous theories in vector spaces are symmetric monoidal

An anomalous theory is a map of functors out of Segal's category, and for a target with a
presentation as `BrTens` its values are read as vector spaces.  The functor that results turns
disjoint unions of filled surfaces into tensor products, and is symmetric monoidal.

* `Supplements.nonempty_gammaMonoidal_linearTheory`: the symmetric monoidal structure.
* `Supplements.nonempty_gammaMonoidal_valueEndofunctor_two`: the same for the values at closed
  2-morphisms of a theory with values in a model of `Tens`.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open Bundle PrTensor FurtherNotions Checks.StateSpaceProduct
open scoped Manifold

namespace Supplements

/-- Let `N` label the closed cells of the resolution of a symmetric monoidal target by a category
`C` with an operation `m`, and `V` read `C` in modules, with the unit of `m` free on a generator of
which all elements are images.  Then a map of functors out of `Γ` to these closed cells, read in
modules, is symmetric monoidal. -/
theorem nonempty_gammaMonoidal_map_comp {k : ℕ}
    {A F : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + k)} {C : Type*} [Category* C]
    {m : C × C ⥤ C} {K : Type u} [CommRing K]
    (hA : IsSymmetricMonoidal A) (e : (A.obj (0 : ℕ)).Obj)
    (N : C ⥤ hoCat (closedCells k (n := 1) (symmMonoidalFun.resolution A))) [iN : N.IsEquivalence]
    (h : IsMultiplicative (closedCellsGamma k (symmMonoidalFun.resolution A))
      (onClosedCells N.inv) m)
    (u : C) (hu : ∀ c, Nonempty (m.obj (u, c) ≅ c))
    (V : C ⥤ ModuleCat.{u} K) (hV : Nonempty (m ⋙ V ≅ V.prod V ⋙ tensor (ModuleCat.{u} K)))
    (ε : 𝟙_ (ModuleCat.{u} K) ≅ V.obj u)
    (hε : ∀ (c : C) (v : V.obj c), ∃ f : u ⟶ c, V.map f (ε.hom (1 : K)) = v)
    (α : closedCellsGamma k (n := 1) F ⟶
      closedCellsGamma k (n := 1) (symmMonoidalFun.resolution A)) :
    Nonempty (GammaMonoidal (E := closedCellsGamma k F)
      (hoCat.map (X := closedCells k (n := 1) F)
        (Y := closedCells k (n := 1) (symmMonoidalFun.resolution A)) (α.app (1 : ℕ)) ⋙
          N.inv ⋙ V)) := by
  have hE := isSymmetricMonoidal_closedCellsGamma_resolution hA e
  let E : SegalGamma ⥤ NUpleSimplicialSpace.{v} (0 + 1) :=
    closedCellsGamma k (symmMonoidalFun.resolution A)
  let _ : MonoidalCategory (hoCat (E.obj (1 : ℕ))) := (hoSymmMonoidal hE).1
  let _ : SymmetricCategory (hoCat (E.obj (1 : ℕ))) := (hoSymmMonoidal hE).2
  obtain ⟨hI⟩ : Nonempty (InducedComparisons E) := hoSymmMonoidal_nonempty_comparisons hE
  let U : hoCat (E.obj (1 : ℕ)) ⥤ C := N.inv
  have iU : U.IsEquivalence := inferInstanceAs N.inv.IsEquivalence
  obtain ⟨hU⟩ := nonempty_braided_of_isMultiplicative hI (U := U) h u hu V hV ε hε
  exact ⟨((GammaMonoidal.ofInducedComparisons hI).precomp α).comp (U ⋙ V)⟩

/-- The values of a field theory at closed cells, read in modules in two steps, are symmetric
monoidal if the map of functors out of `Γ` that gives them is. -/
theorem nonempty_gammaMonoidal_closedCellsValue_comp {k : ℕ}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + k)} {C : Type*} [Category* C]
    {K : Type u} [CommRing K] (Z : (symmMonoidalFun F A).Obj)
    (W : hoCat (closedCells k (n := 1) (symmMonoidalFun.resolution A)) ⥤ C)
    (V : C ⥤ ModuleCat.{u} K)
    (h : Nonempty (GammaMonoidal (E := closedCellsGamma k F)
      (hoCat.map (X := closedCells k (n := 1) F)
        (Y := closedCells k (n := 1) (symmMonoidalFun.resolution A))
        ((closedCellsGammaMap k (symmMonoidalFun.strictify Z)).app (1 : ℕ)) ⋙ W ⋙ V))) :
    Nonempty (GammaMonoidal (E := closedCellsGamma k F)
      (onClosedCells (A := F) (hoCat.map (symmMonoidalFun.closedCellsValue k Z) ⋙ W) ⋙ V)) :=
  h

section Presentation

open BrTensPresentation

variable {k : Type u} [Field k] {S : SubBrTens k} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}

/-- A map of functors out of `Γ` to the closed 3-morphisms of a model of `BrTens`, read in vector
spaces, is symmetric monoidal. -/
theorem nonempty_gammaMonoidal_map_comp_evalAtField (hP : IsStrictAtUnitTwo P e)
    (α : closedCellsGamma 3 (n := 1) F ⟶
      closedCellsGamma 3 (n := 1) (symmMonoidalFun.resolution A)) :
    haveI := isEquivalence_unitLoops hP
    Nonempty (GammaMonoidal (E := closedCellsGamma 3 F)
      (hoCat.map (X := closedCells 3 (n := 1) F)
        (Y := closedCells 3 (n := 1) (symmMonoidalFun.resolution A)) (α.app (1 : ℕ)) ⋙
          (unitLoops hP).inv ⋙ evalAtField)) := by
  have iN : (unitLoops hP).IsEquivalence := isEquivalence_unitLoops hP
  refine nonempty_gammaMonoidal_map_comp (k := 3) (A := A) (iN := iN) P.symmetricMonoidal e
    (unitLoops hP) (isMultiplicative_unitLoops_inv_three hP)
    (idEndofunctor S) (fun c => ?_) evalAtField (nonempty_endofunctorComp_evalAtField_iso S)
    (Iso.refl _) (fun c v => ?_) α
  · exact ⟨InducedCategory.isoMk (Bicategory.leftUnitor c.1)⟩
  · obtain ⟨η, hη⟩ := exists_evalAtField_map_one c.1.toHom v
    exact ⟨⟨η⟩, hη⟩

set_option maxHeartbeats 1000000 in
/-- The values of a field theory at closed 3-morphisms, read in vector spaces, form a symmetric
monoidal functor. -/
theorem nonempty_gammaMonoidal_valueEndofunctor (hP : IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) :
    Nonempty (GammaMonoidal (E := closedCellsGamma 3 (n := 1) F)
      (valueEndofunctor hP Z ⋙ evalAtField)) :=
  haveI : (unitLoops hP).IsEquivalence := isEquivalence_unitLoops hP
  nonempty_gammaMonoidal_closedCellsValue_comp (k := 3) (F := F) (A := A) Z (unitLoops hP).inv
    evalAtField (nonempty_gammaMonoidal_map_comp_evalAtField hP
      (closedCellsGammaMap 3 (symmMonoidalFun.strictify Z)))

end Presentation

section Tens

open TensPresentation

variable {k : Type u} [Field k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {P : TensPresentation k A} {e : (A.obj (0 : ℕ)).Obj}

/-- The values of a field theory at closed 2-morphisms, read in vector spaces, form a symmetric
monoidal functor. -/
theorem nonempty_gammaMonoidal_valueEndofunctor_two (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun F A).Obj) :
    Nonempty (GammaMonoidal (E := closedCellsGamma 2 (n := 1) F)
      (valueEndofunctor hP Z ⋙ evalAtField)) := by
  have iN : (unitLoops hP).IsEquivalence := isEquivalence_unitLoops hP
  refine nonempty_gammaMonoidal_closedCellsValue_comp (k := 2) (F := F) (A := A) Z
    (unitLoops hP).inv evalAtField ?_
  exact nonempty_gammaMonoidal_map_comp (k := 2) (A := A) (iN := iN) P.symmetricMonoidal e
    (unitLoops hP) (isMultiplicative_unitLoops_inv_two hP) (𝟙 (unitBimod k))
    (fun c => ⟨Bicategory.leftUnitor c⟩) evalAtField
    (nonempty_evalUnit_iso (BrTensCat.vect k).toTensCat) (Iso.refl _)
    (fun c v => exists_evalAtField_map_one c v)
    (closedCellsGammaMap 2 (symmMonoidalFun.strictify Z))

end Tens

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  {S : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj}
  {k : Type} [Field k] {T : SubBrTens k} {Q : BrTensPresentation T B}

set_option maxHeartbeats 1000000 in
/-- The anomalous theory of a boundary condition, with values in vector spaces, is symmetric
monoidal. -/
theorem nonempty_gammaMonoidal_linearTheory (hQ : Q.IsStrictAtUnit)
    (R : {R : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj //
      IsDBrane R S}) :
    Nonempty (GammaMonoidal
      (E := closedCellsGamma 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4))
      (BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) R.1 ⋙
        BrTensPresentation.evalAtField)) :=
  nonempty_gammaMonoidal_valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) R.1

end Supplements
