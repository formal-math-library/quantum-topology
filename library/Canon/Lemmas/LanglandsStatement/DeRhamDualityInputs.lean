import Canon.Lemmas.ClassicalLanglands.SixOperations.PointDualCommutes
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicAssembly
import Canon.Lemmas.LanglandsStatement.DeRhamDualityHolonomic

/-!
# Poincaré duality from the facts behind the six operations

Poincaré duality on smooth proper schemes follows from four facts: Kashiwara's adjunction and
duality along closed immersions, composition of direct images along graphs, and duality commuting
with inverse images along maps smooth of pure relative dimension.

## Main results

* `LanglandsStatement.hasNatDuality_structureModule_of_inputs`
* `LanglandsStatement.bijective_deRhamRestriction_univ_of_inputs`
* `LanglandsStatement.hasNatDuality_structureModuleOfDim_of_isProper`: the duality `O_n → O_n[2n]`.
* `LanglandsStatement.bijective_deRhamRestriction_univ_of_isProper`: for any smooth proper scheme,
  such as a lattice ambient.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory
  ClassicalLanglands.ProperComparison Opposite

universe u w

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (X : SmoothVariety k) [IsProper X.obj.hom]
  (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    ∃ adj : P.holPush g ⊣ P.holPull g, IsIso adj.unit)
  (closedDual : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y))
  (graphComp : ∀ {X Y Z : SmoothVariety k} (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)),
    IsClosedImmersion (toSchemeHom g) →
    Nonempty (P.holPush g ⋙ P.holPush (pullbackSnd (toPoint Y) (toPoint Z)) ≅
      P.holPush (g ≫ pullbackSnd (toPoint Y) (toPoint Z))))
  (smoothDual : ∀ {U V : SmoothVariety k} (f : U ⟶ V) (d : ℕ),
    SmoothOfRelativeDimension d (toSchemeHom f) →
    Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
      (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj))

omit [IsProper X.obj.hom] in
include closedAdj closedDual graphComp smoothDual in
/-- The inputs of Poincaré duality follow from the four facts. -/
theorem nonempty_dualityInputs : Nonempty (HolonomicInputs P) ∧
    (∀ Y : SmoothVariety k, Nonempty
      (P.holBang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
        P.holPush (pullbackSnd (toPoint lineVariety) (toPoint Y)))) ∧
    Nonempty (PointDualCommutes X) := by
  have hcomm : ∀ X Y : SmoothVariety k, Nonempty (HolonomicPreservation.ProjectionDual.{w} X Y) :=
    fun X Y => P.nonempty_projectionDual X Y smoothDual
  have starAdj := P.nonempty_starAdjunction smoothDual closedDual graphComp
  obtain ⟨I⟩ := nonempty_holonomicInputs closedAdj closedDual starAdj graphComp hcomm
  exact ⟨⟨I⟩, I.nonempty_bang_iso_push_line hcomm, P.nonempty_pointDual smoothDual X⟩

include closedAdj closedDual graphComp smoothDual in
/-- **Poincaré duality in pure dimension `d`**, from the four facts. -/
theorem hasNatDuality_structureModule_of_inputs (d : ℕ)
    [SmoothOfRelativeDimension d X.obj.hom] :
    HasNatDuality (holonomicComplexes X.obj) k ((singleFunctor _ 0).obj (structureModule X.obj))
      (((singleFunctor _ 0).obj (structureModule X.obj))⟦((2 * d : ℕ) : ℤ)⟧) := by
  obtain ⟨⟨I⟩, hline, ⟨hcomm⟩⟩ :=
    nonempty_dualityInputs P X closedAdj closedDual graphComp smoothDual
  exact hasNatDuality_structureModule_of_operations P X I hline hcomm d

attribute [local instance] SheafOfModules.hasExt

include closedAdj closedDual graphComp smoothDual in
/-- **Poincaré duality for de Rham cohomology**, from the four facts. -/
theorem bijective_deRhamRestriction_univ_of_inputs
    (M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) (hM : IsHolonomicDModule M)
    {Z : Set X.obj.left} (hZ : IsClosed Z) (hZu : Z = Set.univ) (e : ℤ) :
    Function.Bijective ((deRhamRestriction X.obj hZ e).app M).hom := by
  obtain ⟨⟨I⟩, hline, ⟨hcomm⟩⟩ :=
    nonempty_dualityInputs P X closedAdj closedDual graphComp smoothDual
  exact bijective_deRhamRestriction_univ_of_operations P X I hline hcomm M hM hZ hZu e

omit [IsProper X.obj.hom] in
include closedAdj closedDual graphComp smoothDual in
/-- Poincaré duality for de Rham cohomology on a scheme equal to that of a smooth variety. -/
theorem bijective_deRhamRestriction_univ_of_eq {Y : Over (Spec (CommRingCat.of k))}
    (hY : X.obj = Y) [Smooth Y.hom] [IsProper Y.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) (hM : IsHolonomicDModule M)
    {Z : Set Y.left} (hZ : IsClosed Z) (hZu : Z = Set.univ) (e : ℤ) :
    Function.Bijective ((deRhamRestriction Y hZ e).app M).hom := by
  subst hY
  exact bijective_deRhamRestriction_univ_of_inputs P X closedAdj closedDual graphComp smoothDual
    M hM hZ hZu e

include closedAdj closedDual graphComp smoothDual in
/-- Poincaré duality for de Rham cohomology on any smooth proper scheme over the field. -/
theorem bijective_deRhamRestriction_univ_of_isProper (Y : Over (Spec (CommRingCat.of k)))
    [Smooth Y.hom] [IsProper Y.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) (hM : IsHolonomicDModule M)
    {Z : Set Y.left} (hZ : IsClosed Z) (hZu : Z = Set.univ) (e : ℤ) :
    Function.Bijective ((deRhamRestriction Y hZ e).app M).hom :=
  bijective_deRhamRestriction_univ_of_eq P ⟨Y, ‹_›, inferInstance, inferInstance⟩ closedAdj
    closedDual graphComp smoothDual (Y := Y) rfl M hM hZ hZu e

omit [IsProper X.obj.hom] in
include closedAdj closedDual graphComp smoothDual in
/-- Poincaré duality of the parts on a scheme equal to that of a smooth variety. -/
theorem hasNatDuality_structureModuleOfDim_of_eq {Y : Over (Spec (CommRingCat.of k))}
    (hY : X.obj = Y) [Smooth Y.hom] [IsProper Y.hom] (n : ℕ) :
    HasNatDuality (holonomicComplexes Y) k ((singleFunctor _ 0).obj (structureModuleOfDim Y n))
      (((singleFunctor _ 0).obj (structureModuleOfDim Y n))⟦((2 * n : ℕ) : ℤ)⟧) := by
  subst hY
  obtain ⟨⟨I⟩, hline, ⟨hcomm⟩⟩ :=
    nonempty_dualityInputs P X closedAdj closedDual graphComp smoothDual
  exact hasNatDuality_structureModuleOfDim_of_operations P X I hline hcomm n

include closedAdj closedDual graphComp smoothDual in
/-- Poincaré duality of the parts on any smooth proper scheme over the field. -/
theorem hasNatDuality_structureModuleOfDim_of_isProper (Y : Over (Spec (CommRingCat.of k)))
    [Smooth Y.hom] [IsProper Y.hom] (n : ℕ) :
    HasNatDuality (holonomicComplexes Y) k ((singleFunctor _ 0).obj (structureModuleOfDim Y n))
      (((singleFunctor _ 0).obj (structureModuleOfDim Y n))⟦((2 * n : ℕ) : ℤ)⟧) :=
  hasNatDuality_structureModuleOfDim_of_eq P ⟨Y, ‹_›, inferInstance, inferInstance⟩ closedAdj
    closedDual graphComp smoothDual (Y := Y) rfl n

end LanglandsStatement
