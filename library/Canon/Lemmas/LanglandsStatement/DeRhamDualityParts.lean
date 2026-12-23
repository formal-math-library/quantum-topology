import Canon.Lemmas.CategoryTheory.Preadditive.DualityRetract
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftParts
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ClopenExtension

/-!
# Duality of the parts of the structure module

On the smooth scheme `X` over the point let `A` and `B` be the componentwise shifts of `O_X` by
minus and plus the dimension. A natural duality between `A` and `B` on bounded complexes with
holonomic cohomology restricts to one between the parts `O_n` and `O_n⟦2n⟧`. The object `B` is
the extraordinary inverse image of the point's structure module.

## Main results

* `ClassicalLanglands.hasNatDuality_componentShift`
* `LanglandsStatement.hasNatDuality_structureModuleOfDim`
* `LanglandsStatement.shriekPullbackStructureIso`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  DerivedCategory

universe u w

namespace ClassicalLanglands

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [CompactSpace T]
  {ι : Type*} {W : ι → Opens T} [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  {k : Type u} [CommRing k] [Linear k (DerivedCategory (SheafOfModules.{u} R))]

/-- A natural duality between two componentwise shifts of a module restricts to one between its
parts on a member of the cover. -/
theorem hasNatDuality_componentShift (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
    (hcov : ⨆ i, W i = ⊤) (d d' : ι → ℤ) (i : ι) {M N : SheafOfModules.{u} R}
    (e : (extendFromOpen (W i) R).obj M ≅ N) {A B : DerivedCategory (SheafOfModules.{u} R)}
    (eA : A ≅ (componentShift R hdisj hcov d).obj ((singleFunctor _ 0).obj M))
    (eB : B ≅ (componentShift R hdisj hcov d').obj ((singleFunctor _ 0).obj M))
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R))) (hA : P A)
    (h : HasNatDuality P k A B) :
    HasNatDuality P k (((singleFunctor _ 0).obj N)⟦d i⟧) (((singleFunctor _ 0).obj N)⟦d' i⟧) := by
  let _ : ∀ j, HasDerivedCategory (SheafOfModules.{u} (restrictSheafRing (W j) R)) :=
    fun j => HasDerivedCategory.standard _
  obtain ⟨r₀⟩ := exists_componentShift_retract hdisj hcov d i e
  obtain ⟨s₀⟩ := exists_componentShift_retract hdisj hcov d' i e
  let r := r₀.ofIso eA.symm (Iso.refl _)
  let s := s₀.ofIso eB.symm (Iso.refl _)
  exact h.of_retract hA r.incl r.proj r.incl_proj s.incl s.proj
    s.incl_proj (r.comp_proj_incl hdisj hcov s) (r.proj_incl_comp hdisj hcov s)

end ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

instance smooth_point : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))

omit [CharZero k] [Smooth X.hom] in
/-- Over the point the part of the dimensions `(n, 0)` is the part of dimension `n`. -/
theorem dimensionPairLocus_point (p : X ⟶ Point.point k) (n : ℕ) :
    dimensionPairLocus p (n, 0) = dimensionLocus X n := by
  have : SmoothOfRelativeDimension 0 (Point.point k).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of k))))
  refine inf_eq_left.2 fun x _ => ?_
  exact (dimensionLocus_eq_top (Point.point k) 0).ge trivial

/-- The parts of the structure module are holonomic. -/
theorem isHolonomicDModule_structureModuleOfDim [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (n : ℕ) : IsHolonomicDModule (structureModuleOfDim X n) := by
  have hc := isClosed_of_cover (pairwise_disjoint_dimensionLocus X) (iSup_dimensionLocus X) n
  have := compactSpace_of_quasiCompact X
  have : CompactSpace (dimensionLocus X n) := isCompact_iff_compactSpace.1 hc.isCompact
  have : QuasiCompact ((dimensionLocus X n).ι ≫ X.hom) :=
    (quasiCompact_iff_compactSpace _).2 ‹_›
  have : QuasiCompact (dimensionLocus X n).ι := QuasiCompact.of_comp _ X.hom
  exact (IsHolonomicDModule (X := X)).prop_of_iso
    (extendFromOpenSupportedIso hc (structureModule X))
    (isHolonomicDModule_extendFromOpen _ isHolonomicDModule_structureModule)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A holonomic module is a bounded complex with holonomic cohomology. -/
theorem holonomicComplexes_single {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) : holonomicComplexes X ((singleFunctor _ 0).obj M) := by
  refine ⟨⟨⟨0, inferInstance⟩, 0, inferInstance⟩, fun i => ?_⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact (IsHolonomicDModule (X := X)).prop_of_isZero (isZero_of_isGE _ 0 i hi)
  · exact (IsHolonomicDModule (X := X)).prop_of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
  · exact (IsHolonomicDModule (X := X)).prop_of_isZero (isZero_of_isLE _ 0 i hi)

variable [QuasiCompact X.hom] (p : X ⟶ Point.point k)

/-- The componentwise shift of the structure module by numbers attached to the dimensions. -/
abbrev shiftedStructureModule (d : ℕ × ℕ → ℤ) :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  (componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus p)
    (iSup_dimensionPairLocus p) d).obj ((singleFunctor _ 0).obj (structureModule X))

/-- `p^! O = O⟦dim⟧`. -/
def shriekPullbackStructureIso
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (Point.point k)))] :
    (shriekPullback p).obj ((singleFunctor _ 0).obj (structureModule (Point.point k))) ≅
      shiftedStructureModule p fun q => (q.1 : ℤ) - q.2 :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  (componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus p)
    (iSup_dimensionPairLocus p) fun q => (q.1 : ℤ) - q.2).mapIso
    (Point.derivedInverseImageStructureIso p)

omit [CharZero k] in
/-- A natural duality between the componentwise shifts restricts to one between their parts of
dimension `n`. -/
theorem hasNatDuality_part
    {A B : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (eA : A ≅ shiftedStructureModule p fun q => (q.2 : ℤ) - q.1)
    (eB : B ≅ shiftedStructureModule p fun q => (q.1 : ℤ) - q.2)
    (hA : holonomicComplexes X A) (h : HasNatDuality (holonomicComplexes X) k A B) (n : ℕ) :
    HasNatDuality (holonomicComplexes X) k
      (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((0 : ℕ) : ℤ) - n⟧)
      (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦(n : ℤ) - (0 : ℕ)⟧) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  have e : (extendFromOpen (dimensionPairLocus p (n, 0)) (differentialOperatorSheaf X)).obj
      (structureModule X) ≅ structureModuleOfDim X n :=
    eqToIso (by rw [dimensionPairLocus_point]) ≪≫ extendFromOpenSupportedIso
      (isClosed_of_cover (pairwise_disjoint_dimensionLocus X) (iSup_dimensionLocus X) n)
      (structureModule X)
  exact hasNatDuality_componentShift (pairwise_disjoint_dimensionPairLocus p)
    (iSup_dimensionPairLocus p) (fun q => (q.2 : ℤ) - q.1) (fun q => (q.1 : ℤ) - q.2) (n, 0) e
    eA eB (holonomicComplexes X) hA h

/-- A natural duality between the componentwise shifts restricts to one between `O_n` and
`O_n⟦2n⟧`. -/
theorem hasNatDuality_structureModuleOfDim
    {A B : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (eA : A ≅ shiftedStructureModule p fun q => (q.2 : ℤ) - q.1)
    (eB : B ≅ shiftedStructureModule p fun q => (q.1 : ℤ) - q.2)
    (hA : holonomicComplexes X A) (h : HasNatDuality (holonomicComplexes X) k A B) (n : ℕ) :
    HasNatDuality (holonomicComplexes X) k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
      (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧) := by
  let O := (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj
    (structureModuleOfDim X n)
  have e : O⟦-(n : ℤ)⟧ ≅ O⟦((0 : ℕ) : ℤ) - n⟧ :=
    (eqToIso (congrArg (shiftFunctor _) (show -(n : ℤ) = ((0 : ℕ) : ℤ) - n by omega))).app O
  have e' : (O⟦((2 * n : ℕ) : ℤ)⟧)⟦-(n : ℤ)⟧ ≅ O⟦(n : ℤ) - (0 : ℕ)⟧ :=
    ((shiftFunctorAdd' _ ((2 * n : ℕ) : ℤ) (-(n : ℤ)) ((n : ℤ) - (0 : ℕ))
      (by omega)).app O).symm
  exact (hasNatDuality_part p eA eB hA h n).of_shift (-(n : ℤ)) e e'

end LanglandsStatement
