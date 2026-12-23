import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullbackScalar
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointDuality
import Canon.Lemmas.ClassicalLanglands.SixOperations.StarPullbackShift
import Canon.Lemmas.LanglandsStatement.DeRhamDuality
import Canon.Lemmas.LanglandsStatement.DeRhamDualityParts

/-!
# Poincaré duality from the operations on holonomic complexes

On a smooth proper scheme over an algebraically closed field of characteristic zero, the
operations on holonomic complexes make restriction from de Rham cohomology to compactly supported
de Rham cohomology of the whole space bijective on holonomic modules, given that `f_! ≅ f_*` for
the projections from the line and that duality commutes with the derived inverse image along the
map to the point.

The point of the operations and the point of `ClassicalLanglands.Point` agree by definition; facts
are carried from the second to the first along this equality, not by unfolding.

## Main results

* `LanglandsStatement.hasNatDuality_structureModuleOfDim_of_operations`,
  `LanglandsStatement.hasNatDuality_structureModule_of_operations`
* `LanglandsStatement.bijective_deRhamRestriction_univ_of_operations`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory
  ClassicalLanglands.ProperComparison Opposite

universe u w

namespace LanglandsStatement

section FullSubcategory

variable {R : Type*} [Semiring R] {D : Type*} [Category D] [Preadditive D] [Linear R D]
  {Q : ObjectProperty D} {A : Q.FullSubcategory}

theorem exists_eq_smul_id_fullSubcategory (h : ∀ g : A.obj ⟶ A.obj, ∃ c : R, g = c • 𝟙 A.obj)
    (f : A ⟶ A) : ∃ c : R, f = c • 𝟙 A :=
  (h f.hom).imp fun _ hc => ObjectProperty.hom_ext _ hc

omit [Semiring R] [Linear R D] in
theorem id_ne_zero_fullSubcategory (h : 𝟙 A.obj ≠ 0) : 𝟙 A ≠ 0 :=
  fun e => h (congrArg (fun g => g.hom) e)

omit [Semiring R] [Linear R D] [Preadditive D] in
theorem subsingleton_hom_shift_fullSubcategory [HasShift D ℤ] [Q.IsStableUnderShift ℤ] {m : ℤ}
    (h : Subsingleton (A.obj ⟶ A.obj⟦m⟧)) : Subsingleton (A ⟶ A⟦m⟧) :=
  ⟨fun _ _ => Q.ι.map_injective (((Q.ι.commShiftIso m).app A).cancel_iso_hom_right _ _ |>.1
    (@Subsingleton.elim _ h _ _))⟩

end FullSubcategory

section Transport

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  (hY : Y = Point.point k)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

include hY

/-- `O` of a point has only scalar endomorphisms. -/
theorem exists_eq_smul_id_structureModule
    (g : (singleFunctor _ 0).obj (structureModule Y) ⟶
      (singleFunctor _ 0).obj (structureModule Y)) :
    ∃ c : k, g = c • 𝟙 _ := by
  subst hY
  exact Point.exists_eq_smul_id_single g

/-- `O` of a point is not zero. -/
theorem id_structureModule_ne_zero : 𝟙 ((singleFunctor _ 0).obj (structureModule Y)) ≠ 0 := by
  subst hY
  exact Point.id_single_ne_zero

/-- `O` of a point has no maps into its other shifts. -/
theorem subsingleton_structureModule_hom_shift {m : ℤ} (hm : m ≠ 0) :
    Subsingleton ((singleFunctor _ 0).obj (structureModule Y) ⟶
      ((singleFunctor _ 0).obj (structureModule Y))⟦m⟧) := by
  subst hY
  exact Point.subsingleton_hom_shift hm

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] (f : X ⟶ Y)

/-- The extraordinary inverse image from a point carries scalars to scalars. -/
theorem shriekPullback_map_smul_id_of_eq (c : k) :
    (shriekPullback f).map (c • 𝟙 ((singleFunctor _ 0).obj (structureModule Y))) =
      c • 𝟙 ((shriekPullback f).obj ((singleFunctor _ 0).obj (structureModule Y))) := by
  subst hY
  exact Point.shriekPullback_map_smul_id f c

variable [CharZero k]

/-- A natural duality between the inverse images of `O` of a point, shifted by the dimension and
back, gives one between the parts `O_n` and `O_n⟦2n⟧`. -/
theorem hasNatDuality_of_pairing
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (eA : A ≅ (shiftedInverseImage f).obj ((singleFunctor _ 0).obj (structureModule Y)))
    (hA : holonomicComplexes X A)
    (hd : HasNatDuality (holonomicComplexes X) k A
      ((shriekPullback f).obj ((singleFunctor _ 0).obj (structureModule Y)))) (n : ℕ) :
    HasNatDuality (holonomicComplexes X) k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
      (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧) := by
  subst hY
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  have h : (-fun q : ℕ × ℕ => (q.1 : ℤ) - q.2) = fun q => (q.2 : ℤ) - q.1 :=
    funext fun q => neg_sub _ _
  exact hasNatDuality_structureModuleOfDim f
    (eA ≪≫ (componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus f)
        (iSup_dimensionPairLocus f) (-fun q : ℕ × ℕ => (q.1 : ℤ) - q.2)).mapIso
        (Point.derivedInverseImageStructureIso f) ≪≫
      eqToIso (congrArg (shiftedStructureModule f) h))
    (shriekPullbackStructureIso f) hA hd n

end Transport

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (X : SmoothVariety k)

/-- Duality commutes with the derived inverse image along the map to the point. -/
abbrev PointDualCommutes : Type _ :=
  (holonomicComplexes (point (k := k)).obj).ι.op ⋙ (derivedInverseImage (toPoint X).hom).op ⋙
      duality X.obj ≅
    (holonomicComplexes (point (k := k)).obj).ι.op ⋙ duality (point (k := k)).obj ⋙
      derivedInverseImage (toPoint X).hom

local instance (priority := high) holHomSMul (Y : SmoothVariety k) (A B : Hol.{w} Y) :
    SMul k (A ⟶ B) :=
  (Linear.homModule A B).toSMul

variable [IsAlgClosed k] [IsProper X.obj.hom] (I : HolonomicInputs P)
  (hline : ∀ Y : SmoothVariety k, Nonempty
    (P.holBang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
      P.holPush (pullbackSnd (toPoint lineVariety) (toPoint Y))))
  (hcomm : PointDualCommutes X)

include I hline

/-- Over the map `p` to the point, `p^* O` and `p^! O` are in natural duality. -/
theorem hasNatDuality_toPoint :
    HasNatDuality (holonomicComplexes X.obj) k
      ((starPullback (toPoint X).hom).obj (holUnit (k := k)).obj)
      ((shriekPullback (toPoint X).hom).obj (holUnit (k := k)).obj) := by
  have : IsProper (toSchemeHom (toPoint X)) := ‹IsProper X.obj.hom›
  have hY : (point (k := k)).obj = Point.point k := rfl
  obtain ⟨Φ, hbij, hnat⟩ := I.operations.exists_natBijective_of_isProper (k := k) hline
    (exists_eq_smul_id_fullSubcategory (A := holUnit) (exists_eq_smul_id_structureModule hY))
    (id_ne_zero_fullSubcategory (A := holUnit) (id_structureModule_ne_zero hY))
    (fun m hm => subsingleton_hom_shift_fullSubcategory (A := holUnit)
      (subsingleton_structureModule_hom_shift hY hm)) X
    fun r => ObjectProperty.hom_ext _ (shriekPullback_map_smul_id_of_eq hY (toPoint X).hom r)
  exact HasNatDuality.of_fullSubcategory (P := holonomicComplexes X.obj) Φ hbij hnat

include hcomm

/-- **Poincaré duality.** On a smooth proper scheme the maps `O_n ⟶ M` are, naturally in a bounded
complex `M` with holonomic cohomology, the functionals on the maps `M ⟶ O_n⟦2n⟧`. -/
theorem hasNatDuality_structureModuleOfDim_of_operations (n : ℕ) :
    HasNatDuality (holonomicComplexes X.obj) k
      ((singleFunctor _ 0).obj (structureModuleOfDim X.obj n))
      (((singleFunctor _ 0).obj (structureModuleOfDim X.obj n))⟦((2 * n : ℕ) : ℤ)⟧) := by
  exact hasNatDuality_of_pairing (Y := (point (k := k)).obj) rfl (toPoint X).hom
    ((starPullbackShiftIso (toPoint X).hom (P.dual point) hcomm).app holUnit)
    (P.star (toPoint X) _ (holUnit (k := k)).property)
    (hasNatDuality_toPoint P X I hline) n

/-- **Poincaré duality in pure dimension `d`.** -/
theorem hasNatDuality_structureModule_of_operations (d : ℕ)
    [SmoothOfRelativeDimension d X.obj.hom] :
    HasNatDuality (holonomicComplexes X.obj) k ((singleFunctor _ 0).obj (structureModule X.obj))
      (((singleFunctor _ 0).obj (structureModule X.obj))⟦((2 * d : ℕ) : ℤ)⟧) := by
  have := isIso_sectionsSupportedInι (structureModule X.obj) (dimensionLocus_eq_top X.obj d)
  let e : (singleFunctor _ 0).obj (structureModule X.obj) ≅
      (singleFunctor _ 0).obj (structureModuleOfDim X.obj d) :=
    (singleFunctor _ 0).mapIso (asIso (sectionsSupportedInι (structureModule X.obj)
      (dimensionLocus X.obj d))).symm
  exact HasNatDuality.of_iso e ((shiftFunctor _ _).mapIso e)
    (hasNatDuality_structureModuleOfDim_of_operations P X I hline hcomm d)

attribute [local instance] SheafOfModules.hasExt

/-- **Poincaré duality for de Rham cohomology.** On a smooth proper scheme restriction to the
compactly supported cohomology of the whole space is bijective on holonomic modules. -/
theorem bijective_deRhamRestriction_univ_of_operations
    (M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) (hM : IsHolonomicDModule M)
    {Z : Set X.obj.left} (hZ : IsClosed Z) (hZu : Z = Set.univ) (e : ℤ) :
    Function.Bijective ((deRhamRestriction X.obj hZ e).app M).hom := by
  choose Ψ h₁ h₂ using hasNatDuality_structureModuleOfDim_of_operations P X I hline hcomm
  exact bijective_deRhamRestriction_univ X.obj (holonomicComplexes X.obj)
    (fun n a => (holonomicComplexes X.obj).le_shift a _
      (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n)))
    Ψ h₁ h₂ M (fun a => (holonomicComplexes X.obj).le_shift a _ (holonomicComplexes_single hM))
    hZ hZu e

end LanglandsStatement
