/-
Shifts of external products with a fixed object.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleExternal
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelTransform.Steps
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Shifts of external products with a fixed object

With the second variable fixed at a complex, the derived external product is induced by a
totalisation, and a map of fixed complexes by a natural map of totalisations, which commutes with
shifts.  As every map of fixed objects is a fraction of maps of complexes, external products,
tensor products and transforms with a map of the fixed objects commute with shifts, and so does
the comparison with the totalisation.

## Main results

* `KhovanovStudies.KernelTransform.externalInduced`, with `maps_externalMap`
* `KhovanovStudies.KernelTransform.commShift_fourierMukai_map`
-/

open CategoryTheory Category Limits ComplexShape AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace KhovanovStudies.KernelTransform

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

section Products

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

variable (X) in
/-- The totalised external product with a fixed complex induces the derived totalisation. -/
def externalTotalInduced (L : CochainComplex Y.Modules ℤ) :
    Induced (HomologicalComplex₂.derivedTotalisation (externalRight (X := X) L)
      (isInvertedBy_externalRight X Y L)) :=
  .ofTotalisation (externalRight (X := X) L) (isInvertedBy_externalRight X Y L)
    (fun q =>
      have := ((externalProduct X Y).flip.obj (L.X q)).preservesFiniteLimits_of_preservesHomology
      preservesFiniteLimits_of_natIso (F := (externalProduct X Y).flip.obj (L.X q))
        (NatIso.ofComponents fun _ => Iso.refl _))
    (fun q =>
      have := ((externalProduct X Y).flip.obj (L.X q)).preservesFiniteColimits_of_preservesHomology
      preservesFiniteColimits_of_natIso (F := (externalProduct X Y).flip.obj (L.X q))
        (NatIso.ofComponents fun _ => Iso.refl _))

variable (X) in
/-- The derived totalisation is the external product with the fixed complex. -/
def externalIso (L : CochainComplex Y.Modules ℤ) :
    HomologicalComplex₂.derivedTotalisation (externalRight (X := X) L)
        (isInvertedBy_externalRight X Y L) ≅
      (derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L) :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (up ℤ))
      ((externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q)
      ((derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L)) :=
    ⟨derivedExternalProductFlipIso X L⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (up ℤ))
    (HomologicalComplex₂.totalisation (externalRight L) ⋙ DerivedCategory.Q)
    ((externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (externalRightIso L) DerivedCategory.Q)

theorem externalIso_hom_app (L : CochainComplex Y.Modules ℤ) (K : CochainComplex X.Modules ℤ) :
    (externalIso X L).hom.app (DerivedCategory.Q.obj K) =
      (externalTotalInduced X L).iso.hom.app K ≫
        DerivedCategory.Q.map ((externalRightIso L).hom.app K) ≫
          (derivedExternalProductFlipIso X L).inv.app K :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (up ℤ))
      ((externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q)
      ((derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L)) :=
    ⟨derivedExternalProductFlipIso X L⟩
  Localization.liftNatTrans_app ..

variable (X) in
/-- A map of fixed complexes gives one of totalised external products. -/
def externalMap {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    (externalTotalInduced X L).functor ⟶ (externalTotalInduced X L').functor :=
  Induced.mapOfTotalisation
    { app := fun M => (((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ)).map f
      naturality := fun _ _ u =>
        ((NatTrans.mapHomologicalComplex ((externalProduct X Y).map u) (up ℤ)).naturality f).symm }

instance commShift_externalMap {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    NatTrans.CommShift (externalMap X f) ℤ :=
  Induced.commShift_mapOfTotalisation _

theorem externalMap_eq {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    externalMap X f = Induced.mapOfIso (s := externalTotalInduced X L)
      (t := externalTotalInduced X L') (externalRightIso L) (externalRightIso L')
      ((externalTotal X Y).flip.map f) := by
  have h : externalMap X f ≫ (externalRightIso L').hom =
      (externalRightIso L).hom ≫ (externalTotal X Y).flip.map f := by
    ext K : 2
    refine ((HomologicalComplex₂.totalFunctor _ _ _ (up ℤ)).map_comp _ _).symm.trans ((congrArg
      ((HomologicalComplex₂.totalFunctor _ _ _ (up ℤ)).map) ?_).trans
        ((HomologicalComplex₂.totalFunctor _ _ _ (up ℤ)).map_comp _ _))
    refine HomologicalComplex.hom_ext _ _ fun p => HomologicalComplex.hom_ext _ _ fun q => ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact (Iso.eq_comp_inv _).2 h |>.trans (Category.assoc _ _ _)

/-- **A map of fixed complexes induces its external products.** -/
theorem maps_externalMap_totalisation {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    (externalTotalInduced X L).Maps (externalTotalInduced X L')
      ((externalIso X L).hom ≫ (derivedExternalProduct X Y).flip.map (DerivedCategory.Q.map f) ≫
        (externalIso X L').inv) (externalMap X f) := by
  rw [externalMap_eq]
  exact Induced.maps_conj (s := externalTotalInduced X L) (t := externalTotalInduced X L')
    (externalIso X L) (externalIso X L') (externalRightIso L) (externalRightIso L')
    (derivedExternalProductFlipIso X L) (derivedExternalProductFlipIso X L')
    (externalIso_hom_app L) (externalIso_hom_app L')
    fun M => ((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ))
      (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (Localization.lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q
        DerivedCategory.Q)).hom.app M).naturality f

/-- Between complexes, external products with a map of fixed objects commute with shifts. -/
theorem commShift_conj {L L' : CochainComplex Y.Modules ℤ}
    (g : DerivedCategory.Q.obj L ⟶ DerivedCategory.Q.obj L') :
    NatTrans.CommShift ((externalIso X L).hom ≫ (derivedExternalProduct X Y).flip.map g ≫
      (externalIso X L').inv) ℤ := by
  obtain ⟨L'', s, _, f, rfl⟩ := DerivedCategory.right_fac g
  have hs := (maps_externalMap_totalisation (X := X) s).commShift
  have hf := (maps_externalMap_totalisation (X := X) f).commShift
  let a := externalIso X L'' ≪≫ (derivedExternalProduct X Y).flip.mapIso
    (asIso (DerivedCategory.Q.map s)) ≪≫ (externalIso X L).symm
  have : NatTrans.CommShift a.hom ℤ := hs
  rw [show (externalIso X L).hom ≫ (derivedExternalProduct X Y).flip.map
      (inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map f) ≫ (externalIso X L').inv =
    a.inv ≫ (externalIso X L'').hom ≫
      (derivedExternalProduct X Y).flip.map (DerivedCategory.Q.map f) ≫ (externalIso X L').inv by
    simp [a]]
  infer_instance

/-- The comparison at the chosen complex commutes with shifts by definition. -/
theorem commShift_externalIso_objPreimage (B : DerivedCategory Y.Modules) :
    NatTrans.CommShift ((externalIso X (DerivedCategory.Q.objPreimage B)).hom ≫
      (derivedExternalProduct X Y).flip.map (DerivedCategory.Q.objObjPreimageIso B).hom) ℤ :=
  Functor.CommShift.ofIso_compatibility (derivedExternalProductRightIso X Y B) ℤ

/-- **External products with a map of the fixed objects commute with shifts.** -/
theorem commShift_external_map {B B' : DerivedCategory Y.Modules} (g : B ⟶ B') :
    NatTrans.CommShift ((derivedExternalProduct X Y).flip.map g) ℤ := by
  let c (B : DerivedCategory Y.Modules) := externalIso X (DerivedCategory.Q.objPreimage B) ≪≫
    (derivedExternalProduct X Y).flip.mapIso (DerivedCategory.Q.objObjPreimageIso B)
  have hc : ∀ B, NatTrans.CommShift (c B).hom ℤ := fun B => commShift_externalIso_objPreimage B
  have := commShift_conj (X := X) ((DerivedCategory.Q.objObjPreimageIso B).hom ≫ g ≫
    (DerivedCategory.Q.objObjPreimageIso B').inv)
  rw [show (derivedExternalProduct X Y).flip.map g = (c B).inv ≫
      ((externalIso X _).hom ≫ (derivedExternalProduct X Y).flip.map
        ((DerivedCategory.Q.objObjPreimageIso B).hom ≫ g ≫
          (DerivedCategory.Q.objObjPreimageIso B').inv) ≫ (externalIso X _).inv) ≫ (c B').hom by
    simp [c, ← Functor.map_comp]]
  have := hc B
  have := hc B'
  infer_instance

/-- The comparison with the totalisation commutes with shifts. -/
theorem commShift_externalIso (L : CochainComplex Y.Modules ℤ) :
    NatTrans.CommShift (externalIso X L).hom ℤ := by
  let ε := DerivedCategory.Q.objObjPreimageIso (DerivedCategory.Q.obj L)
  have := commShift_conj (X := X) ε.inv
  have := commShift_externalIso_objPreimage (X := X) (DerivedCategory.Q.obj L)
  rw [show (externalIso X L).hom = ((externalIso X L).hom ≫
      (derivedExternalProduct X Y).flip.map ε.inv ≫ (externalIso X _).inv) ≫
        (externalIso X _).hom ≫ (derivedExternalProduct X Y).flip.map ε.hom by
    simp [← Functor.map_comp]]
  infer_instance

theorem commShift_externalIso_symm (L : CochainComplex Y.Modules ℤ) :
    NatTrans.CommShift (externalIso X L).symm.hom ℤ :=
  have := commShift_externalIso (X := X) L
  inferInstanceAs (NatTrans.CommShift (externalIso X L).inv ℤ)

attribute [local instance] commShift_externalIso_symm

variable (X) in
/-- **The external product with a fixed complex is induced.** -/
def externalInduced (L : CochainComplex Y.Modules ℤ) :
    Induced ((derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L)) :=
  (externalTotalInduced X L).ofIso (externalIso X L).symm

theorem maps_externalMap {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    (externalInduced X L).Maps (externalInduced X L')
      ((derivedExternalProduct X Y).flip.map (DerivedCategory.Q.map f)) (externalMap X f) :=
  (maps_externalMap_totalisation f).ofIso _ _ (by simp)

end Products

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- **Transforms of maps of kernels commute with shifts.** -/
theorem commShift_fourierMukai_map {K K' : DerivedCategory (X.prod Y).Modules} (g : K ⟶ K') :
    NatTrans.CommShift ((fourierMukai X Y).map g) ℤ := by
  have := commShift_external_map (X := X.prod Y) g
  exact inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (derivedPullback (Map.fst X Y))
    (Functor.whiskerRight (Functor.whiskerRight
      ((derivedExternalProduct (X.prod Y) (X.prod Y)).flip.map g)
        (derivedPullback (Map.diagonal (X.prod Y)))) (derivedPushforwardSnd X Y))) ℤ)

end Transform

end KhovanovStudies.KernelTransform

end
