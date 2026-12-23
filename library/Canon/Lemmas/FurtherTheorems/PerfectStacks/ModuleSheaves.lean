import Canon.Lemmas.Algebra.SimplicialModules.ConstantRing
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeComplex
import Canon.Lemmas.InfinityCat.DerivedRectification.Functor
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.FurtherTheorems.PerfectStacks.DirectImage

/-!
# Sheaves as complexes of modules

Over an ordinary algebra `R` the homotopy category of the fibre of the family of modules is a
localisation of the complexes of `R`-modules at the quasi-isomorphisms.  A sheaf has a complex of
`R`-modules as its value at a point over `R`, and the value of its direct image along an affine map
is that complex with restricted scalars.

## Main definitions and results

* `FurtherTheorems.PerfectStacks.moduleHo R`, with `isLocalization_moduleHo`.
* `FurtherTheorems.PerfectStacks.HasModule y hy M K`: the sheaf `M` has the complex `K` as its value.
* `FurtherTheorems.PerfectStacks.HasModule.directImage`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple
  DerivedGeometry.FurtherTheory SimplicialDifferential
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k]

/-- Complexes of modules over an ordinary algebra, as tuples over it. -/
def moduleTuple (R : CommAlgCat.{u} k) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ (base k).Fiber (singleBase ((constAlgebras k).obj R)) :=
  (ChainComplex.cochainComplexEquivalence _).inverse ⋙ constantComplexes (CommRingCat.of R) ⋙
    fibreResolution ((constAlgebras k).obj R)

/-- Complexes of modules over an ordinary algebra, in the fibre of the family. -/
def moduleUnit (R : CommAlgCat.{u} k) : nerve (CochainComplex (ModuleCat.{u} R) ℤ) ⟶
    (fibre (simplicialModuleFamilyProj k) (fibreVertex ((constAlgebras k).obj R)) : SSet.{u + 1}) :=
  nerveMap (moduleTuple R) ≫ fibreUnit _

/-- **The fibre of the family over an ordinary algebra is a localisation of its complexes of
modules** at the quasi-isomorphisms. -/
theorem isLocalizationAt_moduleUnit (R : CommAlgCat.{u} k) :
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} R)
      (ComplexShape.up ℤ))) (moduleUnit R) := by
  have := quasicategory_fibreVertex ((constAlgebras k).obj R)
  let E := ChainComplex.cochainComplexEquivalence (ModuleCat.{u} R)
  exact isLocalizationAt_nerveMap_comp_of_deformation
    (isLocalizationAt_nerveMap_constantComplexes_comp (CommRingCat.of R)
      (isLocalizationAt_nerveMap_fibreResolution_comp ((constAlgebras k).obj R)
        (isLocalizationAt_tuplesUnit _)))
    E.inverse E.functor (fun X Y f (_ : QuasiIso f) => DerivedRectification.quasiIso_inverse_map f)
    (fun X Y f hf => (quasiIso_cochainComplexEquivalence_functor_map_iff f).2 hf)
    E.counitIso.inv (fun _ => inferInstanceAs (QuasiIso _)) E.unitIso.hom
    (fun _ => inferInstanceAs (QuasiIso _))

/-- The tuples over an algebra in the homotopy category of the fibre. -/
abbrev tupleHo (A : SimplicialObject (CommAlgCat.{u} k)) :
    (base k).Fiber (singleBase A) ⥤ hoFunctor.obj
      (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) :=
  nerveToHo ⋙ (hoFunctor.map (fibreUnit A)).toFunctor

/-- The complexes of modules over an ordinary algebra in the homotopy category of the fibre. -/
abbrev moduleHo (R : CommAlgCat.{u} k) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ hoFunctor.obj (fibre (simplicialModuleFamilyProj k)
      (fibreVertex ((constAlgebras k).obj R)) : SSet.{u + 1}) :=
  moduleTuple R ⋙ tupleHo _

/-- The functor of complexes to the homotopy category of the fibre, by way of nerves. -/
theorem nerveToHo_comp_moduleUnit (R : CommAlgCat.{u} k) :
    nerveToHo ⋙ (hoFunctor.map (moduleUnit R)).toFunctor = moduleHo R := by
  rw [moduleUnit, hoFunctor.map_comp]
  exact congrArg (· ⋙ (hoFunctor.map (fibreUnit _)).toFunctor) (nerveToHo_comp_nerveMap _)

/-- **The homotopy category of the fibre localises the complexes of modules.** -/
theorem isLocalization_moduleHo (R : CommAlgCat.{u} k) :
    (moduleHo R).IsLocalization (HomologicalComplex.quasiIso (ModuleCat.{u} R)
      (ComplexShape.up ℤ)) := by
  have := quasicategory_fibreVertex ((constAlgebras k).obj R)
  rw [← nerveToHo_comp_moduleUnit]
  exact isLocalization_nerveToHo_comp (isLocalizationAt_moduleUnit R)

variable {R S : CommAlgCat.{u} k}

/-- Constant modules with restricted scalars. -/
def constantRestrict (f : R ⟶ S) :
    constantModules (CommRingCat.of S) ⋙
        PresheafOfModules.restrictScalars (ringHomOf ((constAlgebras k).map f)) ≅
      ModuleCat.restrictScalars f.hom.toRingHom ⋙ constantModules (CommRingCat.of R) :=
  NatIso.ofComponents fun M =>
    { hom := PresheafOfModules.homMk (𝟙 _) fun _ _ _ => rfl
      inv := PresheafOfModules.homMk (𝟙 _) fun _ _ _ => rfl }

/-- A functor that restricts tuples restricts complexes of modules. -/
theorem nonempty_iso_restriction (f : R ⟶ S)
    {F : (fibre (simplicialModuleFamilyProj k) (fibreVertex ((constAlgebras k).obj S)) :
        SSet.{u + 1}) ⟶
      fibre (simplicialModuleFamilyProj k) (fibreVertex ((constAlgebras k).obj R))}
    (hF : AreNaturallyEquivalent (fibreUnit ((constAlgebras k).obj S) ≫ F)
      (nerveMap (restrictTuple ((constAlgebras k).map f)) ≫ fibreUnit ((constAlgebras k).obj R)))
    (K : CochainComplex (ModuleCat.{u} S) ℤ) :
    Nonempty ((hoFunctor.map F).toFunctor.obj ((moduleHo S).obj K) ≅ (moduleHo R).obj
      (((ModuleCat.restrictScalars f.hom.toRingHom).mapHomologicalComplex _).obj K)) := by
  have := quasicategory_fibreVertex ((constAlgebras k).obj R)
  obtain ⟨e⟩ := hF.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at e
  let C : ModuleComplex (algebraRing ((constAlgebras k).obj S)) :=
    (constantComplexes (CommRingCat.of S)).obj
      ((ChainComplex.cochainComplexEquivalence _).inverse.obj K)
  let G := fibreResolution ((constAlgebras k).obj R) ⋙ tupleHo ((constAlgebras k).obj R)
  have h₁ : (hoFunctor.map F).toFunctor.obj ((moduleHo S).obj K) ≅
      G.obj ((restrictComplex ((constAlgebras k).map f)).obj
        ((fibreComplex _).obj ((moduleTuple S).obj K))) :=
    e.app (nerveToHo.obj ((moduleTuple S).obj K)) ≪≫
      eqToIso (congrArg (fun H => (H ⋙ (hoFunctor.map (fibreUnit _)).toFunctor).obj
        ((moduleTuple S).obj K)) (nerveToHo_comp_nerveMap _))
  have : (tupleHo ((constAlgebras k).obj R)).IsLocalization
      ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion) :=
    isLocalization_nerveToHo_comp (isLocalizationAt_tuplesUnit _)
  have h₂ : IsIso (G.map ((restrictComplex ((constAlgebras k).map f)).map
      ((resolutionCounit _).app C))) :=
    Localization.inverts (tupleHo ((constAlgebras k).obj R))
      ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion) _
      (verticalQuasiIso_fibreResolution_map (totalQuasiIsos_restrictComplex_map _
        (quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit C))))
  have h₃ : (restrictComplex ((constAlgebras k).map f)).obj C ≅
      (constantComplexes (CommRingCat.of R)).obj
        ((ChainComplex.cochainComplexEquivalence _).inverse.obj
          (((ModuleCat.restrictScalars f.hom.toRingHom).mapHomologicalComplex _).obj K)) :=
    HomologicalComplex.Hom.isoOfComponents (fun i => (constantRestrict f).app _)
      fun i j _ => ((constantRestrict f).hom.naturality _).symm
  exact ⟨h₁ ≪≫ @asIso _ _ _ _ _ h₂ ≪≫ G.mapIso h₃⟩

/-- The complex `K` of modules over an ordinary algebra is the value of the sheaf `M` at a point
over that algebra. -/
def HasModule {Y : Prestack k} (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    (hy : (simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm ((constAlgebras k).obj R))
    (M : (QC Y : SSet.{u + 1}) _⦋0⦌) (K : CochainComplex (ModuleCat.{u} R) ℤ) : Prop :=
  Nonempty (hoObj ((evalFibre y hy).app _ M) ≅ (moduleHo R).obj K)

/-- The constant complex of a module in degree zero is one simplicial module in degree zero. -/
theorem nonempty_iso_constantComplexes_single (R : CommRingCat.{u}) :
    Nonempty ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
        (PresheafOfModules.unit (constantRing R ⋙ forget₂ CommRingCat RingCat)) ≅
      (constantComplexes R).obj ((ChainComplex.cochainComplexEquivalence _).inverse.obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)))) := by
  let K := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)
  let L := (constantComplexes R).obj ((ChainComplex.cochainComplexEquivalence _).inverse.obj K)
  let P := PresheafOfModules.unit (constantRing R ⋙ forget₂ CommRingCat RingCat)
  have hz : ∀ n, n ≠ (0 : ℤ) → Limits.IsZero (L.X n) := fun n hn =>
    (constantModules R).map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (ModuleCat.of R R) (-n) (by omega))
  let b : P ≅ constantModule R (ModuleCat.of R R) :=
    { hom := PresheafOfModules.homMk (𝟙 _) fun _ _ _ => rfl
      inv := PresheafOfModules.homMk (𝟙 _) fun _ _ _ => rfl }
  let a : P ≅ L.X 0 := b ≪≫
    (constantModules R).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).symm
  let φ : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj P ⟶ L :=
    HomologicalComplex.mkHomFromSingle a.hom fun i hi =>
      (hz i (by simp at hi; omega)).eq_of_tgt _ _
  have : ∀ n, IsIso (φ.f n) := fun n => by
    by_cases hn : n = 0
    · subst hn
      rw [HomologicalComplex.mkHomFromSingle_f]
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 P ≪≫ a).isIso_hom
    · exact ⟨0, (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_src _ _,
        (hz n hn).eq_of_src _ _⟩
  have := HomologicalComplex.Hom.isIso_of_components φ
  exact ⟨asIso φ⟩

variable {X Y : Prestack k} {x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌}
  {hx : (simplicialPointsOf.algebra X).app _ x = nerveEquiv.symm ((constAlgebras k).obj S)}
  {y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌}
  {hy : (simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm ((constAlgebras k).obj R)}

/-- The value of the structure sheaf is the algebra. -/
theorem hasModule_of_isUnitVertex {M : (QC Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsUnitVertex (qcProj Y) M.1) : HasModule y hy M
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)) := by
  let A := (constAlgebras k).obj R
  have := quasicategory_fibreVertex A
  obtain ⟨i⟩ := IsUnitVertex.nonempty_iso
    (isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) Y)
    (y := freeSheaf PUnit.{u + 1} Y) h (isUnitVertex_freeSheaves Y)
  let U : ModuleComplex (algebraRing A) := (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
    (PresheafOfModules.unit (algebraRing A ⋙ forget₂ CommRingCat RingCat))
  have j : Nonempty ((tupleHo A).obj ((fibreResolution A).obj U) ≅
      hoObj ((fibreUnit A).app _ (freeVertex PUnit.{u + 1} A))) := by
    obtain ⟨j⟩ := nonempty_iso_fibreResolution_unit A (isLocalizationAt_tuplesUnit A)
    exact ⟨eqToIso (congrArg (fun H => (H ⋙ (hoFunctor.map (fibreUnit A)).toFunctor).obj U)
      (nerveToHo_comp_nerveMap (fibreResolution A))).symm ≪≫ j⟩
  obtain ⟨j⟩ := j
  have l : Nonempty ((tupleHo A).obj ((fibreResolution A).obj U) ≅ (moduleHo R).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R))) := by
    obtain ⟨l⟩ := nonempty_iso_constantComplexes_single (CommRingCat.of R)
    exact ⟨(tupleHo A).mapIso ((fibreResolution A).mapIso l)⟩
  obtain ⟨l⟩ := l
  have e : (hoFunctor.map (evalFibre y hy)).toFunctor.obj (hoObj (freeSheaf PUnit.{u + 1} Y)) =
      hoObj ((fibreUnit A).app _ (freeVertex PUnit.{u + 1} A)) :=
    congrArg hoObj (evalFibre_freeSheaf y hy _)
  have j' := (hoFunctor.map (evalFibre y hy)).toFunctor.mapIso i ≪≫ eqToIso e ≪≫ j.symm ≪≫ l
  exact Nonempty.intro j'

/-- **The direct image along an affine map has the value with restricted scalars.** -/
theorem HasModule.directImage (d : X ⟶ Y) (hx' : IsEquivalence (evalFibre x hx))
    (hy' : IsEquivalence (evalFibre y hy)) (ε : SSet.Edge y ((simplicialPointsMap d).app _ x))
    {f : R ⟶ S} (hε : (simplicialPointsOf.algebra Y).app _ ε.edge =
      (nerve.edgeMk ((constAlgebras k).map f)).edge)
    {M N K} (h : HasModule x hx M K) (hN : IsRightAdjointValueAt
      (fibreMap (qcPullback d) (qcPullback_proj d) (NFin.pt.{u + 1} 1)) M N) :
    HasModule y hy N
      (((ModuleCat.restrictScalars f.hom.toRingHom).mapHomologicalComplex _).obj K) := by
  obtain ⟨F, hF, hF'⟩ := exists_restriction_directImage d hx hx' hy hy' ε hε
  obtain ⟨e⟩ := hF' hN
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := nonempty_iso_restriction f hF K
  exact ⟨e ≪≫ (hoFunctor.map F).toFunctor.mapIso i ≪≫ j⟩

end FurtherTheorems.PerfectStacks

end
