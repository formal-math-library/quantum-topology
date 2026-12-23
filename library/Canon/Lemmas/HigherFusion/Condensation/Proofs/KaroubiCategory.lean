import Canon.HigherFusion.Condensation.Envelope.Proofs
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.HoCatFamilies
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationComplete
import Canon.Lemmas.HigherCat.HoCatNFoldSegal
import Canon.Lemmas.HigherCat.Proofs.DiscreteHomNerve
import Canon.Lemmas.HigherFusion.Condensation.ExhaustingRetracts
import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# The condensation completion of a category

An ordinary category is an `(∞, 1)`-category by its classification diagram.  It is condensation
complete exactly when its idempotents split, and its condensation completion is its idempotent
completion, the Karoubi envelope.

## Main results

* `HigherFusion.Condensation.isCondensationComplete_of_isIdempotentComplete_hoCat`: an
  `(∞, 1)`-category is condensation complete if idempotents split in its homotopy category.
* `HigherFusion.Condensation.isCondensationComplete_isoNerve_iff`: a category is condensation
  complete exactly when its idempotents split.
* `HigherFusion.Condensation.isCondensationEnvelope_isoNerve_toKaroubi`: the functor of a category
  into its idempotent completion is a condensation completion.
* `HigherFusion.Condensation.exists_isCompletion_monadsAndBimodules_isoNerve`: the condensation
  monads and bimodules of a category complete to its idempotent completion.
-/

universe u

open CategoryTheory CategoryTheory.Idempotents HigherCat HigherCat.NUpleSimplicialSpace
  CobordismLurie CobordismProgram.HalfDualizableTarget Opposite

namespace HigherFusion.Condensation

section HomotopyCategory

/-- A full and faithful functor reflects retracts. -/
theorem nonempty_retract_obj_iff {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒞 ⥤ 𝒟) [F.Full]
    [F.Faithful] (a b : 𝒞) : Nonempty (Retract (F.obj a) (F.obj b)) ↔ Nonempty (Retract a b) :=
  ⟨fun ⟨r⟩ => ⟨⟨F.preimage r.i, F.preimage r.r, F.map_injective (by simp)⟩⟩,
    fun ⟨r⟩ => ⟨r.map F⟩⟩

/-- A full and faithful functor out of a category in which idempotents split reaches the retracts of
its values. -/
theorem essImage_of_retract_of_isIdempotentComplete {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    [IsIdempotentComplete 𝒞] (F : 𝒞 ⥤ 𝒟) [F.Full] [F.Faithful] {x : 𝒞} {z : 𝒟}
    (r : Retract z (F.obj x)) : F.essImage z := by
  obtain ⟨e, hr⟩ := F.map_surjective (r.r ≫ r.i)
  obtain ⟨y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split _ e
    (F.map_injective (by rw [F.map_comp, hr]; simp))
  refine ⟨y, ⟨⟨F.map i ≫ r.r, r.i ≫ F.map p, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← reassoc_of% hr, ← F.map_comp, ← F.map_comp, ← hpi, Category.assoc, hip,
      Category.comp_id, hip, F.map_id]
  · rw [Category.assoc, ← F.map_comp_assoc, hpi, hr]
    simp

/-- An object of a complete Segal space condenses onto its retracts in the homotopy category. -/
theorem condenses_iff_nonempty_retract_hoCat {K : NUpleSimplicialSpace.{u} 1}
    (hK : IsCompleteNFoldSegal K) (x y : K.Obj) :
    Condenses K x y ↔ Nonempty (Retract (hoCat.mk y) (hoCat.mk x)) := by
  have := FirstHoCat.isEquivalence_toHoCat (h := isSegalSpace_zeroSlice hK.1)
  exact (condenses_iff_nonempty_retract hK x y).trans (nonempty_retract_obj_iff
    (FirstHoCat.toHoCat (h := isSegalSpace_zeroSlice hK.1)) ⟨y⟩ ⟨x⟩).symm

/-- **Idempotents of the homotopy category.** An `(∞, 1)`-category in whose homotopy category
idempotents split is condensation complete. -/
theorem isCondensationComplete_of_isIdempotentComplete_hoCat (K : InftyNCat.{u} 1)
    [IsIdempotentComplete (hoCat K.obj)] : IsCondensationComplete K.obj := by
  obtain ⟨L, f, hf, he, hL⟩ := exists_extension (n := 0) K fun _ _ => trivial
  refine (isCondensationComplete_iff_of_isDwyerKanEquivalence (f := f.hom) ⟨fun z => ?_, hf⟩
    K.property L.property).2 hL
  obtain ⟨x, hx⟩ := he z
  obtain ⟨r⟩ := (condenses_iff_nonempty_retract_hoCat L.property _ _).1 hx
  let F := hoCat.map f.hom
  obtain ⟨_, _⟩ : F.Full ∧ F.Faithful := FurtherProofs.CatC.full_and_faithful_hoCat_map f.hom
    (isSegalSpace_zeroSlice K.property.1) (isSegalSpace_zeroSlice L.property.1) hf
  obtain ⟨y, ⟨i⟩⟩ := essImage_of_retract_of_isIdempotentComplete F r
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 y
  exact ⟨y, (isEquivalentObj_iff_nonempty_iso L.property.1 _ _).2 ⟨i⟩⟩

/-- A levelwise weak equivalence of `(∞, 1)`-categories is an equivalence of homotopy categories. -/
theorem isEquivalence_hoCat_map_of_levelwise {K L : InftyNCat.{u} 1} (f : K ⟶ L)
    (hf : HigherCat.levelwiseWeakEquivalences 1 f) : (hoCat.map f.hom).IsEquivalence :=
  FurtherProofs.CatC.isEquivalence_hoCat_map
    (FurtherTheory.FusionLoops.HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence f.hom
      (fun k => K.property.2.1 k.unop) (fun k => L.property.2.1 k.unop) fun k => hf k.unop)
    (isSegalSpace_zeroSlice K.property.1) (isSegalSpace_zeroSlice L.property.1)

end HomotopyCategory

section Category

/-- The classification diagram of a category is an `(∞, 1)`-category. -/
theorem isCompleteNFoldSegal_isoNerve (C : Type u) [SmallCategory C] :
    IsCompleteNFoldSegal (ofSimplicial.obj (isoNerve C)) :=
  (isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_classification C)

/-- A category is the homotopy category of its classification diagram. -/
instance isEquivalence_classHoFunctor (C : Type u) [SmallCategory C] :
    (classHoFunctor C).IsEquivalence where
  essSurj := ⟨fun z => ((classHoFunctor_obj_bijective C).2 z).imp fun _ h => ⟨eqToIso h⟩⟩

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- A full and faithful functor gives a fully faithful map of classification diagrams. -/
theorem isFullyFaithful_isoNerveMap (F : C ⥤ D) [F.Full] [F.Faithful] :
    @IsFullyFaithful 0 _ _ (ofSimplicial.map (isoNerveMap F)) := by
  let G := hoCat.map (ofSimplicial.map (isoNerveMap F))
  have e : (classHoFunctor C).inv ⋙ F ⋙ classHoFunctor D ≅ G :=
    Functor.isoWhiskerLeft _ (eqToIso (classHoFunctor_comp_map F).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (classHoFunctor C).asEquivalence.counitIso G ≪≫ G.leftUnitor
  have : G.Full := .of_iso e
  have : G.Faithful := .of_iso e
  exact fun x y => (isHomotopicallyDiscrete_homSpace_ofSimplicial_isoNerve C x y).isWeakEquivalence
    (isHomotopicallyDiscrete_homSpace_ofSimplicial_isoNerve D _ _)
    (bijective_mapπ₀_homSpaceMap _ (isSegalSpace_zeroSlice (isCompleteNFoldSegal_isoNerve C).1)
      (isSegalSpace_zeroSlice (isCompleteNFoldSegal_isoNerve D).1) x y)

/-- Every object of the idempotent completion is a condensate of one of the category. -/
theorem condensatesExhaust_toKaroubi :
    CondensatesExhaust (ofSimplicial.map (isoNerveMap (toKaroubi C))) := fun z => by
  let P : Karoubi C := isoNerveObj z
  have r : Retract P ((toKaroubi C).obj P.X) :=
    ⟨Karoubi.decompId_i P, Karoubi.decompId_p P, (Karoubi.decompId P).symm⟩
  refine ⟨isoNervePoint P.X, (condenses_iff_nonempty_retract_hoCat
    (isCompleteNFoldSegal_isoNerve _) _ _).2 ?_⟩
  have h₁ : isoNervePoint P = z := isoNervePoint_isoNerveObj z
  have h₂ : objMap (ofSimplicial.map (isoNerveMap (toKaroubi C))) (isoNervePoint P.X) =
    isoNervePoint ((toKaroubi C).obj P.X) := isoNerveMap_app_isoNervePoint _ _
  rw [← h₁, h₂]
  exact ⟨r.map (classHoFunctor (Karoubi C))⟩

/-- A category in which idempotents split is condensation complete. -/
theorem isCondensationComplete_isoNerve (C : Type u) [SmallCategory C] [IsIdempotentComplete C] :
    IsCondensationComplete (ofSimplicial.obj (isoNerve C)) := by
  have : IsIdempotentComplete (hoCat (ofSimplicial.obj (isoNerve C))) :=
    (isIdempotentComplete_iff_of_equivalence (classHoFunctor C).asEquivalence).1 inferInstance
  exact isCondensationComplete_of_isIdempotentComplete_hoCat ⟨_, isCompleteNFoldSegal_isoNerve C⟩

/-- **The condensation completion of a category is its idempotent completion**, with the functor
that sends an object to its identity. -/
theorem isCondensationEnvelope_isoNerve_toKaroubi (C : Type u) [SmallCategory C] :
    IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences 1).Q.map
      (ObjectProperty.homMk (ofSimplicial.map (isoNerveMap (toKaroubi C))) :
        (⟨_, isCompleteNFoldSegal_isoNerve C⟩ : InftyNCat.{u} 1) ⟶
          ⟨_, isCompleteNFoldSegal_isoNerve (Karoubi C)⟩)) :=
  isCondensationEnvelope_map (n := 0) (restrictionEquivalence 0) _ (fun _ _ => trivial)
    (isFullyFaithful_isoNerveMap _) condensatesExhaust_toKaroubi
    (isCondensationComplete_isoNerve (Karoubi C))

/-- **A category is condensation complete exactly when its idempotents split.** -/
theorem isCondensationComplete_isoNerve_iff (C : Type u) [SmallCategory C] :
    IsCondensationComplete (ofSimplicial.obj (isoNerve C)) ↔ IsIdempotentComplete C := by
  refine ⟨fun h => ?_, fun _ => isCondensationComplete_isoNerve C⟩
  let f : (⟨_, isCompleteNFoldSegal_isoNerve C⟩ : InftyNCat.{u} 1) ⟶
      ⟨_, isCompleteNFoldSegal_isoNerve (Karoubi C)⟩ :=
    ObjectProperty.homMk (ofSimplicial.map (isoNerveMap (toKaroubi C)))
  have : IsIso ((HigherCat.levelwiseWeakEquivalences 1).Q.map f) := isIso_of_isCondensationEnvelope
    (n := 0) (restrictionEquivalence 0) h (isCondensationEnvelope_isoNerve_toKaroubi C)
  have hf := InftyNCat.mem_levelwiseWeakEquivalences_of_isIso_Q_map f
  have : (classHoFunctor C ⋙ hoCat.map f.hom).IsEquivalence :=
    have := isEquivalence_hoCat_map_of_levelwise f hf
    inferInstance
  have : (toKaroubi C).IsEquivalence :=
    have : (toKaroubi C ⋙ classHoFunctor (Karoubi C)).IsEquivalence :=
      classHoFunctor_comp_map (toKaroubi C) ▸ this
    Functor.isEquivalence_of_comp_right _ (classHoFunctor (Karoubi C))
  exact (isIdempotentComplete_iff_of_equivalence (toKaroubi C).asEquivalence).2 inferInstance

/-- **The condensation monads of a category and the bimodules between them form its idempotent
completion**: the Segal space of the former has a completion map to the latter. -/
theorem exists_isCompletion_monadsAndBimodules_isoNerve (C : Type u) [SmallCategory C] :
    ∃ φ : monadsAndBimodules (ofSimplicial.obj (isoNerve C)) ⟶
      ofSimplicial.obj (isoNerve (Karoubi C)), IsCompletion φ := by
  obtain ⟨-, T, c, e, hc, -⟩ := isCondensationEnvelope_isoNerve_toKaroubi C
  have hK := isCompleteNFoldSegal_isoNerve (Karoubi C)
  have hN : IsNCategory (ofSimplicial.obj (isoNerve (Karoubi C))) := ⟨hK, fun x y =>
    ⟨FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace hK x y,
      isHomotopicallyDiscrete_homSpace_ofSimplicial_isoNerve (Karoubi C) x y⟩⟩
  obtain ⟨φ, hφ, -⟩ := exists_isWeakEquivalence_isoNerve_hoCat T.property
    fun x y => ((isNCategory_of_iso (n := 1) e.symm hN).2 x y).2
  obtain ⟨g, hg, ht⟩ := exists_cospan_of_iso e
  have := isEquivalence_hoCat_map_of_levelwise g hg
  have := isEquivalence_hoCat_map_of_levelwise _ ht
  let E : hoCat T.obj ⥤ Karoubi C := hoCat.map g.hom ⋙ (hoCat.map (toFibrant _).hom).inv ⋙
    (classHoFunctor (Karoubi C)).inv
  let ψ := φ ≫ ofSimplicial.map (isoNerveMap E)
  have hψ : ∀ k, IsWeakEquivalence (ψ.app k) := fun k =>
    (hφ k).comp (isWeakEquivalence_isoNerveMap_app E _)
  exact ⟨c ≫ ψ, hc.1, hK, hc.2.2.comp_of_isNFoldSegal
    (FurtherTheory.FusionLoops.HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence ψ
      (fun k => T.property.2.1 k.unop) (fun k => hK.2.1 k.unop) hψ) hK.1⟩

end Category

end HigherFusion.Condensation
