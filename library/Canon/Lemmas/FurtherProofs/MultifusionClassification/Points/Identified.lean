/-
Identifications of the centres of a multifusion 2-category are universal characters.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dominant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Families
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.EndUnit
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Character
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Finiteness
import Mathlib.CategoryTheory.Elements

/-!
# Identifications are universal characters

Let `π : E ⥤ F` be a dominant functor of symmetric multifusion categories and `A` the algebra of `E`
with a universal character along `π`.  An identification of the centres of a multifusion 2-category
with `π` is the same as a universal character of `A` along its central functor.
-/

universe w u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

open scoped MonObj

namespace FurtherProofs.MultifusionClassification

/-- Every object is a retract of a value of a dominant functor. -/
theorem exists_retract_of_isDominant (k : Type u) [Field k] {E F : Type (u + 1)} [Category.{u} E]
    [Preadditive E] [Category.{u} F] [Preadditive F] [Linear k F] [Limits.HasFiniteBiproducts E]
    [IsLocallyFinite k F] [IsSemisimple F] {π : E ⥤ F} [π.Additive] (h : IsDominant π) (Y : F) :
    ∃ X : E, Nonempty (Retract Y (π.obj X)) := by
  obtain ⟨n, T, ⟨p⟩⟩ := generates_of_isDominant k h Y
  refine ⟨Limits.biproduct T, ⟨⟨∑ i, p.s i ≫ π.map (Limits.biproduct.ι T i),
    ∑ i, π.map (Limits.biproduct.π T i) ≫ p.r i, ?_⟩⟩⟩
  rw [← p.sum_s_r, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [Category.assoc, ← π.map_comp_assoc, Limits.biproduct.ι_π_self, π.map_id, Category.id_comp]
  · intro j _ hj
    rw [Category.assoc, ← π.map_comp_assoc, Limits.biproduct.ι_π_ne _ hj.symm, π.map_zero,
      Limits.zero_comp, Limits.comp_zero]
  · simp

variable {k : Type u} [Field k] {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F] {π : E ⥤ F} [π.Braided] {A : E} [MonObj A]
  (e : UniversalCharacter π A)

/-- The universal character of an identified multifusion 2-category. -/
def identifiedCharacter (X : Identified (k := k) π) :
    UniversalCharacter (X.toCentralCat.central.fn 0) A := by
  have := X.identification.centre_linear.2.2.1
  have := X.identification.centre_linear.2.2.2
  have := X.identification.square_isMonoidal
  exact e.map X.identification.centre X.identification.square.symm
    (inferInstanceAs (NatTrans.IsMonoidal X.identification.square.inv))

/-- The universal characters of identified multifusion 2-categories. -/
def toCharacters : Identified (k := k) π ⥤ (characters k A).Elements where
  obj X := ⟨⟨X.toCentralCat, X.identification.isMultifusion, X.identification.isEquivalence_lift⟩,
    identifiedCharacter e X⟩
  map {X Y} Φ := ⟨⟨Φ.1, Φ.2.1⟩, by
    obtain ⟨δ, hδ, h⟩ := Φ.2.2
    refine UniversalCharacter.ext ?_
    rw [← cancel_epi ((Φ.1.compat.iso 0).hom.app A)]
    refine (hom_comp_push _ _ _).trans ?_
    change (Φ.1.functor.endMap 0).map (X.identification.square.hom.app A ≫
        X.identification.centre.map e.hom ≫ _) ≫ _ =
      (Φ.1.compat.iso 0).hom.app A ≫ Y.identification.square.hom.app A ≫
        Y.identification.centre.map e.hom ≫ _
    have h1 := δ.hom.naturality e.hom
    rw [← reassoc_of% h A, ← reassoc_of% h1, isMonoidal_comp_η δ.hom hδ]
    simp⟩

instance : (toCharacters (k := k) e).Faithful where
  map_injective h := Subtype.ext (congrArg (fun t => t.1.1) h)

variable [IsMultifusion k E] [IsMultifusion k F]

/-- Weak equivalences that respect the universal characters respect the identifications. -/
theorem isMorphism_of_push (h : IsDominant π) {X Y : Identified (k := k) π}
    {Φ : X.toCentralCat ⟶ Y.toCentralCat}
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.functor)
    (hχ : push (Φ.functor.endMap 0) (Φ.compat.iso 0) (identifiedCharacter e X).hom =
      (identifiedCharacter e Y).hom) : Identified.IsMorphism Φ := by
  have hE : ∀ X : E, ∃ Y : E, Nonempty (ExactPairing X Y) := fun X => by
    obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := E)
    exact ⟨Xᘁ, ⟨inferInstance⟩⟩
  have := X.identification.centre_linear.1
  have := Y.identification.centre_linear.1
  have := X.identification.square_isMonoidal
  have := Y.identification.square_isMonoidal
  have := Φ.compat.isMonoidal 0
  have := LinearGrayCat.Functor.endMap_additive Φ.functor 0
  let κ : π ⋙ X.identification.centre ⋙ Φ.functor.endMap 0 ≅ π ⋙ Y.identification.centre :=
    (Functor.associator _ _ _).symm ≪≫
      (Functor.isoWhiskerRight X.identification.square (Φ.functor.endMap 0)).symm ≪≫
        Φ.compat.iso 0 ≪≫ Y.identification.square
  have hκ : NatTrans.IsMonoidal κ.hom :=
    (inferInstance : NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight X.identification.square.inv (Φ.functor.endMap 0) ≫
        (Φ.compat.iso 0).hom ≫ Y.identification.square.hom))
  have hκ' (x : E) : κ.hom.app x = (Φ.functor.endMap 0).map (X.identification.square.inv.app x) ≫
      (Φ.compat.iso 0).hom.app x ≫ Y.identification.square.hom.app x :=
    Category.id_comp _
  obtain ⟨σ, hσ, hσκ⟩ := exists_iso_of_evaluation (generates_of_isDominant k h) hE e.bijective κ
    hκ (by
      have h1 : X.identification.square.inv.app A ≫ (identifiedCharacter e X).hom =
          X.identification.centre.map e.hom ≫ Functor.OplaxMonoidal.η X.identification.centre :=
        X.identification.square.inv_hom_id_app_assoc A _
      have h2 : (Φ.compat.iso 0).hom.app A ≫ Y.identification.square.hom.app A ≫
          Y.identification.centre.map e.hom ≫ Functor.OplaxMonoidal.η Y.identification.centre =
            (Φ.functor.endMap 0).map (identifiedCharacter e X).hom ≫
              Functor.OplaxMonoidal.η (Φ.functor.endMap 0) :=
        (congrArg ((Φ.compat.iso 0).hom.app A ≫ ·) hχ.symm).trans (hom_comp_push _ _ _)
      rw [hκ', Category.assoc, Category.assoc, h2, ← Functor.map_comp_assoc, h1]
      simp)
  refine ⟨hΦ, σ, hσ, fun x => ?_⟩
  rw [hσκ, hκ', ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- The functor to universal characters is full. -/
theorem full_toCharacters (h : IsDominant π) : (toCharacters (k := k) e).Full where
  map_surjective g :=
    ⟨⟨g.1.1, isMorphism_of_push e h g.1.2 (congrArg UniversalCharacter.hom g.2)⟩, rfl⟩

/-- **Every universal character is that of an identification.** -/
theorem essSurj_toCharacters [IsAlgClosed k] [π.Additive] [π.Linear k] [IsCommMonObj A]
    (h : IsDominant π) : (toCharacters (k := k) e).EssSurj where
  mem_essImage := by
    rintro ⟨C, χ⟩
    have hE : ∀ X : E, ∃ Y : E, Nonempty (ExactPairing X Y) := fun X => by
      obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := E)
      exact ⟨Xᘁ, ⟨inferInstance⟩⟩
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
    have := IsMultitensor.monoidalLinear (k := k) (C := E)
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := F)
    have := isMultifusion_endUnit C.isMultifusion
    have := IsLocallyFinite.hasFiniteBiproducts k (C.toCentralCat.toGrayCat.EndUnit 0)
    have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
      (C := C.toCentralCat.toGrayCat.EndUnit 0)
    have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k) (C := F)
    have := IsLocallyFinite.hasFiniteBiproducts k E
    have := C.isEquivalence_lift
    have := (C.toCentralCat.central.linear 0).1
    have := (C.toCentralCat.central.linear 0).2
    obtain ⟨G, _, hGa, hGl, hGf, i, hi, hi'⟩ := exists_extension_of_character (k := k) π
      (C.toCentralCat.central.fn 0) hE (generates_of_isDominant k h) e.hom e.bijective e.one e.mul
      χ.hom χ.one χ.mul
    obtain ⟨_, _⟩ := hGf χ.bijective
    let X : Identified (k := k) π :=
      { toCentralCat := C.toCentralCat
        identification :=
          { isMultifusion := C.isMultifusion
            isEquivalence_lift := C.isEquivalence_lift
            centre := G
            centre_linear := ⟨hGa, hGl, inferInstance, inferInstance⟩
            essImage_centre := by
              have := isStableUnderRetracts_essImage G
              ext b
              refine ⟨fun ⟨f, ⟨j⟩⟩ => ?_, fun hb => ?_⟩
              · obtain ⟨x, ⟨r⟩⟩ := exists_retract_of_isDominant k h f
                have h1 := (C.toCentralCat.central.obj x).mugerCenter_app 0
                exact (mugerCenter _).prop_of_iso j ((mugerCenter _).prop_of_retract (r.map G)
                  ((mugerCenter _).prop_of_iso (i.app x).symm h1))
              · obtain ⟨z, s, r, hsr⟩ := exists_retract_of_mugerCenter (fun i j => by
                  obtain rfl := Subsingleton.elim 0 i
                  obtain rfl := Subsingleton.elim 0 j
                  exact C.isMultifusion.isFiniteSemisimpleTwoCategory) C.isMultifusion.hasDuals hb
                let J := C.toCentralCat.central.lift
                let j : z.app 0 ≅ G.obj (π.obj (J.objPreimage z)) :=
                  ((LinearGrayCat.CentralEnd.eval 0).mapIso (J.objObjPreimageIso z)).symm ≪≫
                    (i.app _).symm
                exact G.essImage.prop_of_retract (⟨s ≫ j.hom, j.inv ≫ r, by simpa⟩ : Retract b _)
                  (G.obj_mem_essImage _)
            square := i.symm
            square_isMonoidal := (inferInstance : NatTrans.IsMonoidal i.inv) } }
    refine ⟨X, ⟨eqToIso (congrArg (Sigma.mk _) (UniversalCharacter.ext ?_))⟩⟩
    exact (congrArg (i.inv.app A ≫ ·) hi'.symm).trans (i.inv_hom_id_app_assoc A χ.hom)

end FurtherProofs.MultifusionClassification
