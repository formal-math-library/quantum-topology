import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjection
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionAdjunctionPieces
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicClauses
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicLine
import Canon.Lemmas.LanglandsSatake.ClosedDual.ClosedImmersion
import Canon.Lemmas.LanglandsSatake.DirectImageComposition
import Canon.Lemmas.LanglandsSatake.HolonomicPreservation

/-!
# The six operations on holonomic complexes of smooth varieties

The inputs of the formalism of the six operations hold: adjunctions, base change and composition
of direct images are then available on holonomic complexes, and along a proper map `f_! ≅ f_*`, so
that the direct image commutes with duality.

## Main results

* `LanglandsSatake.nonempty_holonomicInputs`
* `LanglandsSatake.nonempty_holBang_iso_holPush`
* `LanglandsSatake.nonempty_holDual_comp_holPush_iso`
* `LanglandsSatake.nonempty_duality_directImage_iso`
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

/-- Lifts to a full subcategory of isomorphic functors are isomorphic. -/
theorem nonempty_lift_iso_lift {C D : Type*} [Category C] [Category D] {Q : ObjectProperty D}
    {F G : C ⥤ D} (hF : ∀ X, Q (F.obj X)) (hG : ∀ X, Q (G.obj X)) (e : F ≅ G) :
    Nonempty (Q.lift F hF ≅ Q.lift G hG) :=
  ⟨Functor.fullyFaithfulCancelRight Q.ι e⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

/-- Duality commutes with inverse images along smooth maps of pure relative dimension. -/
theorem nonempty_holDual_derivedInverseImage_iso {U V : SmoothVariety k} (f : U ⟶ V) (d : ℕ)
    (hf : SmoothOfRelativeDimension d (toSchemeHom f)) :
    Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
      (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj) :=
  haveI : SmoothOfRelativeDimension d f.hom.left := hf
  nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension f.hom d

/-- **The inputs of the six operations hold on holonomic complexes.** -/
theorem nonempty_holonomicInputs : Nonempty (HolonomicInputs P) :=
  ClassicalLanglands.ProperComparison.nonempty_holonomicInputs
    (fun g hg => exists_closedAdjunction P g hg)
    (fun g hg => nonempty_holDual_comp_holPush_iso_of_isClosedImmersion P g hg)
    (P.nonempty_starAdjunction nonempty_holDual_derivedInverseImage_iso
      (fun g hg => nonempty_holDual_comp_holPush_iso_of_isClosedImmersion P g hg)
      fun g hg => haveI := hg; nonempty_holPush_comp P g _)
    (fun g hg => haveI := hg; nonempty_holPush_comp P g _)
    fun X Y => P.nonempty_projectionDual X Y nonempty_holDual_derivedInverseImage_iso

/-- **Along a proper map `f_! ≅ f_*` on holonomic complexes.** -/
theorem nonempty_holBang_iso_holPush {X Y : SmoothVariety k} (f : X ⟶ Y)
    [IsProper (toSchemeHom f)] : Nonempty (P.holBang f ≅ P.holPush f) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  have := X.property.1
  have := X.property.2.1
  have := X.property.2.2
  have := Y.property.1
  have := Y.property.2.1
  have := Y.property.2.2
  have : IsProper f.hom.left := ‹IsProper (toSchemeHom f)›
  obtain ⟨e⟩ := I.nonempty_exceptional_iso_of_projectionDual
    (fun U V => P.nonempty_projectionDual U V nonempty_holDual_derivedInverseImage_iso) f.hom
  exact nonempty_lift_iso_lift _ _ e

/-- **Along a proper map the direct image commutes with duality.** -/
theorem nonempty_holDual_comp_holPush_iso {X Y : SmoothVariety k} (f : X ⟶ Y)
    [IsProper (toSchemeHom f)] :
    Nonempty (P.holDual X ⋙ P.holPush f ≅ (P.holPush f).op ⋙ P.holDual Y) := by
  obtain ⟨e⟩ := nonempty_holBang_iso_holPush P f
  exact ⟨Functor.isoWhiskerLeft (P.holDual X) (e.symm ≪≫ P.holBangIso f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (show P.holDual X ⋙ (P.holDual X).rightOp ≅ 𝟭 _ from
          NatIso.ofComponents (fun M => ((P.holBiduality X).app M.unop).op)
            fun φ => Quiver.Hom.unop_inj ((P.holBiduality X).hom.naturality φ.unop).symm)
        ((P.holPush f).op ⋙ P.holDual Y) ≪≫ Functor.leftUnitor _⟩

/-- Along a proper map the direct image of the dual of a holonomic complex is the dual of its
direct image. -/
theorem nonempty_duality_directImage_iso {X Y : SmoothVariety k} (f : X ⟶ Y)
    [IsProper (toSchemeHom f)]
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj)))
    (hM : holonomicComplexes X.obj M) :
    Nonempty ((directImage f.hom).obj ((duality X.obj).obj (.op M)) ≅
      (duality Y.obj).obj (.op ((directImage f.hom).obj M))) := by
  obtain ⟨e⟩ := nonempty_holDual_comp_holPush_iso (holonomicPreservation (k := k)) f
  exact ⟨(holonomicComplexes Y.obj).ι.mapIso (e.app (.op ⟨M, hM⟩))⟩

end LanglandsSatake

end
