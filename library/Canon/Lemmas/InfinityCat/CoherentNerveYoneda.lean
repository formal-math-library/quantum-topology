import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.FurtherNotions.AccessibleNerve.Representable
import Canon.Lemmas.FurtherNotions.MappingSpectrum.CorepresentedExact
import Canon.Lemmas.FurtherNotions.MappingSpectrum.SmallFibres
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Yoneda embeddings of parts of a coherent nerve

The simplices of a coherent nerve with given vertices form a small set.  So the twisted arrows of a
part of it are classified by a functor to spaces, and the part has a Yoneda embedding.  The
presheaves in the image of a Yoneda embedding are representable.

See more: Lurie, *Higher topos theory*, Section 5.1.3.

## Main results

* `CoherentNerve.exists_isYonedaEmbedding_of_mono`: parts of a coherent nerve have one.
* `InfinityFoundations.IsYonedaEmbedding.isRepresentable`: the presheaves in its image.
-/

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet Limits InfinityCat InfinityFoundations FurtherNotions.MappingSpectrum

variable {A : SSet.{v + 1}}

/-- The presheaves in the image of a Yoneda embedding are representable. -/
theorem InfinityFoundations.IsYonedaEmbedding.isRepresentable [Quasicategory A]
    {j : A ⟶ presheaves.{v} A} (hj : IsYonedaEmbedding j) (x : A _⦋0⦌) :
    presheaves.IsRepresentable (j.app _ x) := by
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  have hG : lift (𝟙 A.op) (SSet.const x) ≫ adjointFunctor j = presheaves.toHom (j.app _ x) := by
    rw [adjointFunctor, InfinityFoundations.evaluation, ← uncurry_eq, ← homOfVertex_curry_app,
      curry_uncurry]
  have h := IsPullback.of_hasPullback A.twistedDiagonal (lift (𝟙 A.op) (SSet.const x))
  obtain ⟨v, -, hv⟩ := exists_isStronglyInitial_target x h
  obtain ⟨z, -, hz⟩ := exists_isStronglyInitial_of_isClassifiedBySpaces
    (isClassifiedBySpaces_comp hj h) hv
  rw [FurtherNotions.AccessibleNerve.isRepresentable_iff, ← hG]
  obtain ⟨hs₀, hs⟩ := SatakeTheory.ClassifiedFibration.isStronglyInitial_id kanComplexNerve.point.{v}
  let σ := pullbackSymmetry (lift (𝟙 A.op) (SSet.const x) ≫ adjointFunctor j)
    pointedSpacesProjection.{v}
  obtain ⟨f⟩ := hs.nonempty_edge ((pullback.fst pointedSpacesProjection.{v}
    (lift (𝟙 A.op) (SSet.const x) ≫ adjointFunctor j)).app _ (σ.hom.app _ z))
  have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := pointedSpacesProjection.{v}) (g := lift (𝟙 A.op) (SSet.const x) ≫ adjointFunctor j))
      (op ⦋0⦌)) (σ.hom.app _ z)
  have he := isUniversalArrow_of_isStronglyInitial_pullback
    (π := pointedSpacesProjection.{v}) (altSlice.leftFibrations_forget _) hs (σ.hom.app _ z) f
    ((f.map pointedSpacesProjection).ofEq rfl hw) rfl
    ((isStronglyInitial_app_iff_of_isIso σ.hom z).2 hz)
  exact ⟨_, _, he.of_endpoints_eq hs₀ rfl ((f.map pointedSpacesProjection).ofEq hs₀ hw) rfl⟩

namespace CoherentNerve

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]

/-- The twisted arrows between given simplices of a part of a coherent nerve form a small set. -/
theorem small_fibre_twistedDiagonal_of_mono (i : A ⟶ SimplicialNerve C) [Mono i]
    (d : SimplexCategoryᵒᵖ) (t : (A.op ⊗ A).obj d) :
    Small.{v} {x : (edgewiseSubdivision.obj A).obj d // A.twistedDiagonal.app d x = t} := by
  rcases isEmpty_or_nonempty {x : (edgewiseSubdivision.obj A).obj d //
    A.twistedDiagonal.app d x = t} with _ | ⟨⟨y⟩⟩
  · infer_instance
  let E := SimplexCategory.edgewise.obj d.unop
  let J := SimplicialThickening (ULift.{v} (Fin (E.len + 1)))
  let F (x : (edgewiseSubdivision.obj A).obj d) : EnrichedFunctor SSet.{v} J C := i.app (op E) x
  have ho (x : {x : (edgewiseSubdivision.obj A).obj d // A.twistedDiagonal.app d x = t}) (a : J) :
      (F x.1).obj a = (F y.1).obj a := by
    let c := (SimplexCategory.const ⦋0⦌ E a.as.down).op
    have h : A.map c (show A.obj (op E) from x.1) = A.map c (show A.obj (op E) from y.1) :=
      map_const_eq_of_twistedDiagonal (x.2.trans y.2.symm) a.as.down
    exact congrArg (fun z : (SimplicialNerve C) _⦋0⦌ => z.obj ⟨⟨0⟩⟩)
      ((NatTrans.naturality_apply i c _).symm.trans
        ((congrArg (i.app _) h).trans (NatTrans.naturality_apply i c _)))
  refine small_of_injective (β := ∀ a b : J, EnrichedCategory.Hom (V := SSet.{v}) a b ⟶
      EnrichedCategory.Hom (V := SSet.{v}) ((F y.1).obj a) ((F y.1).obj b))
    (f := fun x a b => (F x.1).map a b ≫ eqToHom (by rw [ho x a, ho x b])) fun x x' h => ?_
  have hF : F x.1 = F x'.1 := EnrichedFunctor.ext _ (fun a => (ho x a).trans (ho x' a).symm)
    fun a b => by
      have hab := congrArg (· ≫ eqToHom (congrArg₂ (EnrichedCategory.Hom (V := SSet.{v}))
        (ho x' a).symm (ho x' b).symm)) (congrFun (congrFun h a) b)
      simpa using hab
  exact Subtype.ext (((mono_iff_injective (i.app (op E))).1 inferInstance) hF)

/-- **A part of a coherent nerve has a Yoneda embedding.** -/
theorem exists_isYonedaEmbedding_of_mono [Quasicategory A] (i : A ⟶ SimplicialNerve C) [Mono i] :
    ∃ j : A ⟶ presheaves.{v} A, IsYonedaEmbedding j := by
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have : Quasicategory (A.op ⊗ A) := quasicategory_tensorObj _ _
  obtain ⟨F, hF⟩ := exists_isClassifiedBySpaces (SatakeTheory.leftFibrations_twistedDiagonal A)
    (small_fibre_twistedDiagonal_of_mono i)
  refine ⟨curry F, ?_⟩
  rwa [IsYonedaEmbedding, adjointFunctor, InfinityFoundations.evaluation, ← uncurry_eq,
    uncurry_curry]

end CoherentNerve
