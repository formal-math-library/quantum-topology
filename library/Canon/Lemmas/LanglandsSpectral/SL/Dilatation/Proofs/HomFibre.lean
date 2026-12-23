import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.SliceMaps

/-!
# Fibres of restriction on lifted mapping objects

Composition at the end with `q : A ⟶ A'` maps the maps from `B` to `A` restricting to `u` to those
restricting to `u ≫ q`, naturally for the maps of slices; it is a base change of the map to the
compatible pairs.

## Main definitions and results

* `LanglandsSpectral.SliceNerve.homFibrePost`, with
  `LanglandsSpectral.SliceNerve.sliceMaps_precomp`.
* `LanglandsSpectral.SliceNerve.isPullback_homFibrePost`,
  `LanglandsSpectral.SliceNerve.isWeakEquivalence_homFibrePost`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  SimplicialCategory InfinityCat InfinityCat.KanExtensions HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral.SliceNerve

open CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {R A A' B B' B'' : C}

/-- The constant simplices of a morphism. -/
theorem const_mapVertex_app (f : A ⟶ A') {K : SSet.{max u v}} {d : SimplexCategoryᵒᵖ}
    (x : K.obj d) :
    ((SSet.const (mapVertex f) : K ⟶ liftedHom A A').app d x).down = constSimplex f d :=
  rfl

/-- Precomposition takes a constant to the composite. -/
theorem const_preHom (f : B' ⟶ B) (g : B ⟶ A) {K : SSet.{max u v}} :
    (SSet.const (mapVertex g) : K ⟶ liftedHom B A) ≫ preHom f A =
      SSet.const (mapVertex (f ≫ g)) := by
  ext d x
  exact ULift.ext _ _ (sComp_constSimplex f g d)

/-- Composition at the end takes a constant to the composite. -/
theorem const_postHom (g : B ⟶ A) (q : A ⟶ A') {K : SSet.{max u v}} :
    (SSet.const (mapVertex g) : K ⟶ liftedHom B A) ≫ postHom B q =
      SSet.const (mapVertex (g ≫ q)) := by
  ext d x
  exact ULift.ext _ _ (sComp_constSimplex g q d)

/-- Precompositions compose. -/
theorem preHom_comp (f : B'' ⟶ B') (g : B' ⟶ B) (A : C) :
    preHom (f ≫ g) A = preHom g A ≫ preHom f A :=
  (congrArg SSet.uliftFunctor.{u, v}.map (sPrecomp_comp f g A)).trans (Functor.map_comp _ _ _)

/-- The two compositions commute. -/
@[reassoc]
theorem postHom_preHom (f : B' ⟶ B) (q : A ⟶ A') :
    postHom B q ≫ preHom f A' = preHom f A ≫ postHom B' q := by
  ext d x
  exact ULift.ext _ _ (sComp_assoc _ _ _).symm

variable (w : R ⟶ B) {u : R ⟶ A} (q : A ⟶ A') {u' : R ⟶ A'} (h : u ≫ q = u')

/-- Composition at the end on fibres of restriction. -/
def homFibrePost : homFibre w u ⟶ homFibre w u' :=
  pullback.lift (pullback.fst _ _ ≫ postHom B q) (pullback.snd _ _) (by
    rw [Category.assoc, postHom_preHom, pullback.condition_assoc, const_postHom, h])

theorem homFibrePost_fst :
    homFibrePost w q h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ postHom B q :=
  pullback.lift_fst _ _ _

/-- The maps of slices are natural at the end. -/
theorem sliceMaps_precomp :
    sliceMaps w u ≫ mapOver.precomp (restrictSlice q)
        (by rw [restrictSlice_comp, h]) (restrictSlice w) =
      homFibrePost w q h ≫ sliceMaps w u' := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_sliceMaps_ev, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whiskerLeft_sliceMaps_ev, ← whisker_exchange_assoc, restrictSlice_act,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    homFibrePost_fst]

/-- The map to the compatible pairs. -/
abbrev homCorner : liftedHom B A ⟶ pullback (postHom R q) (preHom w A') :=
  pullback.lift (preHom w A) (postHom B q) (postHom_preHom w q).symm

/-- **Composition at the end on fibres is a base change of the map to the compatible pairs.** -/
theorem isPullback_homFibrePost :
    IsPullback (pullback.fst _ _) (homFibrePost w q h) (homCorner w q)
      (pullback.lift (SSet.const (mapVertex u)) (pullback.fst _ _) (by
        rw [const_postHom, h, pullback.condition, SSet.comp_const])) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd (preHom w A') (SSet.const (mapVertex u')))
    (h₃₁ := SSet.const (mapVertex u)) (v₂₂ := pullback.fst (postHom R q) (preHom w A')) ?_ ?_ ?_
  · rw [homFibrePost, pullback.lift_snd, homCorner, pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, homCorner, pullback.lift_fst, pullback.lift_fst,
        SSet.comp_const, pullback.condition, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, homCorner, pullback.lift_snd, pullback.lift_snd,
        homFibrePost_fst]
  · refine IsPullback.of_right (h₁₂ := pullback.snd (postHom R q) (preHom w A'))
      (h₂₂ := postHom R q) (v₁₃ := preHom w A') ?_ ?_
      (IsPullback.of_hasPullback (postHom R q) (preHom w A')).flip
    · rw [pullback.lift_snd, const_postHom, h]
      exact IsPullback.of_hasPullback _ _
    · rw [pullback.lift_fst, SSet.comp_const]

/-- Composition at the end on fibres is a Kan fibration when the map to pairs is. -/
theorem fibration_homFibrePost [Fibration (homCorner w q)] : Fibration (homFibrePost w q h) :=
  HigherCat.fibration_of_isPullback (isPullback_homFibrePost w q h)

/-- The fibres of a restriction that is a Kan fibration are Kan complexes. -/
theorem kanComplex_homFibre (w : R ⟶ B) (u : R ⟶ A) [Fibration (preHom w A)] :
    SSet.KanComplex (homFibre w u) := by
  have : SSet.KanComplex (Δ[0] : SSet.{max u v}) := HigherCat.kanComplex_stdSimplex_zero
  have : Fibration (pullback.snd (preHom w A)
      (SSet.const (mapVertex u) : (Δ[0] : SSet.{max u v}) ⟶ liftedHom R A)) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  exact CobordismProgram.kanComplex_of_fibration
    (pullback.snd (preHom w A) (SSet.const (mapVertex u) : (Δ[0] : SSet.{max u v}) ⟶ liftedHom R A))

variable [∀ X Y : C, SSet.KanComplex (sHom X Y)]

/-- Composition with a weak equivalence is one on fibres. -/
theorem isWeakEquivalence_homFibrePost [Fibration (preHom w A)] [Fibration (preHom w A')]
    (hB : HigherCat.IsWeakEquivalence (postHom B q))
    (hR : HigherCat.IsWeakEquivalence (postHom R q)) :
    HigherCat.IsWeakEquivalence (homFibrePost w q h) := by
  have : SSet.KanComplex (Δ[0] : SSet.{max u v}) := HigherCat.kanComplex_stdSimplex_zero
  exact Export.isWeakEquivalence_of_isPullback_cospan (f := preHom w A) (f' := preHom w A') hB
    (HigherCat.isWeakEquivalence_of_isIso (𝟙 _)) hR (postHom_preHom w q).symm
    (by rw [const_postHom, h, Category.id_comp]) (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm)

end LanglandsSpectral.SliceNerve
