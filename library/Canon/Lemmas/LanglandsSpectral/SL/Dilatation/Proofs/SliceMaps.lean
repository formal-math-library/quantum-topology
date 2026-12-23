import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.SliceAction

/-!
# Maps of slices over a slice are maps under its object

For `u : R ⟶ A` and `w : R ⟶ B` the simplices of maps from `B` to `A` which restrict to `u` act
as maps from the slice under `A` to the slice under `B` over the slice under `R`.  This is a weak
equivalence when precomposition with `w` is a Kan fibration.

## Main definitions and results

* `LanglandsSpectral.SliceNerve.homFibre`: the maps restricting to `u`.
* `LanglandsSpectral.SliceNerve.sliceMaps`: the maps of slices,
  `LanglandsSpectral.SliceNerve.isWeakEquivalence_sliceMaps`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  SimplicialCategory InfinityCat InfinityCat.KanExtensions HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral.SliceNerve

open CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {R A B : C}

/-- The simplices of maps from `B` to `A` restricting to `u` along `w`. -/
abbrev homFibre (w : R ⟶ B) (u : R ⟶ A) : SSet.{max u v} :=
  pullback (preHom w A) (SSet.const (mapVertex u) : (Δ[0] : SSet.{max u v}) ⟶ liftedHom R A)

/-- The action, over the slice under `R`. -/
theorem whiskerLeft_fst_act_restrictSlice (w : R ⟶ B) (u : R ⟶ A) :
    ((underSlice A ◁ pullback.fst (preHom w A) (SSet.const (mapVertex u))) ≫ act B A) ≫
      restrictSlice w = fst (underSlice A) (homFibre w u) ≫ restrictSlice u := by
  rw [Category.assoc, act_restrictSlice, ← whiskerLeft_comp_assoc, pullback.condition,
    SSet.comp_const]
  refine (congrArg (· ≫ act R A) ?_).trans (act_const _ u)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [whiskerLeft_fst, lift_fst]
  · rw [whiskerLeft_snd, lift_snd, SSet.comp_const]

/-- **The maps of slices over the slice under `R`.** -/
def sliceMaps (w : R ⟶ B) (u : R ⟶ A) :
    homFibre w u ⟶ mapOver (restrictSlice u) (restrictSlice w) :=
  mapOver.curry _ _ ((underSlice A ◁ pullback.fst _ _) ≫ act B A)
    (whiskerLeft_fst_act_restrictSlice w u)

theorem whiskerLeft_sliceMaps_ev (w : R ⟶ B) (u : R ⟶ A) :
    (underSlice A ◁ sliceMaps w u) ≫ mapOver.ev _ _ =
      (underSlice A ◁ pullback.fst _ _) ≫ act B A :=
  mapOver.whiskerLeft_curry_ev _ _ _ _

variable [∀ X Y : C, SSet.KanComplex (sHom X Y)] [SSet.Quasicategory (SimplicialNerve C)]

/-- **They are all the maps of slices up to homotopy.** -/
theorem isWeakEquivalence_sliceMaps (w : R ⟶ B) (u : R ⟶ A)
    [Fibration (preHom w A)] (hw : SSet.leftFibrations (restrictSlice w)) :
    HigherCat.IsWeakEquivalence (sliceMaps w u) := by
  let pt : (Δ[0] : SSet.{max u v}) ⟶ underSlice A := SSet.const (sliceVertex (𝟙 A))
  have : Mono pt := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have hpt : pt ≫ restrictSlice u = SSet.const (sliceVertex u) := by
    rw [SSet.const_comp, restrictSlice_sliceVertex, Category.comp_id]
  have hl : SSet.leftAnodyne pt := by
    have h := InfinityCat.IsStronglyInitial.leftAnodyne (isStronglyInitial_sliceVertex_id A)
    rwa [SSet.yonedaEquiv_symm_zero] at h
  have hp := hw.isWeakEquivalence_precomp pt
    hl hpt
  let e := sliceMaps w u ≫ mapOver.precomp pt hpt (restrictSlice w) ≫
    (mapOver.pointIso (restrictSlice w) (sliceVertex u)).hom
  suffices he : HigherCat.IsWeakEquivalence e from
    (hp.comp (HigherCat.isWeakEquivalence_of_isIso _)).of_comp_right he
  have he₁ : e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ familyInSlice B A := by
    let j : homFibre w u ⟶ underSlice A ⊗ homFibre w u :=
      lift (SSet.const (sliceVertex (𝟙 A))) (𝟙 _)
    let c : homFibre w u ⟶ (Δ[0] : SSet.{max u v}) ⊗ homFibre w u :=
      lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    have hc : c ≫ (pt ▷ homFibre w u) = j := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [c, j, pt, SSet.comp_const]
    have : e ≫ pullback.fst _ _ = j ≫ (underSlice A ◁ sliceMaps w u) ≫ mapOver.ev _ _ := by
      simp only [e, mapOver.pointIso, Category.assoc, pullback.lift_fst]
      rw [← hc, Category.assoc, ← whisker_exchange_assoc,
        ← mapOver.whiskerLeft_precomp_ev pt hpt]
      simp only [← Category.assoc]
      refine congrArg (· ≫ mapOver.ev _ _) ?_
      refine CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      simp [c]
    rw [this, whiskerLeft_sliceMaps_ev, ← lift_sliceVertex_id_act, ← Category.assoc,
      ← Category.assoc]
    refine congrArg (· ≫ act B A) ?_
    rw [lift_whiskerLeft, comp_lift, Category.id_comp, Category.comp_id, SSet.comp_const]
  let GB := pullback (altSlice.forget (SSet.const (vertexOf B) :
    (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C))
      (SSet.const (vertexOf A) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)
  let GR := pullback (altSlice.forget (SSet.const (vertexOf R) :
    (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C))
      (SSet.const (vertexOf A) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)
  let f' : GB ⟶ GR := SSet.leftFibrations.onFibre (restrictSlice w) (restrictSlice_forget w) _
  have sq₁ : IsPullback (pullback.fst _ _) f' (restrictSlice w) (pullback.fst _ _) := by
    refine IsPullback.of_bot ?_ (SSet.leftFibrations.onFibre_fst _ _ _).symm
      (IsPullback.of_hasPullback _ _)
    rw [restrictSlice_forget, SSet.leftFibrations.onFibre_snd]
    exact IsPullback.of_hasPullback _ _
  let z : (Δ[0] : SSet.{max u v}) ⟶ GR :=
    pullback.lift (SSet.const (sliceVertex u)) (𝟙 _) (by
      rw [SSet.const_comp, forget_sliceVertex, SSet.comp_const])
  let a : pullback (restrictSlice w) (SSet.const (sliceVertex u)) ⟶ GB :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
      rw [← restrictSlice_forget w, ← Category.assoc, pullback.condition, Category.assoc,
        SSet.const_comp, forget_sliceVertex])
  have h' : IsPullback a (pullback.snd (restrictSlice w) (SSet.const (sliceVertex u))) f' z := by
    refine IsPullback.of_right ?_ ?_ sq₁
    · simp only [a, z, pullback.lift_fst]
      exact IsPullback.of_hasPullback _ _
    · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [f', a, z, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.condition]
  have kGB : SSet.KanComplex GB :=
    InfinityCat.kanComplex_fibre_of_leftFibration (altSlice.leftFibrations_forget _) _
  have kGR : SSet.KanComplex GR :=
    InfinityCat.kanComplex_fibre_of_leftFibration (altSlice.leftFibrations_forget _) _
  have : SSet.KanComplex (Δ[0] : SSet.{max u v}) := HigherCat.kanComplex_stdSimplex_zero
  have hf' : SSet.leftFibrations f' :=
    SSet.leftFibrations.rlp_onFibre (W := SSet.leftHornInclusions) _ _ hw _
  have : Fibration f' := hf'.fibration_of_kanComplex
  have hf : preHom w A ≫ familyInFibre R A = familyInFibre B A ≫ f' := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [f', Category.assoc, familyInFibre, pullback.lift_fst,
      pullback.lift_fst_assoc]
    rw [← lift_sliceVertex_id_act, ← lift_sliceVertex_id_act, Category.assoc, act_restrictSlice,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ act R A) ?_
    rw [comp_lift, SSet.comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
  have hg : (SSet.const (mapVertex u) : (Δ[0] : SSet.{max u v}) ⟶ _) ≫ familyInFibre R A =
      𝟙 _ ≫ z := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [z, Category.assoc, familyInFibre, pullback.lift_fst, Category.id_comp]
    rw [SSet.const_comp, familyInSlice_app_morphism]
  refine Export.isWeakEquivalence_of_isPullback_cospan (isWeakEquivalence_familyInFibre B A)
    (HigherCat.isWeakEquivalence_of_isIso (𝟙 _)) (isWeakEquivalence_familyInFibre R A) hf hg
    (IsPullback.of_hasPullback _ _) h' (ω := e) ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [a, Category.assoc, familyInFibre, pullback.lift_fst]
  exact he₁

end LanglandsSpectral.SliceNerve
