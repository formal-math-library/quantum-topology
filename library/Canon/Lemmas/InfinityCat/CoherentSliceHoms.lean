import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.CoherentSliceArrows
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.FurtherNotions.AffineLine.UnderFibre
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration
import Canon.Lemmas.SSet.ContractibleKan

/-!
# Mapping objects in slices of a coherent nerve

For objects `s` and `y` of a simplicial category with Kan mapping objects the fibre over `y` of the
slice of the coherent nerve under `s` is the mapping object from `s` to `y`, up to weak equivalence.
Restriction of slices along `f : r ⟶ s` is precomposition with `f` on mapping objects. So a map to
the slice under `s` that is constant under `r` extends along a monomorphism after a further
restriction if the corresponding map to the mapping object does.

## Main definitions and results

* `CoherentNerve.homToFibre`: the mapping object maps to the fibre.
* `CoherentNerve.homToFibre_restrictSlice`: restriction is precomposition.
* `CoherentNerve.exists_extension_restrictSlice`: extensions over a fixed vertex under `r`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen
open FurtherTheory.AnimatedEquivalence (bottomFamily bottomFamily_const ι₀_bottomFamily
  ι₁_bottomFamily isConstantAtZero_const)

noncomputable section

namespace SSet

/-- A map into the target of a weak equivalence `e` of Kan complexes comes from one into the source,
up to homotopy: it extends along a monomorphism after a further map if that one does. -/
theorem exists_source_extension {G F : SSet.{u}} [KanComplex G] [KanComplex F] {e : G ⟶ F}
    (he : HigherCat.IsWeakEquivalence e) {K : SSet.{u}} (a : K ⟶ F) :
    ∃ b : K ⟶ G, ∀ {G' F' : SSet.{u}} [KanComplex F'] (e' : G' ⟶ F') (l : G ⟶ G') (m : F ⟶ F'),
      e ≫ m = l ≫ e' → ∀ {M : SSet.{u}} (i : K ⟶ M) [Mono i] (w : M ⟶ G'), i ≫ w = b ≫ l →
        ∃ σ : M ⟶ F', i ≫ σ = a ≫ m := by
  obtain ⟨s, -, hs⟩ := he.exists_homotopyInverse
  refine ⟨a ≫ s, fun e' l m hm M i _ w hw => ?_⟩
  have h : HigherCat.HomotopyClass.mk ((a ≫ s) ≫ l ≫ e') = HigherCat.HomotopyClass.mk (a ≫ m) := by
    have := congrArg (HigherCat.HomotopyClass.postcomp _ m)
      (congrArg (HigherCat.HomotopyClass.precomp a _) hs)
    refine Eq.trans (congrArg HigherCat.HomotopyClass.mk ?_) (this.trans
      (congrArg HigherCat.HomotopyClass.mk ?_))
    · simp only [Category.assoc, hm]
    · simp
  obtain ⟨H⟩ := HigherCat.nonempty_homotopy_of_mk_eq h
  exact exists_extension_of_homotopy i H ⟨w ≫ e', by rw [reassoc_of% hw, Category.assoc]⟩

end SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {r s y : C}

/-- The simplices of maps out of `s`, as maps out of the object below. -/
def belowHom (s y : C) : liftedHom s y ⟶
    liftedHom (C := AdjoinBottom.Obj s) (none : Option C) (some y : Option C) where
  app _ := ↾fun z => ⟨⟨z.down, trivial⟩⟩
  naturality _ _ _ := rfl

variable {L : SSet.{max u v}}

/-- **Restriction of a family of maps** precomposes its members. -/
theorem restrictCylinder_bottomFamily (f : r ⟶ s) (e : L ⟶ liftedHom s y) :
    restrictCylinder f (bottomFamily e) (ι₀_bottomFamily e) =
      bottomFamily (e ≫ SSet.uliftFunctor.{u, v}.map (sPrecomp f y)) := by
  let e' := e ≫ belowHom s y
  have hm : AdjoinBottom.IsMarked (snd L Δ[1]) (bottomFamily e') := fun d x a => by
    change BottomTransfer.bottomObj (none : Option C) (thr (snd L Δ[1]) x a) (some y) = none ↔ _
    generalize thr (snd L Δ[1]) x a = ε
    match ε with
    | 0 => exact iff_of_true rfl rfl
    | 1 => exact iff_of_false (Option.some_ne_none y) one_ne_zero
  have hi : bottomFamily e' ≫ mapOfEnriched (AdjoinBottom.incl s) = bottomFamily e :=
    BottomAction.nerveMap_comp_mapOfEnriched (AdjoinBottom.incl s) (fst L Δ[1] ≫ e') _
      (isConstantAtZero_const y (snd L Δ[1]))
  rw [restrictCylinder, ← eq_markedLift _ hm hi, ← Category.assoc]
  refine (congrArg (· ≫ mapOfEnriched (AdjoinBottom.incl r))
    (BottomAction.nerveMap_comp_mapOfEnriched (AdjoinBottom.restrict f) (fst L Δ[1] ≫ e') _
      (isConstantAtZero_const (C := AdjoinBottom.Obj r) (some y) (snd L Δ[1])))).trans ?_
  exact BottomAction.nerveMap_comp_mapOfEnriched (AdjoinBottom.incl r)
    (m' := (none : Option C)) (m := (some y : Option C)) _
    (isConstantAtZero_const (C := AdjoinBottom.Obj r) (some y) (snd L Δ[1]))
    (isConstantAtZero_const y (snd L Δ[1]))

/-- Every family of maps comes from the universal one. -/
theorem whiskerRight_bottomFamily (e : L ⟶ liftedHom s y) :
    e ▷ Δ[1] ≫ bottomFamily (𝟙 _) = bottomFamily e :=
  (BottomAction.comp_nerveMap _ _ _).trans (BottomAction.nerveMap_congr _ _ _
    (whiskerRight_fst_assoc _ _ _) (SSet.comp_const _ _) (whiskerRight_snd _ _))

/-- The mapping object from `s` to `y` maps to the fibre over `y` of the slice under `s`. -/
def homToFibre (s y : C) : liftedHom s y ⟶
    FurtherNotions.underFibre (vertexOf.{v, u} s) (vertexOf y) :=
  FurtherNotions.toUnderFibre (bottomFamily (𝟙 _)) (ι₀_bottomFamily _) (ι₁_bottomFamily _)

/-- The morphisms are the vertices of the fibre. -/
theorem homToFibre_fst_app (g : r ⟶ y) :
    (homToFibre r y ≫ pullback.fst _ _).app (op ⦋0⦌) ⟨homEquiv' r y g⟩ = sliceVertex g := by
  rw [homToFibre, FurtherNotions.toUnderFibre, pullback.lift_fst]
  let m : (liftedHom r y) _⦋0⦌ := ⟨homEquiv' r y g⟩
  refine altSlice.obj_ext ?_ ?_
  · change ((Δ[0] : SSet.{max u v}) ◁ SSet.yonedaEquiv.symm m) ▷ Δ[1] ≫
      (snd Δ[0] (liftedHom r y) ▷ Δ[1]) ≫ bottomFamily (𝟙 _) =
        fst _ _ ▷ Δ[1] ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (morphismEdge g).edge
    rw [← comp_whiskerRight_assoc, whiskerRight_bottomFamily, whiskerLeft_snd,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const, bottomFamily_const, whiskerRight_snd_assoc]
    rfl
  · change SSet.yonedaEquiv.symm m ≫ SSet.ι₁ ≫ bottomFamily (𝟙 _) =
      SSet.yonedaEquiv.symm (vertexOf y)
    rw [ι₁_bottomFamily, SSet.comp_const, SSet.yonedaEquiv_symm_zero]

/-- The map of fibres over `y` induced by restriction of slices. -/
def restrictFibre (f : r ⟶ s) (y : C) :
    FurtherNotions.underFibre (vertexOf.{v, u} s) (vertexOf y) ⟶
      FurtherNotions.underFibre (vertexOf.{v, u} r) (vertexOf y) :=
  SSet.pullbackFibreMap (restrictSlice f) (restrictSlice_forget f) _

/-- It lies over restriction of slices. -/
@[reassoc]
theorem restrictFibre_fst (f : r ⟶ s) (y : C) :
    restrictFibre f y ≫ pullback.fst _ _ = pullback.fst _ _ ≫ restrictSlice f :=
  SSet.pullbackFibreMap_fst _ (restrictSlice_forget f) _

/-- Restriction of slices is precomposition on the mapping objects. -/
theorem homToFibre_restrictSlice (f : r ⟶ s) (y : C) :
    homToFibre s y ≫ restrictFibre f y =
      SSet.uliftFunctor.{u, v}.map (sPrecomp f y) ≫ homToFibre r y := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, restrictFibre_fst, Category.assoc, homToFibre, homToFibre,
    FurtherNotions.toUnderFibre, FurtherNotions.toUnderFibre, pullback.lift_fst, pullback.lift_fst_assoc,
    altSliceUnder.comp_mk, altSliceUnder.mk, altSliceUnder.mk, lift_restrictSlice]
  congr 1
  refine (comp_restrictCylinder f _ _ (ι₀_bottomFamily _)).symm.trans
    (congrArg (_ ≫ ·) ((restrictCylinder_bottomFamily f (𝟙 _)).trans ?_))
  rw [Category.id_comp, whiskerRight_bottomFamily]

/-- The fibres are Kan complexes. -/
theorem kanComplex_underFibre [SSet.Quasicategory (SimplicialNerve C)] (s y : C) :
    SSet.KanComplex (FurtherNotions.underFibre (vertexOf.{v, u} s) (vertexOf y)) := by
  have : SSet.KanComplex (Δ[0] : SSet.{max u v}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2 inferInstance
  have h : SSet.leftFibrations (pullback.snd (altSlice.forget (SSet.const (vertexOf s) : Δ[0] ⟶ _))
      (SSet.const (X := Δ[0]) (vertexOf y))) := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
    (altSlice.leftFibrations_forget _)
  have := h.fibration_of_kanComplex
  exact CobordismProgram.kanComplex_of_fibration (pullback.snd _ _)

variable [∀ X Y : C, SSet.KanComplex (sHom X Y)]

/-- **The mapping object from `s` to `y` is the fibre over `y` of the slice under `s`**, up to weak
equivalence. -/
theorem isWeakEquivalence_homToFibre (s y : C) : HigherCat.IsWeakEquivalence (homToFibre s y) :=
  FurtherNotions.isWeakEquivalence_toUnderFibre rfl rfl (𝟙 _) (HigherCat.isWeakEquivalence_id _) _ rfl
    _ _

variable [SSet.Quasicategory (SimplicialNerve C)]

/-- Restriction along `f` is a Kan fibration of fibres if precomposition with `f` is one. -/
theorem fibration_restrictFibre (f : r ⟶ s) [∀ y : C, Fibration (sPrecomp f y)] (y : C) :
    Fibration (restrictFibre f y) := by
  have := kanComplex_underFibre r y
  have sq : IsPullback (pullback.fst _ _) (restrictFibre f y) (restrictSlice f)
      (pullback.fst _ _) := by
    refine IsPullback.of_bot ?_ (restrictFibre_fst f y).symm (IsPullback.of_hasPullback _ _)
    rw [restrictSlice_forget, show restrictFibre f y ≫ pullback.snd _ _ = pullback.snd _ _ from
      SSet.pullbackFibreMap_snd _ (restrictSlice_forget f) _]
    exact IsPullback.of_hasPullback _ _
  have h : SSet.leftFibrations (restrictFibre f y) := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) sq (leftFibrations_restrictSlice f)
  exact h.fibration_of_kanComplex

/-- The morphism `g`, as a vertex of the mapping object. -/
abbrev homPoint (g : r ⟶ y) : (liftedHom r y) _⦋0⦌ := ⟨homEquiv' r y g⟩

/-- The fibre over `g` of precomposition with `f`. -/
abbrev precompFibre (f : r ⟶ s) (g : r ⟶ y) : SSet.{max u v} :=
  pullback (SSet.uliftFunctor.{u, v}.map (sPrecomp f y)) (SSet.const (X := Δ[0]) (homPoint g))

/-- The fibre over `g` of restriction along `f`. -/
abbrev restrictionFibre (f : r ⟶ s) (g : r ⟶ y) : SSet.{max u v} :=
  pullback (restrictFibre f y) (SSet.const (X := Δ[0]) (homPoint g) ≫ homToFibre r y)

/-- The first one maps to the second. -/
abbrev precompToRestriction (f : r ⟶ s) (g : r ⟶ y) : precompFibre f g ⟶ restrictionFibre f g :=
  pullback.map _ _ _ _ (homToFibre s y) (𝟙 _) (homToFibre r y) (homToFibre_restrictSlice f y).symm
    (Category.id_comp _).symm

/-- It is a weak equivalence of Kan complexes. -/
theorem isWeakEquivalence_precompToRestriction (f : r ⟶ s) [∀ y : C, Fibration (sPrecomp f y)]
    (g : r ⟶ y) : SSet.KanComplex (precompFibre f g) ∧ SSet.KanComplex (restrictionFibre f g) ∧
      HigherCat.IsWeakEquivalence (precompToRestriction f g) := by
  have : SSet.KanComplex (Δ[0] : SSet.{max u v}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2 inferInstance
  have := fibration_restrictFibre f y
  have := SatakeTheory.AnimatedEquivalence.fibration_uliftFunctor_map.{u, v} (sPrecomp f y)
  have := fun s : C => kanComplex_underFibre s y
  have : ∀ s : C, SSet.KanComplex (liftedHom s y) := fun s =>
    (SSet.Ulift.kanComplex_iff _).2 inferInstance
  have := HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback
    (SSet.uliftFunctor.{u, v}.map (sPrecomp f y)) (SSet.const (X := Δ[0]) (homPoint g)))
  have := HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback
    (restrictFibre f y) (SSet.const (X := Δ[0]) (homPoint g) ≫ homToFibre r y))
  exact ⟨CobordismProgram.kanComplex_of_fibration (pullback.snd _ _),
    CobordismProgram.kanComplex_of_fibration (pullback.snd _ _),
    Export.isWeakEquivalence_pullback_map (isWeakEquivalence_homToFibre s y)
      (HigherCat.isWeakEquivalence_id _) (isWeakEquivalence_homToFibre r y) _ _⟩

/-- **Extensions over a vertex under `r`.** A map `a` to the slice under `s` that restricts to the
constant map at `g : r ⟶ y` comes, up to homotopy, from a map `b` to the fibre over `g` of the
mapping objects. If `b` extends along a monomorphism after precomposition with `h : t ⟶ s`, then `a`
extends after restriction along `h`. -/
theorem exists_extension_restrictSlice (f : r ⟶ s) [∀ y : C, Fibration (sPrecomp f y)]
    (g : r ⟶ y) {K : SSet.{max u v}} (a : K ⟶ underSlice s)
    (ha : a ≫ restrictSlice f = SSet.const (sliceVertex g)) :
    ∃ b : K ⟶ liftedHom s y, b ≫ SSet.uliftFunctor.{u, v}.map (sPrecomp f y) =
      SSet.const (homPoint g) ∧
      ∀ {t : C} (h : t ⟶ s) (f' : r ⟶ t) [∀ y : C, Fibration (sPrecomp f' y)], f' ≫ h = f →
        ∀ {M : SSet.{max u v}} (i : K ⟶ M) [Mono i] (w : M ⟶ liftedHom t y),
          i ≫ w = b ≫ SSet.uliftFunctor.{u, v}.map (sPrecomp h y) →
          w ≫ SSet.uliftFunctor.{u, v}.map (sPrecomp f' y) = SSet.const (homPoint g) →
          ∃ σ : M ⟶ underSlice t, i ≫ σ = a ≫ restrictSlice h ∧
            σ ≫ restrictSlice f' = SSet.const (sliceVertex g) := by
  have pt : ∀ Z : SSet.{max u v}, Z ⟶ Δ[0] := fun Z => SSet.stdSimplex.isTerminalObj₀.from Z
  have ht : ∀ {Z : SSet.{max u v}} (b b' : Z ⟶ Δ[0]), b = b' := fun b b' =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext b b'
  have hg : ∀ {Z : SSet.{max u v}} (z : Z ⟶ Δ[0]), z ≫ SSet.const (homPoint g) ≫ homToFibre r y ≫
      pullback.fst _ _ = SSet.const (sliceVertex g) := fun z => by
    rw [← Category.assoc, SSet.comp_const, SSet.const_comp]
    exact congrArg _ (homToFibre_fst_app g)
  obtain ⟨_, _, he⟩ := isWeakEquivalence_precompToRestriction f g
  -- the map to the fibre of the restriction
  have hv : a ≫ altSlice.forget _ = pt K ≫ SSet.const (vertexOf y) := by
    rw [← restrictSlice_forget f, ← Category.assoc, ha, SSet.const_comp, SSet.comp_const]
    exact congrArg _ (forget_sliceVertex g)
  obtain ⟨b, hb⟩ := SSet.exists_source_extension he
    (pullback.lift (pullback.lift a (pt K) hv) (pt K) (pullback.hom_ext (by
      rw [Category.assoc, restrictFibre_fst, pullback.lift_fst_assoc, ha, Category.assoc,
        Category.assoc, hg]) (ht _ _)))
  refine ⟨b ≫ pullback.fst _ _, ?_, fun {t} h f' _ hf {M} i _ w hw hwg => ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  subst hf
  obtain ⟨_, _, -⟩ := isWeakEquivalence_precompToRestriction f' g
  let l : precompFibre (f' ≫ h) g ⟶ precompFibre f' g := pullback.map _ _ _ _
    (SSet.uliftFunctor.{u, v}.map (sPrecomp h y)) (𝟙 _) (𝟙 _)
    (by rw [sPrecomp_comp, Functor.map_comp, Category.comp_id]) rfl
  let m : restrictionFibre (f' ≫ h) g ⟶ restrictionFibre f' g := pullback.map _ _ _ _
    (restrictFibre h y) (𝟙 _) (𝟙 _) (pullback.hom_ext (by
      rw [Category.comp_id, restrictFibre_fst, Category.assoc, restrictFibre_fst,
        restrictFibre_fst_assoc, restrictSlice_comp]) (ht _ _)) rfl
  have hl : l ≫ pullback.fst _ _ = pullback.fst _ _ ≫ _ := pullback.lift_fst _ _ _
  have hm : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ _ := pullback.lift_fst _ _ _
  obtain ⟨σ, hσ⟩ := hb (precompToRestriction f' g) l m (pullback.hom_ext (by
      rw [Category.assoc, hm, Category.assoc, pullback.lift_fst, reassoc_of% hl,
        pullback.lift_fst_assoc, Category.assoc]
      rw [homToFibre_restrictSlice]) (ht _ _)) i
    (pullback.lift w (pt M) (by rw [hwg, SSet.comp_const]))
    (pullback.hom_ext (by
      rw [Category.assoc, Category.assoc, pullback.lift_fst, hl, hw, Category.assoc]) (ht _ _))
  refine ⟨σ ≫ pullback.fst _ _ ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [reassoc_of% hσ, reassoc_of% hm, pullback.lift_fst_assoc, restrictFibre_fst,
      pullback.lift_fst_assoc]
  · rw [Category.assoc, Category.assoc, ← restrictFibre_fst, pullback.condition_assoc,
      Category.assoc, ← Category.assoc, hg]

end CoherentNerve

end
