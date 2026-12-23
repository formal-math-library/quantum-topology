/-
Ribbons and marked points of the unit colour may be left out.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.UnmarkedGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.ExtraPoints
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.FilledGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.StrictModel

/-!
# Ribbons and marked points of the unit colour

In the Reshetikhin–Turaev theory of a modular category ribbons of the unit colour, and marked points
of this colour, may be left out.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.CarriesFilledGraphs`: isomorphisms of the state spaces carry
  the maps of graphs to those of the graphs with more ribbons of the unit colour.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_carriesFilledGraphs`: there are such isomorphisms.
-/

open CategoryTheory DefectTQFT DefectTQFT.RT DGGPR MonoidalCategory Set
open DefectTQFT.RT.Recolour (liftMark liftSurface mark surfaceWith)
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyValue (HasPrimeUnit)
open FieldTheoryResults.RTDefect (map_eq_of_figure_eq)

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The isomorphisms `u` for new marked points of the unit colour carry the maps of graphs to those
of the graphs with more ribbons of the unit colour. -/
def CarriesFilledGraphs {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {r : k} (Z : RTTheory k θ r)
    (u : ∀ (S : DecoratedSurface C) (A : Set (MarkedPoint C S.surface)) (hA : A ⊆ S.marks),
      (∀ p ∈ S.marks \ A, p.colour = 𝟙_ C) → (Z.obj (partSurface S A hA) ≅ Z.obj S)) : Prop :=
  ∀ {S S' : DecoratedSurface C} {A : Set (MarkedPoint C S.surface)}
    {A' : Set (MarkedPoint C S'.surface)} {hA : A ⊆ S.marks} {hA' : A' ⊆ S'.marks}
    (h : ∀ p ∈ S.marks \ A, p.colour = 𝟙_ C) (h' : ∀ p ∈ S'.marks \ A', p.colour = 𝟙_ C)
    {W : BordismB S.surface S'.surface}
    {G : CobordismGraph (S := partSurface S A hA) (S' := partSurface S' A' hA') W}
    {G' : CobordismGraph (S := S) (S' := S') W} (n : ℤ), IsFilledGraph G G' →
    Z.map (S := partSurface S A hA) (T := partSurface S' A' hA') ⟨W, G, n⟩ ≫ (u S' A' hA' h').hom =
      (u S A hA h).hom ≫ Z.map (⟨W, G', n⟩ : DecoratedCobordism S S')

section Model

variable {V : Type (v + 1)} [Category.{v} V] {C : Type u} [Category.{v} C] {F : V ⥤ C}
  {s : C → IsoGraph F}

/-- The marked points with chosen colours lie over the given ones. -/
theorem eq_mark_image_liftMark (hs : ∀ c, IsoGraph.snd.obj (s c) = c)
    {R : BordismB.ClosedOrientedManifold 2} (A : Set (MarkedPoint C R)) :
    A = mark IsoGraph.snd '' (liftMark s '' A) := by
  rw [image_image]
  refine Eq.symm ((image_congr fun p _ => ?_).trans (image_id _))
  obtain ⟨pt, pos, vec, hvec, col⟩ := p
  exact congrArg (MarkedPoint.mk pt pos vec hvec) (hs col)

/-- The marked points with chosen colours. -/
theorem colour_eq_of_mem_liftMark (hs : ∀ c, IsoGraph.snd.obj (s c) = c)
    {R : BordismB.ClosedOrientedManifold 2} (A : Set (MarkedPoint C R)) :
    ∀ p ∈ liftMark s '' A, p.colour = s (IsoGraph.snd.obj p.colour) := by
  rintro _ ⟨p, -, rfl⟩
  exact congrArg s (hs _).symm

variable [MonoidalCategory V] [MonoidalCategory C] [BraidedCategory V] [RigidCategory V]
  [IsStrict V] [HasPrimeUnit V] [BraidedCategory C] [RigidCategory C] [F.Braided] {k : Type v}
  [Field k] [IsAlgClosed k] [Preadditive V] [Linear k V] [MonoidalPreadditive V]
  [MonoidalLinear k V] [Preadditive C] [Linear k C] [F.Additive] [F.Linear k] [F.IsEquivalence]
  {θV : 𝟭 V ≅ 𝟭 V} {θ : 𝟭 C ≅ 𝟭 C} {r : k}

variable (hθV : TensorCat.IsModular k θV) (hr : r ^ 2 = TensorCat.premodularDim k θV)
  (h : TensorCat.PreservesTwist F θV θ) (ZV : RTTheory k θV r) (Z : RTTheory k θ r)
  (hs : ∀ c, IsoGraph.snd.obj (s c) = c) (hs1 : s (𝟙_ C) = 𝟙_ (IsoGraph F))

include hθV hr ZV hs

/-- Cylinders of which an identity cylinder is visible are inverse to each other. -/
theorem map_comp_map_eq_id {T : DecoratedSurface (IsoGraph F)}
    {B B' : Set (MarkedPoint (IsoGraph F) T.surface)} {hB : B ⊆ T.marks} {hB' : B' ⊆ T.marks}
    {e : visibleMarks T = visibleMarks (partSurface T B hB)}
    {e' : visibleMarks T = visibleMarks (partSurface T B' hB')}
    {M : DecoratedCobordism (partSurface T B hB) (partSurface T B' hB')}
    {N : DecoratedCobordism (partSurface T B' hB') (partSurface T B hB)}
    (hM : DecoratedCobordism.IsMappingCylinder
      (S := eraseSurface (surfaceWith IsoGraph.fst T _ rfl) _ rfl)
      (S' := eraseSurface (surfaceWith IsoGraph.fst T _ rfl) _ rfl)
      (Diffeomorph.refl _ T.surface.carrier _) (visible M e e'))
    (hN : DecoratedCobordism.IsMappingCylinder
      (S := eraseSurface (surfaceWith IsoGraph.fst T _ rfl) _ rfl)
      (S' := eraseSurface (surfaceWith IsoGraph.fst T _ rfl) _ rfl)
      (Diffeomorph.refl _ T.surface.carrier _) (visible N e' e))
    (hcol : ∀ p ∈ B, p.colour = s (IsoGraph.snd.obj p.colour))
    {A A' : Set (MarkedPoint C T.surface)} (hA : A = mark IsoGraph.snd '' B)
    (hA' : A' = mark IsoGraph.snd '' B') :
    Z.map (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects M hA hA') ≫
      Z.map (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects N hA' hA) =
        𝟙 (Z.obj (surfaceWith IsoGraph.snd (partSurface T B hB) A hA)) := by
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (partSurface T B hB)
  have hZ := Z.isGraphTQFT.1
  have hZV := ZV.isGraphTQFT.1
  have e₁ := hZV.map_id _ _ hM
  have e₂ := hZV.map_id _ _ hN
  have e₃ := hZV.map_id _ _ (isMappingCylinder_visible e e hI)
  have e₄ := hZ.map_id _ _ (Recolour.isMappingCylinder
    (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects (hA := hA) (hB := hA) hI)
  have key := comp_snd_eq_of_visible hθV hr h ZV Z hs hcol hcol hA hA hA' hA e e e' e
    (M₁ := M) (M₂ := N) (N₁ := I) (N₂ := I)
    ((congrArg₂ (· ≫ ·) e₁ e₂).trans (congrArg₂ (· ≫ ·) e₃ e₃).symm)
  exact key.trans ((congrArg₂ (· ≫ ·) e₄ e₄).trans (Category.comp_id _))

variable (hs1 : s (𝟙_ C) = 𝟙_ (IsoGraph F))

include hs1

/-- New marked points of the unit colour give an isomorphism. -/
theorem exists_iso_of_beginning (S : DecoratedSurface C) (A : Set (MarkedPoint C S.surface))
    (hA : A ⊆ S.marks) (h1 : ∀ p ∈ S.marks \ A, p.colour = 𝟙_ C) :
    ∃ (e : visibleMarks (liftSurface s S) = visibleMarks (partSurface (liftSurface s S)
        (liftMark s '' A) (image_mono hA)))
      (U : DecoratedCobordism (partSurface (liftSurface s S) (liftMark s '' A) (image_mono hA))
        (liftSurface s S)) (u : Z.obj (partSurface S A hA) ≅ Z.obj S),
      DecoratedCobordism.IsMappingCylinder
        (S := eraseSurface (surfaceWith IsoGraph.fst (liftSurface s S) _ rfl) _ rfl)
        (S' := eraseSurface (surfaceWith IsoGraph.fst (liftSurface s S) _ rfl) _ rfl)
        (Diffeomorph.refl _ S.surface.carrier _) (visible U e rfl) ∧
      u.hom = Z.map (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects U
        (eq_mark_image_liftMark hs A) (eq_mark_image_liftMark hs S.marks)) := by
  have h1' : ∀ p ∈ (liftSurface s S).marks \ liftMark s '' A, p.colour = 𝟙_ (IsoGraph F) := by
    rintro _ ⟨⟨p, hp, rfl⟩, hA⟩
    exact (congrArg s (h1 p ⟨hp, fun hp' => hA (mem_image_of_mem _ hp')⟩)).trans hs1
  obtain ⟨U, hU⟩ := exists_visible_beginning (liftSurface s S) (image_mono hA) h1'
  obtain ⟨E, hE⟩ := exists_visible_ending (liftSurface s S) (image_mono hA) h1'
  exact ⟨visibleMarks_part (liftSurface s S) (image_mono hA) h1', U,
    ⟨Z.map (Recolour.cobordism _ U _ _),
      Z.map (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects E
        (eq_mark_image_liftMark hs S.marks) (eq_mark_image_liftMark hs A)),
      map_comp_map_eq_id hθV hr h ZV Z hs (hB' := subset_rfl) hU hE
        (colour_eq_of_mem_liftMark hs A) _ _,
      map_comp_map_eq_id hθV hr h ZV Z hs (hB := subset_rfl) hE hU
        (colour_eq_of_mem_liftMark hs S.marks) _ _⟩, hU, rfl⟩

include h

/-- The isomorphisms by means of a strict model. -/
theorem exists_carriesFilledGraphs_of_model : ∃ u, CarriesFilledGraphs Z u := by
  choose e U u hU hu using exists_iso_of_beginning hθV hr h ZV Z hs hs1
  refine ⟨u, fun {S S' A A' hA hA'} h₀ h₁ {W G G'} n hG => ?_⟩
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  have hZ := Z.isGraphTQFT.1
  have hZV := ZV.isGraphTQFT.1
  let M : DecoratedCobordism (partSurface (liftSurface s S) (liftMark s '' A) (image_mono hA))
      (partSurface (liftSurface s S') (liftMark s '' A') (image_mono hA')) :=
    ⟨W, liftGraph R₂ hs G, n⟩
  let N : DecoratedCobordism (liftSurface s S) (liftSurface s S') := ⟨W, liftGraph R₂ hs G', n⟩
  have e₁ := hZV.map_id _ _ (hU S A hA h₀)
  have e₂ := hZV.map_id _ _ (hU S' A' hA' h₁)
  have e₃ : ZV.map (visible M (e S A hA h₀) (e S' A' hA' h₁)) = ZV.map (visible N rfl rfl) :=
    map_eq_of_figure_eq hZV ((figure_visible M _ _).trans
      ((hG.eraseFigure_eq R₂ hs hs1).trans (figure_visible N rfl rfl).symm)) n
  have key := comp_snd_eq_of_visible hθV hr h ZV Z hs (colour_eq_of_mem_liftMark hs A)
    (colour_eq_of_mem_liftMark hs S'.marks) (eq_mark_image_liftMark hs A)
    (eq_mark_image_liftMark hs S'.marks) (eq_mark_image_liftMark hs A')
    (eq_mark_image_liftMark hs S.marks) (e S A hA h₀) rfl (e S' A' hA' h₁) rfl
    (M₁ := M) (M₂ := U S' A' hA' h₁) (N₁ := U S A hA h₀) (N₂ := N)
    ((congrArg₂ (· ≫ ·) e₃ e₂).trans ((Category.comp_id _).trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) e₁.symm))))
  have e₄ : Z.map (S := partSurface S A hA) (T := partSurface S' A' hA') ⟨W, G, n⟩ =
      Z.map (Recolour.cobordism R₂ M (eq_mark_image_liftMark hs A)
        (eq_mark_image_liftMark hs A')) :=
    map_eq_of_figure_eq hZ ((mapFigure_liftGraph R₂ hs G).symm.trans
      (Recolour.figure_graph R₂ (liftGraph R₂ hs G)).symm) n
  have e₅ : Z.map ⟨W, G', n⟩ = Z.map (Recolour.cobordism R₂ N
      (eq_mark_image_liftMark hs S.marks) (eq_mark_image_liftMark hs S'.marks)) :=
    map_eq_of_figure_eq hZ ((mapFigure_liftGraph R₂ hs G').symm.trans
      (Recolour.figure_graph R₂ (liftGraph R₂ hs G')).symm) n
  exact (congrArg₂ (· ≫ ·) e₄ (hu S' A' hA' h₁)).trans
    (key.trans (congrArg₂ (· ≫ ·) (hu S A hA h₀) e₅).symm)

end Model

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsModular k θ) {r : k} (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (Z : RTTheory k θ r)

include hθ hr

/-- **Ribbons and marked points of the unit colour may be left out.** -/
theorem exists_carriesFilledGraphs : ∃ u, CarriesFilledGraphs Z u := by
  classical
  obtain ⟨V, _, _, _, _, _, _, _, _, θV, F, _, _, _, _, hF, hV, _, _, -⟩ :=
    exists_strict_modular_model hθ
  have : TensorCat.IsFusion k C := hθ.1.1
  obtain ⟨l⟩ := this.toIsMultifusion.toIsMultitensor.rigid
  let _ : RigidCategory C :=
    { toRightRigidCategory := inferInstance, toLeftRigidCategory := l.toLeftRigidCategory }
  have hrV : r ^ 2 = TensorCat.premodularDim k θV := hr.trans (TensorCat.premodularDim_map k F hF)
  obtain ⟨ZV, -⟩ := exists_rtTheory_of_isModular hV hrV
  let s (c : C) : IsoGraph F :=
    if c = 𝟙_ C then 𝟙_ (IsoGraph F) else ⟨F.objPreimage c, c, F.objObjPreimageIso c⟩
  refine exists_carriesFilledGraphs_of_model hV hrV hF ZV Z (s := s) (fun c => ?_) (if_pos rfl)
  dsimp only [s]
  split_ifs with h
  exacts [h.symm, rfl]

end FurtherTheorems.GeneralisedOrbifolds

end
