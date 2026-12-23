import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.Generation.CoherentRestriction
import Canon.Lemmas.InfinityCat.MapsOver

/-!
# Fewer maps over a base

Fewer maps over a base span a full part of the infinity-category of maps.  For diagrams these parts
form a diagram, if composition with the maps of the diagrams keeps them.

## Main definitions

* `InfinityCat.mapsOverFunctorMap`: the inclusion, for diagrams.

## Main results

* `InfinityCat.isFullInclusion_mapsOver`, `InfinityCat.isFullInclusion_coreMap`: inclusions of fewer
  maps, and the maps of cores induced by full inclusions, are full inclusions.
* `InfinityCat.exists_comp_mapsOverFunctor_map`: maps that come from an earlier place of the
  diagram, if nothing but the choice of maps changes.
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- The map of cores induced by a full inclusion is a full inclusion. -/
theorem isFullInclusion_coreMap {A B : SSet.{u}} {i : A ⟶ B} (hi : IsFullInclusion i) :
    IsFullInclusion (coreMap i) where
  mono := by
    have := hi.mono
    exact mono_of_mono_fac (coreMap_ι i).symm.symm
  exists_lift f hf := by
    obtain ⟨g, hg⟩ := hi.exists_lift (f ≫ (core B).ι) fun t => by
      obtain ⟨s, hs⟩ := hf t
      exact ⟨s.1, congrArg Subtype.val hs⟩
    refine ⟨Subcomplex.lift g ?_, (cancel_mono (core B).ι).1 hg⟩
    rintro Δ - ⟨t, rfl⟩ e
    refine Generation.isInvertibleEdge_of_isFullInclusion hi _
      (isInvertibleEdge_of_edge_eq ?_ ((f.app Δ t).2 e))
    have := congrArg (fun φ => B.map e.op (φ.app Δ t)) hg
    exact this.symm.trans (NatTrans.naturality_apply i e.op _).symm

variable {B O O' P P' : SSet.{u}} {p : O ⟶ B} {q : P ⟶ B} {A S : Set (O ⟶ P)} {p' : O' ⟶ B}
  {q' : P' ⟶ B} {A' S' : Set (O' ⟶ P')}

theorem mapsOver_mono (h : S ⊆ A) : mapsOver p q S ≤ mapsOver p q A :=
  inf_le_inf_left _ fun _ _ hx v => h (hx v)

/-- Fewer maps span a full part of the infinity-category of maps over a base. -/
theorem isFullInclusion_mapsOver (h : S ⊆ A) :
    IsFullInclusion (Subcomplex.homOfLE (mapsOver_mono h : mapsOver p q S ≤ mapsOver p q A)) where
  mono := inferInstance
  exists_lift f hf := by
    refine ⟨Subcomplex.lift (f ≫ (mapsOver p q A).ι) ?_, rfl⟩
    refine le_inf ?_ (range_le_fullSubcomplex _ fun t => ?_)
    · rintro Δ - ⟨t, rfl⟩
      exact (f.app Δ t).2.1
    · obtain ⟨s, hs⟩ := hf t
      have e : s.1 = (f.app _ t).1 := congrArg (fun z : (mapsOver p q A : SSet.{u}) _⦋0⦌ => z.1) hs
      exact Set.mem_of_eq_of_mem e.symm ((vertex_mem_fullSubcomplex_iff _).1 s.2.2)

/-- Maps that come from others by composition with isomorphisms on both sides lift to those. -/
theorem exists_comp_mapsOverMap (F : O' ⟶ O) (G : P ⟶ P') [IsIso F] [IsIso G] (hF : F ≫ p = p')
    (hG : G ≫ q' = q) (h : ∀ a ∈ A, F ≫ a ≫ G ∈ A') (hS : S' ⊆ A')
    (hS' : ∀ a' ∈ S', ∃ a ∈ A, F ≫ a ≫ G = a') :
    ∃ s : (mapsOver p' q' S' : SSet.{u}) ⟶ (mapsOver p q A : SSet.{u}),
      s ≫ mapsOverMap F G hF hG h = Subcomplex.homOfLE (mapsOver_mono hS) := by
  refine ⟨mapsOverMap (inv F) (inv G) ((IsIso.inv_comp_eq F).2 hF.symm)
    ((IsIso.inv_comp_eq G).2 hG.symm) ?_, (cancel_mono (mapsOver p' q' A').ι).1 ?_⟩
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := hS' a' ha'
    simpa using ha
  have e : ihomMap (F ≫ inv F) (inv G ≫ G) = 𝟙 _ := by
    rw [IsIso.hom_inv_id, IsIso.inv_hom_id]
    exact ihomMap_id
  exact (congrArg ((mapsOver p' q' S').ι ≫ ·) e).trans (Category.comp_id _)

variable {D : Type v} [Category.{w} D] {S : Dᵒᵖ ⥤ SSet.{u}} {T : D ⥤ SSet.{u}}
  (p : S ⟶ (Functor.const _).obj B) (q : T ⟶ (Functor.const _).obj B)
  {A A' : ∀ d, Set (S.obj (op d) ⟶ T.obj d)}
  (hA : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), ∀ a ∈ A d, S.map f.op ≫ a ≫ T.map f ∈ A d')
  (hA' : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), ∀ a ∈ A' d, S.map f.op ≫ a ≫ T.map f ∈ A' d')

/-- The inclusion of fewer maps over a base, for diagrams. -/
def mapsOverFunctorMap (h : ∀ d, A' d ⊆ A d) :
    mapsOverFunctor p q A' hA' ⟶ mapsOverFunctor p q A hA where
  app d := Subcomplex.homOfLE (mapsOver_mono (h d))

theorem isFullInclusion_mapsOverFunctorMap (h : ∀ d, A' d ⊆ A d) (d : D) :
    IsFullInclusion ((mapsOverFunctorMap p q hA hA' h).app d) :=
  isFullInclusion_mapsOver (h d)

/-- Along a map that is an isomorphism on both diagrams, some of the maps at its target come from
maps at its source. -/
theorem exists_comp_mapsOverFunctor_map (h : ∀ d, A' d ⊆ A d) {d d' : D} (f : d ⟶ d')
    [IsIso (S.map f.op)] [IsIso (T.map f)]
    (hf : ∀ a' ∈ A' d', ∃ a ∈ A d, S.map f.op ≫ a ≫ T.map f = a') :
    ∃ s, s ≫ (mapsOverFunctor p q A hA).map f = (mapsOverFunctorMap p q hA hA' h).app d' :=
  exists_comp_mapsOverMap (S.map f.op) (T.map f) ((p.naturality _).trans (Category.comp_id _))
    ((q.naturality _).trans (Category.comp_id _)) (hA f) (h d') hf

end InfinityCat
