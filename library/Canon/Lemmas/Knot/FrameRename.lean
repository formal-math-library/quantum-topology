/-
Frames of a movie with the darts and the free loops renamed.
-/
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Knot.Beside.FrameFacts
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Renamed frames

A relabelling of an oriented code turns a frame that shows it into a frame that shows the relabelled
code: the link and its diagram stay, and the darts and the free loops get their new names.  The step
that renames them is shown by the product cobordism, in which nothing moves.

## Main definitions and results

* `Knot.Frame.pull`: the darts and the free loops of another code placed on the diagram of a frame.
* `Knot.Frame.rename`: the renamed frame.
* `Knot.Frame.isShownBy_rename`: the product cobordism shows the step that renames.
-/

open scoped Manifold ContDiff
open Diagram

noncomputable section

namespace Knot

variable {X Y : Σ P : PD, P.Orientation}

/-- The link and the diagram of the frame `F`, on which the dart `d` of the code `Y` is placed where
`F` places the dart `g d`, and the free loop `l` where `F` places the free loop `p l`. -/
def Frame.pull (F : Frame X) (g : Y.1.Dart → X.1.Dart) (p : Fin Y.1.loops ≃ Fin X.1.loops)
    (hm : Y.1.IsMarking Y.2 F.diagram (fun d => F.comp (g d)) fun d => F.par (g d)) : Frame Y where
  n := F.n
  link := F.link
  diagram := F.diagram
  isProjectionOf := F.isProjectionOf
  comp d := F.comp (g d)
  par d := F.par (g d)
  isMarking := hm
  loop := p.trans F.loop

variable {e : X.1.Crossing ≃ Y.1.Crossing} {r : X.1.Crossing → ZMod 4}
  (h : X.1.IsIsoVia Y.1 e r) (ho : ∀ d, Y.2.out (h.dartEquiv d) = X.2.out d)
  (π : Fin X.1.loops ≃ Fin Y.1.loops)

include ho in
/-- A relabelling of an oriented code relabels the markings of a diagram. -/
theorem Frame.isMarking_rename (F : Frame X) : Y.1.IsMarking Y.2 F.diagram
    (fun d => F.comp (h.dartEquiv.symm d)) fun d => F.par (h.dartEquiv.symm d) := by
  have hout : (h.mapOrientation X.2).out = Y.2.out := funext fun d => by
    obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d
    exact (congrArg X.2.out (h.dartEquiv.symm_apply_apply d)).trans (ho d).symm
  have hm := h.isMarking F.isMarking
  simp only [PD.IsMarking, hout] at hm
  exact hm

/-- The frame `F` with its darts and free loops renamed. -/
def Frame.rename (F : Frame X) : Frame Y :=
  F.pull h.dartEquiv.symm π.symm (F.isMarking_rename h ho)

/-- When a frame is renamed, nothing moves: the step that renames the darts and the free loops is
the isotopy of the plane at rest. -/
theorem Frame.isIsotopyStep_rename (F : Frame X) {s : MovieStep X Y}
    (hd : ∀ d d', s.dart d d' ↔ d' = h.dartEquiv d) (hl : ∀ j j', s.loop j j' ↔ π j = j')
    (hld : ∀ j d', ¬ s.loopDart j d') (hdl : ∀ d j', ¬ s.dartLoop d j') :
    IsIsotopyStep F (F.rename h ho π) (LinkCobordism.cylinder F.link) s := by
  have hc : ∀ d, (F.rename h ho π).comp (h.dartEquiv d) = F.comp d := fun d =>
    congrArg F.comp (h.dartEquiv.symm_apply_apply d)
  have hp : ∀ d, (F.rename h ho π).par (h.dartEquiv d) = F.par d := fun d =>
    congrArg F.par (h.dartEquiv.symm_apply_apply d)
  refine ⟨fun _ => F.link, Equiv.refl _, ⟨fun i => (F.link.contDiff i).comp contDiff_snd, rfl,
    fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩, fun _ _ => ⟨F.diagram, F.isProjectionOf⟩,
    fun d d' => ?_, fun j j' => ?_, fun j d' => iff_of_false (hld j d') fun h' => ?_,
    fun d j' => iff_of_false (hdl d j') fun h' => ?_⟩
  · obtain ⟨d', rfl⟩ := h.dartEquiv.surjective d'
    rw [hd, h.dartEquiv.injective.eq_iff, ← carriesDart_still_iff F F
      (Φ := fun _ => F.link) (e := Equiv.refl _) (fun _ _ i r => (F.isProjectionOf.1 i r).symm)
      (fun _ => rfl) (fun _ => rfl)]
    simp only [CarriesDart, h.rot_dartEquiv, hc, hp, ho]
    rfl
  · rw [hl]
    show _ ↔ (F.loop (π.symm j') : Fin F.n) = F.loop j
    rw [Subtype.val_inj, F.loop.injective.eq_iff, Equiv.symm_apply_eq, eq_comm]
  · exact F.comp_ne_loopComponent _ j h'
  · exact F.comp_ne_loopComponent _ _ h'.symm

/-- The product cobordism of a frame is a planar isotopy, in which nothing moves. -/
theorem Frame.isPlanarIsotopy_cylinder (F : Frame X) :
    IsPlanarIsotopy F F (LinkCobordism.cylinder F.link) := by
  refine ⟨fun _ => F.link, Equiv.refl _, ⟨fun i => (F.link.contDiff i).comp contDiff_snd, rfl,
    fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩, fun _ _ => ⟨F.diagram, F.isProjectionOf⟩,
    fun d d' => ?_, fun j j' => ?_, fun j d' => iff_of_false id (F.comp_ne_loopComponent d' j),
    fun d j' => iff_of_false id fun h => F.comp_ne_loopComponent d j' h.symm⟩
  · exact eq_comm.trans (carriesDart_still_iff F F (fun _ _ i r => (F.isProjectionOf.1 i r).symm)
      (fun _ => rfl) (fun _ => rfl) d d').symm
  · exact eq_comm.trans (F.loop.injective.eq_iff.symm.trans Subtype.val_inj.symm)

/-- The product cobordism shows the step that renames the darts and the free loops of a frame. -/
theorem Frame.isShownBy_rename (F : Frame X) {s : MovieStep X Y} (hk : s.kind = .isotopy)
    (hd : ∀ d d', s.dart d d' ↔ d' = h.dartEquiv d) (hl : ∀ j j', s.loop j j' ↔ π j = j')
    (hld : ∀ j d', ¬ s.loopDart j d') (hdl : ∀ d j', ¬ s.dartLoop d j') :
    s.IsShownBy F (F.rename h ho π) (LinkCobordism.cylinder F.link) := by
  refine ⟨F, F.rename h ho π, .cylinder _, .cylinder _, .cylinder _, F.isPlanarIsotopy_cylinder,
    ?_, (F.rename h ho π).isPlanarIsotopy_cylinder, ?_⟩
  · unfold MovieStep.IsRealizedBy
    rw [hk]
    exact F.isIsotopyStep_rename h ho π hd hl hld hdl
  · exact FurtherTheory.isotopicB_compose (LinkCobordism.isotopic_cylinder_stack _)
      (LinkCobordism.isotopic_stack_cylinder _)

/-- A movie that presents `S`, followed by a step that `E` shows, presents the stack of `S` and
`E`. -/
theorem Movie.Represents.snoc {Z : Σ P : PD, P.Orientation} {m : Movie X Y} {F₀ : Frame X}
    {J : List (Σ Z : Σ P : PD, P.Orientation, Frame Z)} {F : Frame Y}
    {S : LinkCobordism F₀.link F.link} (hm : m.Represents F₀ J F S) {s : MovieStep Y Z}
    {G : Frame Z} {E : LinkCobordism F.link G.link} (hs : s.IsShownBy F G E) :
    ∃ J', (m.snoc s).Represents F₀ J' G (S.stack E) := by
  rcases m with _ | ⟨m, s'⟩
  · obtain ⟨rfl, rfl, hS⟩ := (Movie.represents_nil F₀ F J S).1 hm
    obtain ⟨F', G', I, E', I', h₁, h₂, h₃, hE⟩ := hs
    exact ⟨[], (Movie.represents_single s _ _ _ _).2 ⟨rfl, F', G', I, E', I', h₁, h₂, h₃,
      FurtherTheory.isotopicB_compose (hS.stack_left E)
        (FurtherTheory.isotopicB_compose (LinkCobordism.isotopic_cylinder_stack E).symm hE)⟩⟩
  · exact ⟨_, (Movie.represents_snoc_snoc m s' s _ _ _ _).2
      ⟨J, F, S, E, rfl, hm, hs, FurtherTheory.isotopicB_self _⟩⟩

end Knot

end
