/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Same
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Frame

/-!
# The matrix of a coloured cobordism

The boxes of a coloured cobordism meet the tiles of frames of its ends.  Then the state sum of the
exterior of the graph, with the weight of the graph, has entries for the states of the frames.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.pass`: a strand passes behind a face.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Fits`: the boxes meet the tiles of the frames.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice`: tracks, a map and paths.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.entry`: the entries.
* `FurtherTheory.GraphHQFT.ColouredCobordism.mat`: the matrix of a coloured cobordism.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile Region)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G}

open scoped Classical in
/-- The way of an arc behind a face, where its colour changes from that along the track `δ` to that
along `ρ`. -/
def ColouredXGraph.pass (P : ColouredXGraph S φ) (hS : IsGCentreConstruction γ S) {p q : P.Point}
    {r : Fin P.graph.arcs} (δ : P.Track p (.inl r)) (ρ : P.Track q (.inl r)) (e : Bool) (A : C) :
    A ⊗ (signed e (P.colouring.colour δ)).1 ⟶ (signed e (P.colouring.colour ρ)).1 ⊗ A :=
  let β : P.Detour p q := δ.trans ρ.symm
  let g := (GGraph.elem φ β)⁻¹
  if h : γ.component g A then
    A ◁ (signedIso (S.action.F g⁻¹) (P.colouring.iso β ρ _ (by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]) _ (inv_inv _).symm) rfl).hom.f ≫
      (hS.enhancedBraiding h _).inv
  else 0

namespace ColouredSurface

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o)

theorem EndIso.continuous_toFun : Continuous f.toFun := by
  cases o
  exacts [P.space.isClosedEmbedding₀.continuous.comp f.toDiffeomorph.continuous,
    P.space.isClosedEmbedding₁.continuous.comp f.toDiffeomorph.continuous]

/-- **The boxes of the arcs end in the tiles of the frame.** -/
def EndIso.Fits (a : Frame M) : Prop :=
  ∀ m : M.marks, ∀ᶠ q in 𝓝ˢ unitTile, f.toFun (a.tile m q) =
    P.graph.arc (f.tip m).1 (q.1, level (f.tip m).2, q.2)

/-- **A choice at an end** of a coloured graph, for a map off the graph and paths to the base point:
they are on the end those of the frame, and every track of the frame is read in the graph. -/
structure EndIso.Choice (a : Frame M) (g : P.mapClass.Rep) (η : ∀ q, Path (g.1.1 q) x) where
  map_eq : ∀ (m : ↥M.marksᶜ) (w : ↥P.graph.supportᶜ), (w : P.space.W) = f.toFun m →
    g.1.1 w = a.map.1.1 m
  path_eq : ∀ (m : ↥M.marksᶜ) (w : ↥P.graph.supportᶜ), (w : P.space.W) = f.toFun m →
    ∀ t, η w t = a.path m t
  /-- The base point at which the track of an arc starts. -/
  point : M.marks → P.Point
  /-- The track of the arc at a marked point. -/
  track : ∀ m, P.Track (point m) (.inl (f.tip m).1)
  mapsTrack : ∀ m, MarkedSurface.MapsTrack f.toFun (a.track m) (track m)

end ColouredSurface

namespace ColouredCobordism

variable {M N : ColouredSurface S φ} (P : ColouredCobordism M N)

/-- The end of an arc at a marked point. -/
def tip : M.marks ⊕ N.marks → Fin P.graph.arcs × Bool :=
  Sum.elim P.source.tip P.target.tip

/-- **The choices for the matrix** of a coloured cobordism: a map in the homotopy class, paths to the
base point, which follow the tracks in front of the strata, and coordinates and diagonals of the
strips. -/
structure Choice (a : Frame M) (b : Frame N) where
  /-- The map. -/
  map : P.mapClass.Rep
  /-- The paths to the base point. -/
  path : ∀ q, Path (map.1.1 q) x
  /-- The incoming end. -/
  source : P.source.Choice a map path
  /-- The outgoing end. -/
  target : P.target.Choice b map path
  /-- The base points at which the tracks start. -/
  point : P.graph.Stratum → P.Point
  /-- The tracks. -/
  track : ∀ e, P.Track (point e) e
  path_copy : ∀ e, Path.Homotopic.Quotient.mk (path (P.graph.copy e)) =
    (GGraph.image map (track e)).symm
  /-- The coordinates of the strips. -/
  strips : P.graph.StripMap
  strips_eq : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, strips.map (P.tip m) (1, ζ) = (1, ζ)
  /-- The diagonals on the sides of the strips rise. -/
  rises : P.graph.Flank → Bool

namespace Choice

variable {P} {a : Frame M} {b : Frame N} (d : P.Choice a b) (hS : IsGCentreConstruction γ S)

/-- The colours of the strands and coupons. -/
def dress : Dress (Grading.GCentre.forget γ) P.graph P.tip where
  mid r := P.colouring.colour (d.track (.inl r))
  near := Sum.elim (fun l => P.colouring.colour (GGraph.leg (d.track (.inr l.1)) l.2.1 l.2.2))
    (Sum.elim a.object b.object)
  pass
    | .inl l, A => P.pass hS (d.track (.inl l.tip.1)) (GGraph.leg (d.track (.inr l.1)) l.2.1 l.2.2)
      (l.tip.2 != false) A
    | .inr (.inl m), A => P.pass hS (d.track (.inl (P.source.tip m).1)) (d.source.track m)
        ((P.source.tip m).2 != false) A ≫ (signedIso (𝟭 _) ((P.source.colourIso (a.track m)
          (d.source.track m) (d.source.mapsTrack m)).symm ≪≫ a.objectIso m) rfl).hom.f ▷ A
    | .inr (.inr n), A => P.pass hS (d.track (.inl (P.target.tip n).1)) (d.target.track n)
        ((P.target.tip n).2 != false) A ≫ (signedIso (𝟭 _) ((P.target.colourIso (b.track n)
          (d.target.track n) (d.target.mapsTrack n)).symm ≪≫ b.objectIso n) rfl).hom.f ▷ A
  hom c := P.colouring.hom (d.track (.inr c))

/-- The triangles of the sheets. -/
abbrev sheet (c : P.graph.Flank × Bool) : C(stdSimplex ℝ (Fin 3), P.space.W) :=
  d.strips.face d.rises c

/-- **The exterior of the graph** with the triangles of the sheets and of both frames. -/
def region : Region X x :=
  P.graph.region d.map.1.1 d.path <| Sum.elim d.sheet <| Sum.elim
    (fun t => (⟨P.source.toFun, P.source.continuous_toFun⟩ : C(M.M, P.space.W)).comp (a.tri t))
    fun t => (⟨P.target.toFun, P.target.continuous_toFun⟩ : C(N.M, P.space.W)).comp (b.tri t)

variable (R : Reps k γ) [Nonempty R.Label]

/-- **An entry of the matrix** of a coloured cobordism. -/
def entry (j : b.State R) (i : a.State R) : k :=
  letI := Fintype.ofFinite a.Tri
  i.1.norm * d.region.sum φ R fun χ s =>
    d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s *
      (d.dress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true)
        (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d.sheet χ s

end Choice

/-- **A fitted form** of a coloured cobordism: an isomorphic one whose boxes end in the tiles of the
frames, with choices. -/
structure Fitted (a : Frame M) (b : Frame N) where
  /-- The isomorphic cobordism. -/
  cob : ColouredCobordism M N
  same : P.Same cob
  source_fits : cob.source.Fits a
  target_fits : cob.target.Fits b
  /-- The choices. -/
  choice : cob.Choice a b

variable (hS : IsGCentreConstruction γ S) (R : Reps k γ) [Nonempty R.Label]

open scoped Classical in
/-- **The matrix of a coloured cobordism** in two frames: that of any fitted form. -/
def mat (a : Frame M) (b : Frame N) : Matrix (b.State R) (a.State R) k := fun j i =>
  if h : Nonempty (P.Fitted a b) then h.some.choice.entry hS R j i else 0

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
