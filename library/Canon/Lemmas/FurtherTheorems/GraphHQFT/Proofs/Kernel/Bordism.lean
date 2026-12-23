/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Frame
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Entry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Marks

/-!
# Graphs with cut arcs between coloured surfaces

The boundary of the manifold of a coloured graph with cut arcs is identified with two coloured
surfaces.  Frames of the surfaces then give a matrix.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutBordism`: coloured graphs with cut arcs between coloured surfaces.
* `FurtherTheorems.GraphHQFT.CutBordism.Choice`: the other choices for a state sum.
* `FurtherTheorems.GraphHQFT.CutBordism.mat`: the matrix in two frames.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section Marks

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} (M N : LabelledSurface S φ)

/-- **A coloured graph with cut arcs between coloured surfaces** `M` and `N`: the boundary of its
manifold is identified with them, the ends of the cut arcs with the marked points.  The track of a
cut strand is the chosen track of its marked point, led along the strand, and its colour is
isomorphic to that of the marked point. -/
structure CutBordism extends ColouredCutGraph S φ where
  /-- The surfaces in the manifold. -/
  place : C(M.M ⊕ N.M, space.W)
  injective_place : Injective place
  range_place : range place = (𝓡∂ (2 + 1)).boundary space.W
  /-- The marked point at an end of a cut arc. -/
  mark : graph.cut × Bool ≃ Marks M N
  mark_end : ∀ i, markEnd (mark i) = i.2
  tile_eq : ∀ i, ∀ q ∈ unitTile, place (markTile (mark i) q) = graph.tile i.1 i.2 q
  map_inl : ∀ (m : M.Off) h, map ⟨place (.inl m.1), h⟩ = M.charMap.1 m
  map_inr : ∀ (m : N.Off) h, map ⟨place (.inr m.1), h⟩ = N.charMap.1 m
  /-- The isomorphism of the colours of a strand and its marked point. -/
  colourIso : ∀ (r : graph.Strand) (h : r.1.1 ∈ graph.cut),
    colouring.colour r ≅ markColour (mark (⟨r.1.1, h⟩, r.1.2))
  track_eq : ∀ (r : graph.Strand) (h : r.1.1 ∈ graph.cut),
    ∃ p : Path (markPoint (mark (⟨r.1.1, h⟩, r.1.2))) (map (graph.strandBase r)),
      FieldTheoryResults.SurgeryHQFT.LiesAlong map
        (fun s => graph.thick r (1 / 2, (1 - s) * RibbonGraphB.level r.1.2 + s, 1)) p ∧
      (markTrack (mark (⟨r.1.1, h⟩, r.1.2))).trans (.mk p) = .mk (colouring.strandTrack r)

namespace CutBordism

variable {M N} (P : CutBordism M N)

theorem place_ne (m : M.M) (n : N.M) : P.place (.inl m) ≠ P.place (.inr n) := fun h =>
  nomatch P.injective_place h

/-- The marked points are on the graph. -/
theorem place_markTile_mem (i : Marks M N) : P.place (markTile i (1 / 2, 0)) ∈ P.graph.support := by
  obtain ⟨j, rfl⟩ := P.mark.surjective i
  refine .inr (mem_iUnion₂.2 ⟨j.1, j.2, (1 / 2, RibbonGraphB.level j.2, 0), ⟨rfl, ?_, rfl⟩, ?_⟩)
  · cases j.2 <;> norm_num [RibbonGraphB.level]
  · exact (P.tile_eq j (1 / 2, 0) ⟨by norm_num, by norm_num⟩).symm

theorem map_eq_inl {q : ↥P.graph.supportᶜ} {m : M.Off} (h : P.place (.inl m.1) = q) :
    P.map q = M.charMap.1 m := by
  obtain ⟨_, hq⟩ := q
  subst h
  exact P.map_inl m hq

theorem map_eq_inr {q : ↥P.graph.supportᶜ} {m : N.Off} (h : P.place (.inr m.1) = q) :
    P.map q = N.charMap.1 m := by
  obtain ⟨_, hq⟩ := q
  subst h
  exact P.map_inr m hq

end CutBordism

end Marks

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

section Frames

variable {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface S φ}

/-- The slits of chosen summands at the marked points of two surfaces. -/
def markSlit {f : Frame M R} {g : Frame N R} (κ : ∀ a, (f.split a).ι) (κ' : ∀ b, (g.split b).ι) :
    ∀ i : Marks M N, SlitMap R (markColour i)
  | .inl a => splitMap (f.split a) (κ a)
  | .inr b => splitMap (g.split b) (κ' b)

namespace CutBordism

variable (B : CutBordism M N) (f : Frame M R) (g : Frame N R)

/-- The triangles of the incoming surface in the manifold. -/
def inTri (t : f.Tri) : C(stdSimplex ℝ (Fin 3), B.space.W) :=
  B.place.comp ((⟨.inl, continuous_inl⟩ : C(M.M, M.M ⊕ N.M)).comp (f.tri t))

/-- The triangles of the outgoing surface in the manifold. -/
def outTri (t : g.Tri) : C(stdSimplex ℝ (Fin 3), B.space.W) :=
  B.place.comp ((⟨.inr, continuous_inr⟩ : C(N.M, M.M ⊕ N.M)).comp (g.tri t))

end CutBordism

end Frames

namespace CutBordism

variable {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} (B : CutBordism M N) (f : Frame M R)
  (g : Frame N R)

/-- The other choices for the state sum of a graph between surfaces with frames: splittings of the
colours of the uncut arcs and paths to the base point that follow those of the frames on the
boundary and the tracks of the colouring at the corners of the sheets. -/
structure Choice where
  /-- The splittings. -/
  split : B.Splits R
  /-- The paths. -/
  path : ∀ q, Path (B.map q) x
  path_inl : ∀ (m : M.Off) h, (path ⟨B.place (.inl m.1), h⟩).Homotopic
    ((f.path m).cast (B.map_inl m h) rfl)
  path_inr : ∀ (m : N.Off) h, (path ⟨B.place (.inr m.1), h⟩).Homotopic
    ((g.path m).cast (B.map_inr m h) rfl)
  path_corner : ∀ v, (path ⟨B.graph.corner v, B.graph.corner_mem v⟩).Homotopic
    (B.colouring.cornerPath v)

variable {f g} in
/-- The slits at the cut strands for chosen summands at the marked points. -/
def slits (κ : ∀ a, (f.split a).ι) (κ' : ∀ b, (g.split b).ι) : B.CutSlits R := fun r h =>
  .ofIso (B.colourIso r h) (markSlit κ κ' _)

variable {f g} in
/-- The matrix in two frames, for given choices. -/
def matOf [Nonempty R.Label] (D : B.Choice f g) : Matrix g.State f.State k := fun j i =>
  haveI := Fintype.ofFinite f.Tri
  B.entry D.split (B.slits i.2 j.2) (B.inTri f) (B.outTri g) D.path j.1 i.1

open scoped Classical in
/-- **The matrix in two frames.** -/
def mat [Nonempty R.Label] : Matrix g.State f.State k :=
  if h : Nonempty (B.Choice f g) then B.matOf h.some else 0

end CutBordism

end FurtherTheorems.GraphHQFT

end
