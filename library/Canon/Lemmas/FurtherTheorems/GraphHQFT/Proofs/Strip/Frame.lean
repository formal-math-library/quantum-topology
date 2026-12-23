/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Points
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Split
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkValue
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Basic
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Dress
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Thickening
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pattern

/-!
# Frames of coloured surfaces

A frame of a coloured surface consists of the choices that a state sum makes on it: a map in the
homotopy class, a tile around every marked point, triangles on the surface less the tiles, and paths
to the base point.  The states of a frame label the triangles and choose a vector at every marked
point.

## Main definitions

* `FurtherTheory.GraphHQFT.IsRimPattern`: patterns of triangles on a surface less tiles.
* `FurtherTheory.GraphHQFT.Frame`, `Frame.State`: frames and their states.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open DefectTQFT.TetraSystem (edgeCurve)
open FurtherTheorems.GraphHQFT (unitTile IsTile GlueStep)
open Relation (EqvGen)
open FieldTheoryResults.RimSystem (pathsDegree)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The point of the right (`true`) or left side of the unit tile, from the middle of its back
`ζ = -1` to the middle of its front `ζ = 1`. -/
def rimPoint (κ : Bool) (ζ : ℝ) : ℝ × ℝ :=
  (1 / 2 + outward κ * ((FieldTheoryResults.CutOpen.edge ζ).1 / 2), (FieldTheoryResults.CutOpen.edge ζ).2)

/-- **A pattern on a surface less tiles**: ordered triangles that cover the surface less the open
tiles and are glued in pairs along their edges, keeping the orders and respecting the signs, but
for the two sides of every tile; nothing else is identified. -/
structure IsRimPattern {X ι T : Type} [TopologicalSpace X] (τ : ι → ℝ × ℝ → X) (ε : ι → Bool)
    (tri : T → C(stdSimplex ℝ (Fin 3), X)) (positive : T → Bool)
    (mate : T × Fin 3 → Option (T × Fin 3)) (side : ι × Bool → T × Fin 3) : Prop where
  /-- The gluing is mutual. -/
  mate_symm : ∀ a b, mate a = some b → mate b = some a
  /-- No edge is glued to itself. -/
  mate_ne : ∀ a, mate a ≠ some a
  /-- The edges that are not glued are the sides of the tiles. -/
  mate_eq_none : ∀ a, mate a = none ↔ a ∈ range side
  /-- The sides of the tiles are different edges. -/
  side_injective : Function.Injective side
  /-- Glued edges agree, end by end. -/
  tri_edge : ∀ a b, mate a = some b → ∀ q : stdSimplex ℝ (Fin 2),
    tri a.1 (stdSimplex.map a.2.succAbove q) = tri b.1 (stdSimplex.map b.2.succAbove q)
  /-- Glued edges are run through in opposite senses. -/
  direction : ∀ a b, mate a = some b →
    (positive a.1 == decide (a.2 = 1)) = !(positive b.1 == decide (b.2 = 1))
  /-- Equal points are identified by the gluing. -/
  glued : ∀ z z', tri z.1 z.2 = tri z'.1 z'.2 → EqvGen (GlueStep mate) z z'
  /-- The triangles cover the surface less the open tiles. -/
  iUnion_range : ⋃ t, range (tri t) = (⋃ i, τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1)ᶜ
  /-- The sides go along the boundaries of the tiles, from back to front. -/
  tri_side : ∀ i κ u, tri (side (i, κ)).1 (stdSimplex.map (side (i, κ)).2.succAbove u) =
    τ i (rimPoint κ (u 1 - u 0))
  /-- They are run through as the orientation of the tile tells. -/
  direction_side : ∀ i κ,
    (positive (side (i, κ)).1 == decide ((side (i, κ)).2 = 1)) = (ε i == κ)

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace Tiles

variable {M : MarkedSurface X x} (T : Tiles M)

theorem tile_notMem (a : M.marks) {q : ℝ × ℝ} (hq : q ∈ unitTile) (h : q ≠ (1 / 2, 0)) :
    T.tile a q ∈ M.marksᶜ := fun hm => by
  have hc : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  by_cases hb : a = ⟨_, hm⟩
  · obtain ⟨U, -, hU, -, hi, -⟩ := T.isTile a
    exact h (hi (hU hq) (hU hc) ((congrArg Subtype.val hb).symm.trans (T.tile_mark a).symm))
  · exact (T.tile_disjoint hb).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hc)
      (T.tile_mark ⟨_, hm⟩).symm

/-- The middle of the front of a tile. -/
def front (a : M.marks) : ↥M.marksᶜ :=
  ⟨T.tile a (1 / 2, 1), T.tile_notMem a ⟨by norm_num, by norm_num⟩ (by simp)⟩

/-- The track `τ` runs along the class `γ` to the middle of the front of the tile and on to the
marked point. -/
def Leads {p : M.Point} {a : M.marks} (γ : Path.Homotopic.Quotient p.1 (T.front a))
    (τ : M.Track p a) : Prop :=
  ∃ (δ : Path p.1 (T.front a)) (δ' : M.Arrival p a), .mk δ = γ ∧ δ'.track = τ ∧
    (∀ t : I, (t : ℝ) ≤ 1 / 2 → δ'.1 t = (δ.extend (2 * t) : M.M)) ∧
      ∀ t : I, 1 / 2 ≤ (t : ℝ) → δ'.1 t = T.tile a (1 / 2, 2 - 2 * t)

end Tiles

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A frame of a coloured surface**: a map in the homotopy class, tiles, triangles on the surface
less the tiles, and paths to the base point of `X`.  In front of a marked point this path follows
the way of a track, whose colour is replaced by an isomorphic object. -/
structure Frame (M : ColouredSurface S φ) extends Tiles M.toMarkedSurface where
  /-- The map. -/
  map : M.mapClass.Rep
  /-- The triangles. -/
  Tri : Type
  finite : Finite Tri
  /-- A triangle in the surface. -/
  tri : Tri → C(stdSimplex ℝ (Fin 3), M.M)
  /-- The signs of the triangles. -/
  positive : Tri → Bool
  /-- The gluing of the edges. -/
  mate : Tri × Fin 3 → Option (Tri × Fin 3)
  /-- The edges at the tiles. -/
  side : M.marks × Bool → Tri × Fin 3
  isRimPattern : IsRimPattern tile M.sign tri positive mate side
  /-- The paths to the base point. -/
  path : ∀ q : ↥M.marksᶜ, Path (map.1.1 q) x
  /-- The base point at which the track of a marked point starts. -/
  point : M.marks → M.Point
  /-- The track of a marked point. -/
  track : ∀ a, M.Track (point a) a
  /-- An object with the colour of the track. -/
  object : M.marks → γ.GCentre
  /-- The isomorphism of the colour and the object. -/
  objectIso : ∀ a, M.colour (track a) ≅ object a
  /-- Its way to the middle of the front of the tile. -/
  way : ∀ a, Path.Homotopic.Quotient (point a).1 (toTiles.front a)
  leads : ∀ a, toTiles.Leads (way a) (track a)
  path_front : ∀ a, Path.Homotopic.Quotient.mk (path (toTiles.front a)) =
    (((way a).map map.1.1).cast (map.1.2 _ (point a).2).symm rfl).symm

namespace Frame

variable {M : ColouredSurface S φ} (f : Frame M) (R : Reps k γ) [RightRigidCategory γ.GCentre]

instance : Finite f.Tri :=
  f.finite

/-- The triangles are off the marked points. -/
theorem tri_mem (t : f.Tri) (q : stdSimplex ℝ (Fin 3)) : f.tri t q ∈ M.marksᶜ := fun h =>
  (f.isRimPattern.iUnion_range.subset (mem_iUnion.2 ⟨t, mem_range_self q⟩))
    (mem_iUnion.2 ⟨⟨_, h⟩, (1 / 2, 0), ⟨by norm_num, by norm_num⟩, f.tile_mark ⟨_, h⟩⟩)

/-- A triangle in the surface off the marked points. -/
def off (t : f.Tri) : C(stdSimplex ℝ (Fin 3), ↥M.marksᶜ) :=
  ⟨fun q => ⟨f.tri t q, f.tri_mem t q⟩, (f.tri t).continuous.subtype_mk _⟩

/-- The degree of the side of a triangle opposite a vertex. -/
def degree (t : f.Tri) (m : Fin 3) : G :=
  (pathsDegree φ f.map.1.1 f.path).deg
    ((edgeCurve (m.succAbove 1) (m.succAbove 0)).map (f.off t).continuous)

variable {R} in
/-- The object on the left (`true`) or right side of a marked point, seen from the incoming side. -/
def beside (c : FurtherTheorems.GraphHQFT.Colouring f.tri f.degree R) (a : M.marks) (o : Bool) : C :=
  let e := f.side (a, o != M.sign a)
  R.obj (c.label e.1 e.2)

variable {R} in
/-- The number of states of a marked point. -/
def rank (c : FurtherTheorems.GraphHQFT.Colouring f.tri f.degree R) (a : M.marks) : ℕ :=
  Module.finrank k (f.beside c a true ⟶
    (signed (M.sign a) (f.object a)).1 ⊗ f.beside c a false)

/-- **The states of a frame**: colourings of the triangles and vectors at the marked points. -/
abbrev State : Type _ :=
  Σ c : FurtherTheorems.GraphHQFT.Colouring f.tri f.degree R, ∀ a, Fin (f.rank c a)

instance : Fintype (f.State R) :=
  haveI := M.finite_marks.to_subtype
  .ofFinite _

end Frame

end FurtherTheory.GraphHQFT

end
