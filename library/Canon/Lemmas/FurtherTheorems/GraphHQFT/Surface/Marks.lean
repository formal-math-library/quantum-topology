/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Degree

/-!
# The marked points of two surfaces

A graph between two coloured surfaces ends in the marked points of both.

## Main definitions

* `FurtherTheorems.GraphHQFT.Marks`: the marked points of an incoming and an outgoing surface.
* `FurtherTheorems.GraphHQFT.markTile`, `markEnd`, `markColour`, `markTrack`: their tiles, the ends of
  arcs there, their colours and the images of their chosen tracks.
-/

open CategoryTheory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} (M N : LabelledSurface S φ)

/-- The marked points of two surfaces. -/
abbrev Marks : Type :=
  Fin M.marks ⊕ Fin N.marks

variable {M N}

/-- The tiles of the marked points of two surfaces. -/
def markTile (i : Marks M N) (q : ℝ × ℝ) : M.M ⊕ N.M :=
  i.map (M.tile · q) (N.tile · q)

/-- The end of an arc at a marked point of an incoming or an outgoing surface. -/
def markEnd : Marks M N → Bool :=
  Sum.elim (fun a => !M.sign a) N.sign

/-- The colours of the marked points of two surfaces. -/
abbrev markColour : Marks M N → B :=
  Sum.elim M.colour N.colour

/-- The images of the pushed marked points. -/
def markPoint : Marks M N → X :=
  Sum.elim (fun a => M.charMap.1 (M.pushed a)) fun b => N.charMap.1 (N.pushed b)

/-- The images of the chosen tracks of the marked points. -/
def markTrack : ∀ i : Marks M N, Path.Homotopic.Quotient x (markPoint i)
  | .inl a => TiledSurface.image (M.track a).2
  | .inr b => TiledSurface.image (N.track b).2

end FurtherTheorems.GraphHQFT

end
