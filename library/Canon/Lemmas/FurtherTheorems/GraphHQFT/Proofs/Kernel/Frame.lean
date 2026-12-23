/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Points
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Split
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkValue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Degree

/-!
# Frames of coloured surfaces

A frame of a coloured surface consists of the choices that a state sum makes on it: triangles on
the surface less the tiles of its marked points, paths to the base point and a splitting of the
colour of every marked point.  The states of a frame label the triangles and choose a summand at
every marked point.

## Main definitions

* `FurtherTheorems.GraphHQFT.TiledSurface.corner`, `cornerCurve`: the ends of the slit of a tile and
  the curves from them to the pushed point.
* `FurtherTheorems.GraphHQFT.Frame`, `Frame.State`: frames and their states.
-/

open Set CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open DefectTQFT.TetraSystem (edgeCurve)
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FieldTheoryResults.CutExterior (endBox)
open FieldTheoryResults.RimSystem (pathsDegree)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace TiledSurface

variable (M : TiledSurface X x)

/-- The left (`false`) or the right end of the slit of a tile. -/
def slitEnd (b : Bool) : ℝ × ℝ :=
  ((endBox b).1, (endBox b).2.2)

/-- The point of the segment from an end of the slit to the middle of the upper side of a tile. -/
def slitMix (b : Bool) (s : ℝ) : ℝ × ℝ :=
  (1 - s) • slitEnd b + s • (1 / 2, 1)

theorem slitMix_mem (b : Bool) (s : I) : slitMix b s ∈ unitTile := by
  have h : Convex ℝ unitTile := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)
  have h₀ : slitEnd b ∈ unitTile := ⟨(endBox_mem b).1, (endBox_mem b).2.2⟩
  have h₁ : ((1 / 2, 1) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  exact h h₀ h₁ (by linarith [s.2.2]) s.2.1 (by ring)

theorem slitMix_ne (b : Bool) (s : I) : slitMix b s ≠ (1 / 2, 0) := fun h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  cases b <;> simp only [slitMix, slitEnd, endBox, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    cond_true, cond_false] at h₁ h₂ <;> linarith

/-- An end of the slit of a tile in the surface. -/
def corner (a : Fin M.marks) (b : Bool) : M.Off :=
  ⟨M.tile a (slitEnd b), M.tile_ne a ⟨(endBox_mem b).1, (endBox_mem b).2.2⟩ (by
    simpa [slitMix] using slitMix_ne b 0)⟩

/-- The curve in a tile from an end of its slit to the pushed marked point. -/
def cornerCurve (a : Fin M.marks) (b : Bool) : Path (M.corner a b) (M.pushed a) where
  toFun s := ⟨M.tile a (slitMix b s), M.tile_ne a (slitMix_mem b s) (slitMix_ne b s)⟩
  continuous_toFun := ((M.continuousOn_tile a).comp_continuous (by unfold slitMix; fun_prop)
    (slitMix_mem b)).subtype_mk _
  source' := Subtype.ext (congrArg (M.tile a) (by simp [slitMix]))
  target' := Subtype.ext (congrArg (M.tile a) (by simp [slitMix]))

end TiledSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A frame of a coloured surface**: triangles on the surface less the tiles of its marked points,
paths to the base point, which at the ends of the slit of a tile follow the chosen track of the
marked point, and splittings of the colours of the marked points. -/
structure Frame (M : LabelledSurface S φ) (R : Reps k γ)
    [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] where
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
  side : Fin M.marks × Bool → Tri × Fin 3
  isTilePattern : IsTilePattern M.tile M.sign tri positive mate side
  /-- The paths to the base point. -/
  path : ∀ q : M.Off, Path (M.charMap.1 q) x
  path_corner : ∀ a b, Path.Homotopic.Quotient.mk (path (M.corner a b)) =
    ((Path.Homotopic.Quotient.mk (M.cornerCurve a b)).map M.charMap.1).trans
      (TiledSurface.image (M.track a).2).symm
  /-- The splitting of the colour of a marked point. -/
  split : ∀ a, ColourSplit R (TiledSurface.degree φ (M.track a).2) (M.colour a)

namespace Frame

variable {M : LabelledSurface S φ} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] (f : Frame M R)

instance : Finite f.Tri :=
  f.finite

/-- The triangles are off the marked points. -/
theorem tri_mem (t : f.Tri) (q : stdSimplex ℝ (Fin 3)) : ∀ a, M.tile a (1 / 2, 0) ≠ f.tri t q :=
  fun a h => (f.isTilePattern.iUnion_range.subset (mem_iUnion.2 ⟨t, mem_range_self q⟩))
    (mem_iUnion.2 ⟨a, (1 / 2, 0), ⟨by norm_num, by norm_num⟩, h⟩)

/-- A triangle in the surface off the marked points. -/
def off (t : f.Tri) : C(stdSimplex ℝ (Fin 3), M.Off) :=
  ⟨fun q => ⟨f.tri t q, f.tri_mem t q⟩, (f.tri t).continuous.subtype_mk _⟩

/-- The degree of the side of a triangle opposite a vertex. -/
def degree (t : f.Tri) (m : Fin 3) : G :=
  (pathsDegree φ M.charMap.1 f.path).deg
    ((edgeCurve (m.succAbove 1) (m.succAbove 0)).map (f.off t).continuous)

/-- **The states of a frame**: colourings of the triangles and summands of the colours of the marked
points. -/
abbrev State : Type _ :=
  Colouring f.tri f.degree R × ∀ a, (f.split a).ι

instance : Fintype f.State :=
  haveI := fun a => (f.split a).fintype
  .ofFinite _

end Frame

end FurtherTheorems.GraphHQFT

end
