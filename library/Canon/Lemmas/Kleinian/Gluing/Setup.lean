/-
The normalised setting in which the gluing map is defined.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Precompose
import Canon.Lemmas.Kleinian.Teichmueller.Transport

/-!
# The setting of the gluing map

Each group is a frame, with the complement of its domain as invariant set.  Each disc `j` has a
normalisation `chart j` in which it is a plane set `disc j` of the frame `side j`, and a
quasiconformal map `glue j` of the plane carrying it onto the exterior of its partner and
conjugating the stabiliser into the group of the partner.  The frame `glued j` is the stabiliser
with the part of the partner's invariant set seen through `glue j`: the deformations of the
partner, seen on the disc.

## Main definitions

* `Kleinian.Gluing.Setup`: the groups, discs, normalisations and gluing maps.
* `Kleinian.Gluing.Setup.translate`: a translate of a disc.
* `Kleinian.Gluing.Setup.IsValid`: their properties.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint
open Kleinian.Teichmueller

namespace Kleinian.Gluing

/-- The groups, discs, normalisations and gluing maps. -/
structure Setup (I J : Type*) where
  /-- The groups with the complements of their domains. -/
  frame : I → Frame
  /-- The group of a disc. -/
  piece : J → I
  /-- The pairing of the discs. -/
  τ : J → J
  /-- The change of normalisation at a disc. -/
  chart : J → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ
  /-- The group of a disc in that normalisation. -/
  side : J → Frame
  /-- The stabiliser of a disc, with the set on which the deformations of the partner are seen. -/
  glued : J → Frame
  /-- The disc in its normalisation. -/
  disc : J → Set ℂ
  /-- The gluing map in the two normalisations. -/
  glue : J → ℂ ≃ₜ ℂ

namespace Setup

variable {I J : Type*} (S : Setup I J)

/-- The points of the sphere that `g` carries into the disc `j`. -/
def translate (j : J) (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Set (OnePoint ℂ) :=
  (fun u => sphereMoebius (S.chart j * g) u) ⁻¹' ((↑) '' S.disc j)

/-- The properties of the groups, discs and gluing maps. -/
structure IsValid : Prop where
  /-- The groups are countable. -/
  countable : ∀ i, Countable (S.frame i).group
  /-- The invariant sets are null. -/
  null : ∀ i, volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' (S.frame i).boundary) = 0
  /-- The normalisations carry the frames. -/
  carries : ∀ j, (S.frame (S.piece j)).Carries (S.side j) (S.chart j)
  /-- The gluing maps carry the discs into the groups of their partners. -/
  pulls : ∀ j, (S.side (S.τ j)).Pulls (S.glued j) (S.glue j)
  /-- The stabilisers lie in the groups. -/
  glued_le : ∀ j, (S.glued j).group ≤ (S.side j).group
  /-- The discs are open. -/
  isOpen : ∀ j, IsOpen (S.disc j)
  /-- The discs are connected. -/
  isPreconnected : ∀ j, IsPreconnected (S.disc j)
  /-- Their exteriors are connected. -/
  isPreconnected_exterior : ∀ j, IsPreconnected (closure (S.disc j))ᶜ
  /-- The discs are the interiors of their closures. -/
  interior_closure : ∀ j, interior (closure (S.disc j)) = S.disc j
  /-- The discs lie in the domains. -/
  notMem_boundary : ∀ j, ∀ z ∈ S.disc j, (z : OnePoint ℂ) ∉ (S.side j).boundary
  /-- Their frontiers lie outside the domains. -/
  frontier_subset_side : ∀ j, ∀ z ∈ frontier (S.disc j), (z : OnePoint ℂ) ∈ (S.side j).boundary
  /-- The deformations of the partner are seen on the frontier. -/
  frontier_subset : ∀ j, ∀ z ∈ frontier (S.disc j), (z : OnePoint ℂ) ∈ (S.glued j).boundary
  /-- They are seen at a point of the disc. -/
  exists_mem : ∀ j, ∃ z ∈ S.disc j, (z : OnePoint ℂ) ∈ (S.glued j).boundary
  /-- The stabiliser preserves its disc. -/
  mapsTo : ∀ j, ∀ a ∈ (S.glued j).group,
    MapsTo (fun u => sphereMoebius a u) ((↑) '' S.disc j) ((↑) '' S.disc j)
  /-- Translates of discs are equal or disjoint, and equal only through the stabiliser. -/
  precise : ∀ j k, S.piece j = S.piece k → ∀ g ∈ (S.frame (S.piece j)).group,
    (S.translate j 1 ∩ S.translate k g).Nonempty →
      j = k ∧ S.chart j * g * (S.chart j)⁻¹ ∈ (S.glued j).group
  /-- The translates cover the domains. -/
  cover : ∀ i, ∀ u ∉ (S.frame i).boundary,
    ∃ j, S.piece j = i ∧ ∃ g ∈ (S.frame i).group, u ∈ S.translate j g
  /-- The pairing is an involution. -/
  τ_τ : ∀ j, S.τ (S.τ j) = j
  /-- A disc goes onto the exterior of its partner. -/
  image_disc : ∀ j, S.glue j '' S.disc j = (closure (S.disc (S.τ j)))ᶜ
  /-- Paired gluing maps are inverse to each other on the frontiers. -/
  glue_glue : ∀ j, ∀ z ∈ frontier (S.disc (S.τ j)), S.glue j (S.glue (S.τ j) z) = z

end Setup

end Kleinian.Gluing
