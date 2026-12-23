/-
The gluing of an ordered triangulation, without signs.
-/
import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# Ordered triangulations without signs

`HasGluing X T φ` says that the tetrahedra and gluings of the ordered triangulation `X` are those
of the triangulation `T` by glued tetrahedra; this is the part of `X.IsTriangulationOf o T φ` that
does not speak of orientations.  `IsGluedPair X L e` says in the same way that `X` is glued to a
space, with one vertex, in which the edge `e` is the set `L`: a one-vertex H-triangulation without
its signs.

## Main results

* `FurtherTheory.TriangulationSigns.IsGluedPair.map`: homeomorphic pairs.
-/

noncomputable section

open TuraevViro QuantumTeichmuller
open scoped Manifold

namespace FurtherTheory.TriangulationSigns

variable (X : OrderedTriangulation)

/-- The tetrahedra and gluings of `X` are those of `T`, by the bijection `φ` of tetrahedra: the two
sides of each face of `T` are partners in `X`, glued by the map that keeps the order of their
vertices. -/
def HasGluing {N : Type*} [TopologicalSpace N] (T : GluedTetrahedra N) (φ : X.Tet ≃ T.Tet) :
    Prop :=
  ∀ f : T.Face,
    X.partner (φ.symm (T.side (f, false)).1, (T.side (f, false)).2) =
        (φ.symm (T.side (f, true)).1, (T.side (f, true)).2) ∧
      ∀ k : Fin 3,
        T.perm f ((T.side (f, false)).2.succAbove k) = (T.side (f, true)).2.succAbove k

/-- The points of the edge `e` of `X` in a space with the gluing of `X`. -/
def edgePoints {N : Type*} [TopologicalSpace N] (T : GluedTetrahedra N) (φ : X.Tet ≃ T.Tet)
    (e : X.Edge) : Set N :=
  {p | ∃ (t : X.Tet) (s : TetEdge) (x : truncatedTetrahedron (T.ideal (φ t))),
    X.edge t s = e ∧ (∀ a ∉ s.1, (x : Fin 4 → ℝ) a = 0) ∧ T.homeo (Quot.mk _ ⟨φ t, x⟩) = p}

/-- The space `M` has a triangulation with the gluing of `X`, with no vertex cut off and a single
vertex, in which the edge `e` is the subset `L`. -/
def IsGluedPair {M : Type*} [TopologicalSpace M] (L : Set M) (e : X.Edge) : Prop :=
  ∃ (T : GluedTetrahedra M) (φ : X.Tet ≃ T.Tet),
    HasGluing X T φ ∧ (∀ t a, ¬ T.ideal t a) ∧ Nat.card T.Vertex = 1 ∧ edgePoints X T φ e = L

/-- A triangulation by glued tetrahedra, carried along a homeomorphism. -/
def mapGlued {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N'] (T : GluedTetrahedra N)
    (h : N ≃ₜ N') : GluedTetrahedra N' where
  Tet := T.Tet
  Face := T.Face
  side := T.side
  perm := T.perm
  perm_apex := T.perm_apex
  ideal := T.ideal
  ideal_perm := T.ideal_perm
  homeo := T.homeo.trans h

variable {X}

/-- A homeomorphism carries the points of an edge to the points of that edge. -/
theorem edgePoints_mapGlued {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
    (T : GluedTetrahedra N) (φ : X.Tet ≃ T.Tet) (h : N ≃ₜ N') (e : X.Edge) :
    edgePoints X (mapGlued T h) φ e = h '' edgePoints X T φ e := by
  ext p
  constructor
  · rintro ⟨t, s, x, he, hx, rfl⟩
    exact ⟨_, ⟨t, s, x, he, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, s, x, he, hx, rfl⟩, rfl⟩
    exact ⟨t, s, x, he, hx, rfl⟩

/-- A pair that is homeomorphic to a glued pair is a glued pair. -/
theorem IsGluedPair.map {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {L : Set M}
    {L' : Set M'} {e : X.Edge} (hX : IsGluedPair X L e) (h : M ≃ₜ M') (hL : h '' L = L') :
    IsGluedPair X L' e := by
  obtain ⟨T, φ, hg, hi, hv, rfl⟩ := hX
  exact ⟨mapGlued T h, φ, hg, hi, hv, (edgePoints_mapGlued T φ h e).trans hL⟩

end FurtherTheory.TriangulationSigns

end
