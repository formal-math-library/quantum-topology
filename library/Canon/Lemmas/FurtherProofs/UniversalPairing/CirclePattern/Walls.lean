/-
Planes for the discs of a two-coloured pattern over a covering space.
-/
import Canon.Lemmas.Manifold3.ColourCover.Basic
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.CentreTriangles
import Canon.Lemmas.FurtherProofs.UniversalPairing.ReflectionChamber.Rigid

/-!
# Circle patterns

The shaded discs of a two-coloured pattern are the triangles of a triangulation of the surface, the
plain ones its vertices.  Over the universal cover the deck group acts on the lifted discs.  In a
circle pattern every lifted disc has a plane of hyperbolic space, so a disc of the sphere at
infinity: the discs of the vertices touch along the edges and the discs of the triangles are
orthogonal to those of their three vertices.

## Main definitions

* `UniversalPairing.IsTriangulation X D κ`: the graph of discs is that of a triangulated surface
  without boundary, with finitely many triangles up to the group.
* `UniversalPairing.CirclePattern X D κ`: planes for its vertices and triangles.
* `UniversalPairing.IsComponentSystem D κ S L`: representatives of the components of the surface.

## Main results

* `UniversalPairing.IsReflectionRep.nonempty_circlePattern`
* `UniversalPairing.CirclePattern.isPattern`
-/

open CoxeterExtension Hyperbolic Manifold3

noncomputable section

namespace UniversalPairing

/-- The graph of shaded and plain discs is that of triangles and vertices of a surface without
boundary, on which the group acts freely and with finitely many orbits. -/
structure IsTriangulation (X : Type) [Group X] {F : Type} [MulAction X F] (D : SimpleGraph F)
    (κ : F → Bool) : Prop extends IsMedialGraph X D κ where
  /-- Across each side of a triangle lies exactly one other triangle. -/
  existsUnique_opposite : ∀ {v a b}, κ v = true → D.Adj v a → D.Adj v b → a ≠ b →
    ∃! v', v' ≠ v ∧ D.Adj v' a ∧ D.Adj v' b
  /-- Two triangles have at most two vertices in common. -/
  encard_common : ∀ {v w}, v ≠ w → κ v = true → κ w = true →
    {a | D.Adj v a ∧ D.Adj w a}.encard ≤ 2
  /-- There are finitely many discs up to the group. -/
  finite : ∃ E : Set F, E.Finite ∧ ∀ u, ∃ g : X, g • u ∈ E

variable {X : Type} [Group X] {F : Type} [MulAction X F] {D : SimpleGraph F} {κ : F → Bool}

variable (X D) in
/-- Planes of hyperbolic space for the vertices of a graph: orthogonal for adjacent ones, disjoint
or tangent at infinity for others, and moved by an action of the group. -/
structure CirclePattern where
  /-- The group as isometries. -/
  φ : X →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)
  /-- They preserve the orientation. -/
  orientation : ∀ g, φ g ∈ orientationPreserving
  /-- The plane of a vertex. -/
  wall : F → Wall
  /-- The planes move with the group. -/
  value_smul : ∀ g x p, (wall (g • x)).value (φ g p) = (wall x).value p
  /-- The planes of adjacent vertices are orthogonal. -/
  inner_eq_zero : ∀ {x y}, D.Adj x y → (wall x).inner (wall y) = 0
  /-- The others are disjoint or tangent at infinity. -/
  inner_le : ∀ {x y}, x ≠ y → ¬ D.Adj x y → (wall x).inner (wall y) ≤ -1
  /-- A point on the positive side of all planes. -/
  base : UpperHalfSpace
  /-- It is on the positive sides. -/
  value_base_pos : ∀ x, 0 < (wall x).value base

variable (D κ) in
/-- Representatives of the components of a surface up to the group: their vertices and the
subgroups that keep them. -/
structure IsComponentSystem {I : Type} (S : I → Set F) (L : I → Subgroup X) : Prop where
  /-- The vertices are plain. -/
  plain : ∀ {i u}, u ∈ S i → κ u = false
  /-- Each part has a triangle. -/
  exists_adj : ∀ i, ∃ a ∈ S i, ∃ v, D.Adj v a
  /-- The parts are made of whole components. -/
  mem_of_adj : ∀ {i v a b}, κ v = true → D.Adj v a → D.Adj v b → a ∈ S i → b ∈ S i
  /-- A translate of a part that meets it is given by an element of its subgroup. -/
  smul_mem_iff : ∀ {i} (g : X) {s}, s ∈ S i → (g • s ∈ S i ↔ g ∈ L i)
  /-- Translates of different parts are disjoint. -/
  eq_of_mem : ∀ {i j} {g : X} {s}, s ∈ S i → g • s ∈ S j → i = j
  /-- The translates cover. -/
  exists_smul_mem : ∀ {u}, κ u = false → ∃ (i : I) (g : X), g • u ∈ S i

section Equivalence

variable {Y : Type} [Group Y] (e : Y ≃* X)

/-- A triangulation for an isomorphic group. -/
theorem IsTriangulation.compHom (h : IsTriangulation X D κ) :
    letI := MulAction.compHom F e.toMonoidHom
    IsTriangulation Y D κ :=
  letI := MulAction.compHom F e.toMonoidHom
  { invariant := fun y _ _ huv => h.invariant (e y) huv
    colour_smul := fun y => h.colour_smul (e y)
    colour_ne := h.colour_ne
    eq_one_of_smul_eq := fun y u hu => e.map_eq_one_iff.1 (h.eq_one_of_smul_eq (e y) u hu)
    ncard_neighbours := h.ncard_neighbours
    ncard_common := h.ncard_common
    existsUnique_opposite := h.existsUnique_opposite
    encard_common := h.encard_common
    finite := by
      obtain ⟨E, hE, hE'⟩ := h.finite
      refine ⟨E, hE, fun u => ?_⟩
      obtain ⟨g, hg⟩ := hE' u
      exact ⟨e.symm g, show e (e.symm g) • u ∈ E by rwa [e.apply_symm_apply]⟩ }

/-- A circle pattern for an isomorphic group. -/
def CirclePattern.compHom (C : CirclePattern X D) :
    letI := MulAction.compHom F e.toMonoidHom
    CirclePattern Y D :=
  letI := MulAction.compHom F e.toMonoidHom
  { C with
    φ := C.φ.comp e.toMonoidHom
    orientation := fun y => C.orientation (e y)
    value_smul := fun y => C.value_smul (e y) }

/-- The components for an isomorphic group. -/
theorem IsComponentSystem.compHom {I : Type} {S : I → Set F} {L : I → Subgroup X}
    (h : IsComponentSystem D κ S L) :
    letI := MulAction.compHom F e.toMonoidHom
    IsComponentSystem D κ S fun i => (L i).comap e.toMonoidHom :=
  letI := MulAction.compHom F e.toMonoidHom
  { plain := h.plain
    exists_adj := h.exists_adj
    mem_of_adj := h.mem_of_adj
    smul_mem_iff := fun y _ hs => h.smul_mem_iff (e y) hs
    eq_of_mem := fun {_ _ y _} hs hy => h.eq_of_mem (g := e y) hs hy
    exists_smul_mem := fun {u} hu => by
      obtain ⟨i, g, hg⟩ := h.exists_smul_mem hu
      exact ⟨i, e.symm g, show e (e.symm g) • u ∈ S i by rwa [e.apply_symm_apply]⟩ }

end Equivalence

/-- The planes of a triangulation satisfy the conditions of a pattern. -/
theorem CirclePattern.isPattern (C : CirclePattern X D) (hT : IsTriangulation X D κ) :
    Canon.CirclePattern.IsPattern D κ C.wall where
  colour_ne := hT.colour_ne _ _
  inner_eq_zero := C.inner_eq_zero
  inner_le := C.inner_le
  ncard_neighbours := hT.ncard_neighbours _
  encard_common := hT.encard_common
  exists_opposite hv ha hb hab := (hT.existsUnique_opposite hv ha hb hab).exists

/-- **The circle pattern of a reflection group** whose automorphisms are induced by isometries. -/
theorem IsReflectionRep.nonempty_circlePattern {hD : IsInvariant X D}
    {ρ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : IsReflectionRep ρ)
    (hrigid : ∀ α : Ext hD ≃* Ext hD, ∃ T : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ z, ρ (α z) = T * ρ z * T⁻¹) (ho : ∀ g, ρ (incl hD g) ∈ orientationPreserving) :
    Nonempty (CirclePattern X D) := by
  obtain ⟨wall, o, -, hs, h0, h1, hp⟩ := h.exists_walls hrigid
  exact ⟨{
    φ := ρ.comp (incl hD)
    orientation := ho
    wall := wall
    value_smul := hs
    inner_eq_zero := h0 _ _
    inner_le := h1 _ _
    base := o
    value_base_pos := hp }⟩

end UniversalPairing
