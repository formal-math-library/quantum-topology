/-
Trees of pairs of pants times the circle and solid tori.
-/
import Canon.Lemmas.Topology.TorusLoop
import Canon.Manifold3.SeifertManifold
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Codes of graph manifolds

A graph manifold with finite first homology is a tree of pieces, which are pairs of pants times the
circle and solid tori.  The pair of pants is `Manifold3.holedAnnulus 1`, its boundary circles are
`Manifold3.boundaryCircle 1 i`.  Every boundary torus has coordinates in `S¹ × S¹`: on the pair of
pants times the circle the boundary circle and the fibre, on the solid torus `D² × S¹` the meridian
and the core.  Two tori are glued by an integer matrix of determinant `-1` in these coordinates.

## Main definitions

* `GraphManifold.Code`: rooted trees, for manifolds bounded by one torus.
* `GraphManifold.Code.Realises`: the manifolds with the coordinates of the boundary torus.
* `GraphManifold.Code.IsGroup`: their fundamental groups with the map from the group of the torus.
* `GraphManifold.ClosedCode`: two rooted trees glued along the boundary tori.
-/

open Topology Manifold3 Metric

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The gluings of two boundary tori that reverse their orientations: the integer matrices of
determinant `-1`.  The matrix `A` glues the point `x` of the second torus to the point
`Torus.monomialMap A x` of the first. -/
abbrev Gluing : Type :=
  {A : Matrix (Fin 2) (Fin 2) ℤ // A.det = -1}

/-- The inverse gluing. -/
def Gluing.symm (A : Gluing) : Gluing :=
  ⟨-A.1.adjugate, by simp [Matrix.det_neg, Matrix.det_adjugate, A.2]⟩

/-- The gluing of two pairs of pants times the circle that matches the fibres. -/
def fibreGluing : Gluing :=
  ⟨!![-1, 0; 0, 1], by simp⟩

/-- The *rooted trees* of pieces.  A leaf is a solid torus.  At a node there is a pair of pants
times the circle: its torus `0` is the boundary torus of the whole, and the boundary tori of two
trees are glued to its tori `1` and `2`. -/
inductive Code
  | solid : Code
  | node (A : Gluing) (s : Code) (B : Gluing) (t : Code) : Code

/-- The point of the torus `i` of the pair of pants times the circle. -/
def pantsTorus (i : Fin 3) (x : Circle × Circle) : holedAnnulus 1 × Circle :=
  (boundaryCircle 1 i x.1, x.2)

/-- The closed part `K` of a space, with the map `f` from the torus onto its boundary, is attached
to the torus `i` of the pair of pants times the circle, embedded by `j`, by the gluing `A`, and
meets it there only. -/
structure IsAttached {M : Type u} [TopologicalSpace M] (j : holedAnnulus 1 × Circle → M) (i : Fin 3)
    (A : Gluing) (K : Set M) (f : Circle × Circle → K) : Prop where
  isClosed : IsClosed K
  range_inter_eq : Set.range j ∩ K = Set.range (j ∘ pantsTorus i)
  apply_eq : ∀ x, (f x : M) = j (pantsTorus i (Torus.monomialMap A.1 x))

/-- The space `M` with the map `φ` from the torus onto its boundary is made of the pieces of the
tree. -/
def Code.Realises : Code → ∀ (M : Type u) [TopologicalSpace M], (Circle × Circle → M) → Prop
  | .solid, M, _, φ => ∃ e : closedBall (0 : ℂ) 1 × Circle ≃ₜ M,
      ∀ z w : Circle, φ (z, w) = e (⟨z, by simp [z.norm_coe]⟩, w)
  | .node A s B t, M, _, φ => ∃ (j : holedAnnulus 1 × Circle → M) (K L : Set M)
      (f : Circle × Circle → K) (g : Circle × Circle → L),
      IsClosedEmbedding j ∧ IsAttached j 1 A K f ∧ s.Realises K f ∧ IsAttached j 2 B L g ∧
        t.Realises L g ∧ Disjoint K L ∧ Set.range j ∪ K ∪ L = Set.univ ∧ φ = j ∘ pantsTorus 0

/-- Two rooted trees whose boundary tori are glued, for closed manifolds. -/
structure ClosedCode where
  /-- The first tree. -/
  left : Code
  /-- The gluing of the boundary torus of the second tree to that of the first. -/
  gluing : Gluing
  /-- The second tree. -/
  right : Code

/-- The space `Y` is made of the pieces of the closed tree. -/
def ClosedCode.Realises (c : ClosedCode) (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∃ (K L : Set Y) (f : Circle × Circle → K) (g : Circle × Circle → L),
    IsClosed K ∧ IsClosed L ∧ c.left.Realises K f ∧ c.right.Realises L g ∧ K ∪ L = Set.univ ∧
      K ∩ L = Set.range (fun x => (f x : Y)) ∧
        ∀ x, (g x : Y) = f (Torus.monomialMap c.gluing.1 x)

/-! ### The groups -/

/-- The fundamental group of the torus. -/
abbrev Lattice : Type :=
  Multiplicative (Fin 2 → ℤ)

/-- The map that a gluing induces on the fundamental groups of the tori. -/
def Gluing.hom (A : Gluing) : Lattice →* Lattice :=
  AddMonoidHom.toMultiplicative (Matrix.mulVecLin A.1).toAddMonoidHom

/-- The fundamental group of the pair of pants times the circle. -/
abbrev PantsGroup : Type :=
  FreeGroup (Fin 2) × Multiplicative ℤ

/-- The boundary circles of the pair of pants; their product is `1`. -/
def boundaryWord : Fin 3 → FreeGroup (Fin 2) :=
  ![(.of 0 * .of 1)⁻¹, .of 0, .of 1]

/-- The map of the group of the torus `i` to that of the pair of pants times the circle. -/
def peripheral (i : Fin 3) : Lattice →* PantsGroup where
  toFun v := (boundaryWord i ^ v.toAdd 0, .ofAdd (v.toAdd 1))
  map_one' := by simp
  map_mul' v w := by simp [zpow_add]

/-- The group `G` with the map `ψ` from the group of the boundary torus is the fundamental group of
the manifolds of the tree: that of the core of a solid torus, and at a node the amalgam of the group
of the pair of pants times the circle with those of the two subtrees. -/
def Code.IsGroup : Code → ∀ (G : Type u) [Group G], (Lattice →* G) → Prop
  | .solid, G, _, ψ => ∃ e : Multiplicative ℤ ≃* G, ∀ v, ψ v = e (.ofAdd (v.toAdd 1))
  | .node A s B t, G, _, ψ => ∃ (S T : Type u) (_ : Group S) (_ : Group T) (f : Lattice →* S)
      (g : Lattice →* T) (p : PantsGroup →* G) (k : S →* G) (l : T →* G),
      s.IsGroup S f ∧ t.IsGroup T g ∧ k.comp f = (p.comp (peripheral 1)).comp A.hom ∧
        l.comp g = (p.comp (peripheral 2)).comp B.hom ∧ ψ = p.comp (peripheral 0) ∧
        ∀ (H : Type u) [Group H] (p' : PantsGroup →* H) (k' : S →* H) (l' : T →* H),
          k'.comp f = (p'.comp (peripheral 1)).comp A.hom →
            l'.comp g = (p'.comp (peripheral 2)).comp B.hom →
              ∃! h : G →* H, h.comp p = p' ∧ h.comp k = k' ∧ h.comp l = l'

/-- The group `G` is the fundamental group of the manifolds of the closed tree. -/
def ClosedCode.IsGroup (c : ClosedCode) (G : Type u) [Group G] : Prop :=
  ∃ (S T : Type u) (_ : Group S) (_ : Group T) (f : Lattice →* S) (g : Lattice →* T) (k : S →* G)
    (l : T →* G), c.left.IsGroup S f ∧ c.right.IsGroup T g ∧
      l.comp g = (k.comp f).comp c.gluing.hom ∧
      ∀ (H : Type u) [Group H] (k' : S →* H) (l' : T →* H),
        l'.comp g = (k'.comp f).comp c.gluing.hom → ∃! h : G →* H, h.comp k = k' ∧ h.comp l = l'

/-! ### Reduced trees -/

/-- Either the tree has a node, or the gluing `A` attaches it, a solid torus, so that the fibre of
the pair of pants times the circle on the other side winds at least twice around the core. -/
def Gluing.IsReduced (A : Gluing) (s : Code) : Prop :=
  s = .solid → 2 ≤ |A.1 0 0|

/-- All solid tori of the tree are neighbourhoods of exceptional fibres. -/
def Code.IsReduced : Code → Prop
  | .solid => True
  | .node A s B t => A.IsReduced s ∧ s.IsReduced ∧ B.IsReduced t ∧ t.IsReduced

/-- The closed tree consists of two solid tori, or it has a node on the left and all of its solid
tori are neighbourhoods of exceptional fibres. -/
def ClosedCode.IsReduced (c : ClosedCode) : Prop :=
  c.left = .solid ∧ c.right = .solid ∨
    c.left ≠ .solid ∧ c.left.IsReduced ∧ c.gluing.IsReduced c.right ∧ c.right.IsReduced

end FurtherProofs.GraphManifold
