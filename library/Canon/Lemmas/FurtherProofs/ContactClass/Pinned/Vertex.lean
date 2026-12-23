/-
Classes on given generators at the vertices of a based manifold.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Classes

/-!
# Classes on given generators at a vertex

At a vertex of the system of a based manifold some classes of the Floer group are represented by
cycles whose generators lie in a given set of generators of the diagram.  This is the notion
through which classes of distinguished generators are compared along the edges.

## Main definitions

* `FurtherProofs.ContactClass.IsVertexClassOn n T h`: the class `h` at the vertex `n` has a cycle
  on the generators in `T`.

## Main results

* `FurtherProofs.ContactClass.IsVertexClassOn.map`: maps given by coefficients.
* `FurtherProofs.ContactClass.eq_of_forall_isVertexClassOn`: the class of a generator is carried
  along.
-/

open FloerAnalysis HeegaardFloer Set
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The class `h` of the Floer group at the vertex `n` is represented by a cycle whose generators
lie in `T`. -/
def IsVertexClassOn (n : FloerVertex X f s) (T : Set n.diagram.Generator) (h : n.floerGroup) :
    Prop :=
  IsClassOn (R := ZMod 2) (G := ↥(n.diagram.spinGenerators s))
    (c := fun u v => levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1) (L := f.levels)
    {y | y.1 ∈ T} h

variable {n n' : FloerVertex X f s} {T U : Set n.diagram.Generator}
  {T' : Set n'.diagram.Generator}

theorem IsVertexClassOn.mono {h : n.floerGroup} (hh : IsVertexClassOn n T h) (hTU : T ⊆ U) :
    IsVertexClassOn n U h :=
  IsClassOn.mono hh fun _ hy => hTU hy

/-- Zero is the only class on generators of other structures. -/
theorem IsVertexClassOn.eq_zero {h : n.floerGroup} (hh : IsVertexClassOn n T h)
    (hT : Disjoint T (n.diagram.spinGenerators s)) : h = 0 :=
  IsClassOn.eq_zero (IsClassOn.mono hh fun y hy => (disjoint_left.1 hT hy y.2).elim)

/-- **Maps given by coefficients** carry the classes on `T` to classes on `T'` when no coefficient
leads from `T` out of `T'`. -/
theorem IsVertexClassOn.map
    {k : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ZMod 2}
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : InducesOnHomology (levelMap k f.levels) m)
    (hk : ∀ x y, x.1 ∈ T → y.1 ∉ T' → ∀ i ∈ f.levels, ∀ j ∈ f.levels, k x y (i - j) = 0)
    {h : n.floerGroup} (hh : IsVertexClassOn n T h) : IsVertexClassOn n' T' (m h) :=
  IsClassOn.map hm (fun x hx y hy => hk x y hx hy) hh

section Hat

variable {n n' : FloerVertex X Flavour.hat s} {x : n.diagram.Generator} {x' : n'.diagram.Generator}

/-- The element `h` at the vertex `n` is the class of the generator `x` of its structure. -/
abbrev IsVertexClassOf (n : FloerVertex X Flavour.hat s) (x : n.diagram.spinGenerators s)
    (h : n.floerGroup) : Prop :=
  IsGeneratorClass (R := ZMod 2) (G := ↥(n.diagram.spinGenerators s))
    (c := fun u v => levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1) x h

/-- **The class of a generator is carried along.**  When an isomorphism and its inverse carry the
classes on the one of two generators to those on the other, the class of the first goes to the
class of the second. -/
theorem eq_of_forall_isVertexClassOn (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
    (h₁ : ∀ h, IsVertexClassOn n {x} h → IsVertexClassOn n' {x'} (m h))
    (h₂ : ∀ h, IsVertexClassOn n' {x'} h → IsVertexClassOn n {x} (m.symm h))
    (hx : x ∈ n.diagram.spinGenerators s) (hx' : x' ∈ n'.diagram.spinGenerators s)
    {h : n.floerGroup} {h' : n'.floerGroup} (hh : IsVertexClassOf n ⟨x, hx⟩ h)
    (hh' : IsVertexClassOf n' ⟨x', hx'⟩ h') : m h = h' := by
  have e : ∀ {G : Type} {S : Set G} {x : G} (hx : x ∈ S), {y : S | y.1 ∈ ({x} : Set G)} =
      {⟨x, hx⟩} := fun hx => by
    ext y
    simp [Subtype.ext_iff]
  simp only [IsVertexClassOn, e hx, e hx'] at h₁ h₂
  exact eq_of_forall_isClassOn m h₁ h₂ hh hh'

end Hat

end FurtherProofs.ContactClass

end
