import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedOperators

/-!
# Solid framings of constructible bundles

A solid framing of a constructible bundle is an injection of the tangent spaces of its fibres into
the trivial bundle `ℝ³` (Ayala and Francis, Definition 2.33).  The fibres are manifolds with walls,
and the tangent space at a point is that of its stratum, the walls or their complement.

## Main definitions

* `HigherFusion.WalledBundle.SolidFraming B`: the solid framings of `B`.
* `HigherFusion.WalledBundle.Chain.SolidFraming c`: those of the bundles of a chain of isomorphisms
  that the isomorphisms preserve.
-/

open Set
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P Q : ParameterSpace} {n q : ℕ}

namespace WalledFamily

/-- The tangent vectors of the members of a family of manifolds with walls. -/
def tangents (W : WalledFamily Q) : Set (Q.Points W.dim × (Fin W.dim → ℝ)) :=
  {x | x.1 ∈ W.space ∧ x.2 ∈ tangentConeAt ℝ {y | (y, x.1.2) ∈ W.space} x.1.1}

/-- A continuous map that takes the tangent spaces of the manifolds linearly to `ℝ³`. -/
structure IsTangentMap (W : WalledFamily Q)
    (φ : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ) : Prop where
  eq_zero : ∀ x ∉ W.tangents, φ x = 0
  continuousOn : ContinuousOn φ W.tangents
  exists_matrix : ∀ w, ∃ A : Matrix (Fin 3) (Fin W.dim) ℝ, ∀ v, (w, v) ∈ W.tangents →
    φ (w, v) = A *ᵥ v

end WalledFamily

namespace WalledBundle

/-- A solid framing of a family `B` of constructible bundles: an injection of the fibrewise
constructible tangent bundle into the trivial bundle `ℝ³`, as Ayala and Francis describe it in
Section 1.2.  The tangent vectors of the fibres go to `ℝ³`, continuously on the unzips and
compatibly with the link maps, and the tangent spaces of the strata go there injectively.  At a wall
the map is given on the tangent space of the manifold, and it is injective on that of the wall. -/
@[ext]
structure SolidFraming (B : WalledBundle P n) where
  /-- The images of the tangent vectors. -/
  map : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) →
    Fin 3 → ℝ
  isTangentMap : ∀ j, (B.unzip j).IsTangentMap (map j)
  injOn : ∀ j, ∀ w ∈ (B.unzip j).space, w.2 ∈ overStratum P j →
    InjOn (fun v => map j (w, v)) ((B.unzip j).tangent w)
  link : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ (B.unzip j).tangents, x.1.2.2 ∈ face i j →
    ∀ L : (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip i).dim → ℝ),
      HasFDerivWithinAt (fun y => B.link i j h (y, x.1.2)) L {y | (y, x.1.2) ∈ (B.unzip j).space}
        x.1.1 → map j x = map i ((B.link i j h x.1, x.1.2.1, lower h x.1.2.2), L x.2)

/-- Solid framings of the bundles of a chain of isomorphisms that the isomorphisms preserve. -/
@[ext]
structure Chain.SolidFraming (c : Chain P q n) where
  /-- The solid framings of the bundles. -/
  framing : ∀ a : Fin (q + 1), (c.bundle a).SolidFraming
  iso : ∀ a b j, ∀ x ∈ ((c.bundle a).unzip j).tangents,
    ∀ L : (Fin ((c.bundle a).unzip j).dim → ℝ) →L[ℝ] (Fin ((c.bundle b).unzip j).dim → ℝ),
      HasFDerivWithinAt (fun y => c.iso a b j (y, x.1.2)) L
        {y | (y, x.1.2) ∈ ((c.bundle a).unzip j).space} x.1.1 →
          (framing a).map j x = (framing b).map j ((c.iso a b j x.1, x.1.2), L x.2)

end WalledBundle

end HigherFusion

end
