/-
Cobordisms to a cut surface mapped onto their gluings with the cobordism back.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutCobordism

/-!
# Cobordisms to a cut surface with the cobordism back absorbed

A cobordism `A` that ends at a cut surface can be mapped onto its gluing with the cobordism back to
the old surface, so that just the hemispheres at its end are identified in pairs.

## Main definitions

* `FurtherTheory.FRSGluing.collarDepth`: distances from the top of a cylinder in its collar.
* `FurtherTheory.FRSGluing.CutPieces.twoSided`: the collars of the two hemispheres of a circle as
  one map.
* `FurtherTheory.FRSGluing.IsCutAbsorption K A X Q`: `Q` maps `A` onto `X` in this way.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (flipZ pole side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}

/-- The collar coordinate at which the outgoing collar of a cylinder is at the distance `t` of its
top. -/
def collarDepth (t : ℝ) : ℝ :=
  t / (1 - 2 * t)

/-- The collars of the two hemispheres of a circle at a signed distance: that of the upper
hemisphere at positive and that of the lower one, through `z ↦ -z`, at negative distances. -/
def CutPieces.twoSided (K : CutPieces (M := E.surface) f ε Γ.surface) (A : DecoratedCobordism R Γ)
    (i : ι) (z : ℝ × S2) : A.toBordismB.carrier :=
  A.toBordismB.outCollar (halfLineMk (collarDepth |z.1|),
    if z.1 < 0 then K.cap i false (mirror z.2) else K.cap i true z.2)

/-- `Q` maps the cobordism `A` to a cut surface onto its gluing `X` with the cobordism back to the
old surface, which is absorbed by the collar. -/
structure IsCutAbsorption (K : CutPieces (M := E.surface) f ε Γ.surface)
    (A : DecoratedCobordism R Γ) (X : DecoratedCobordism R E) (Q : A.toBordismB.carrier → X.toBordismB.carrier) : Prop where
  continuous : Continuous Q
  surjective : Function.Surjective Q
  /-- Just the hemispheres are identified in pairs. -/
  eq_iff : ∀ a b, Q a = Q b ↔ a = b ∨ ∃ i u, 0 ≤ height u ∧
    ((a = A.toBordismB.outEnd (K.cap i true u) ∧
        b = A.toBordismB.outEnd (K.cap i false (mirror u))) ∨
      (b = A.toBordismB.outEnd (K.cap i true u) ∧
        a = A.toBordismB.outEnd (K.cap i false (mirror u))))
  /-- The incoming collar is kept near the end. -/
  inCollar : ∃ r > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × R.surface.carrier,
    halfLineCoord p.1 < r → Q (A.toBordismB.inCollar p) = X.toBordismB.inCollar p
  outEnd : ∀ x ∉ equators f, Q (A.toBordismB.outEnd (K.rest x)) = X.toBordismB.outEnd x
  /-- Near the marked points of the old surface the outgoing collar is kept. -/
  outCollar : ∀ m ∈ E.marks, ∀ᶠ p in 𝓝 (halfLineMk 0, m.pt),
    Q (A.toBordismB.outCollar (p.1, K.rest p.2)) = X.toBordismB.outCollar p
  /-- Inside it is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ a ∉ (𝓡∂ (2 + 1)).boundary A.toBordismB.carrier,
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q a
  /-- The two sides of an identified disc form a local diffeomorphism. -/
  across : ∀ i u, 0 < height u →
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (Q ∘ K.twoSided A i) (0, u)
  /-- The ribbons are kept, off the points where they cross the discs. -/
  figure_fst : {z ∈ X.graph.figure.1 |
      ∀ i, z.1 ≠ Q (A.toBordismB.outEnd (K.cap i true (ofSpace (pole true))))} =
    (A.graph.figure.map Q).1
  /-- The coupons are kept. -/
  figure_snd : X.graph.figure.2 = (A.graph.figure.map Q).2

end FurtherTheory.FRSGluing

end
