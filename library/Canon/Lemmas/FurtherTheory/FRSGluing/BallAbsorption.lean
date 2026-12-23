/-
Fillings of twice cut surfaces mapped onto their gluings.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.Absorption
import Canon.Lemmas.FurtherTheory.FRSGluing.TwiceCut

/-!
# A filling and balls with both cobordisms absorbed

If `S ⊔ H` is `E` cut twice, then a filling of `S` together with a filling of the spheres `H` can be
mapped onto their gluing with the two cobordisms back to `E`, so that just the hemispheres of the
spheres are identified with those of `S`.

## Main definitions

* `FurtherTheory.FRSGluing.TwiceCut.IsGlued`: the points that are identified.
* `FurtherTheory.FRSGluing.TwiceCut.twoSided`: the collars on both sides of a hemisphere as one map.
* `FurtherTheory.FRSGluing.IsBallAbsorption T A B X R`: `R` maps `A` and `B` onto `X` in this way.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H R R' : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {U U' : ι → C}

/-- A point of a hemisphere of `S` is identified with its mirror image on the sphere. -/
def TwiceCut.IsGlued (T : TwiceCut E f ε U U' S H) (A : DecoratedCobordism R S)
    (B : DecoratedCobordism R' H) (a b : A.toBordismB.carrier ⊕ B.toBordismB.carrier) : Prop :=
  ∃ i s u, 0 ≤ side s * height u ∧ a = Sum.inl (A.toBordismB.outEnd (T.cap i s u)) ∧
    b = Sum.inr (B.toBordismB.outEnd (T.sphere i (mirror u)))

/-- The collars on both sides of a hemisphere at a signed distance: that of `A` at positive and that
of `B` at negative distances. -/
def TwiceCut.twoSided (T : TwiceCut E f ε U U' S H) (A : DecoratedCobordism R S)
    (B : DecoratedCobordism R' H) (i : ι) (s : Bool) (z : ℝ × S2) :
    A.toBordismB.carrier ⊕ B.toBordismB.carrier :=
  if z.1 < 0 then Sum.inr (B.toBordismB.outCollar
    (halfLineMk (collarDepth |z.1|), T.sphere i (mirror z.2)))
  else Sum.inl (A.toBordismB.outCollar (halfLineMk (collarDepth |z.1|), T.cap i s z.2))

/-- `Q` maps the filling `A` of `S` and the filling `B` of the spheres onto the filling `X` of `E`,
into which the two cobordisms back to `E` are absorbed. -/
structure IsBallAbsorption (T : TwiceCut E f ε U U' S H)
    (A : DecoratedCobordism DecoratedSurface.empty S)
    (B : DecoratedCobordism DecoratedSurface.empty H)
    (X : DecoratedCobordism DecoratedSurface.empty E)
    (Q : A.toBordismB.carrier ⊕ B.toBordismB.carrier → X.toBordismB.carrier) : Prop where
  continuous : Continuous Q
  surjective : Function.Surjective Q
  /-- Just the hemispheres are identified. -/
  eq_iff : ∀ a b, Q a = Q b ↔ ∃ c, (a = c ∨ T.IsGlued A B a c) ∧ (b = c ∨ T.IsGlued A B b c)
  outEnd : ∀ x ∉ equators f, Q (Sum.inl (A.toBordismB.outEnd (T.rest x))) = X.toBordismB.outEnd x
  /-- Near the marked points of `E` the outgoing collar is kept. -/
  outCollar : ∀ m ∈ E.marks, ∀ᶠ p in 𝓝 (halfLineMk 0, m.pt),
    Q (Sum.inl (A.toBordismB.outCollar (p.1, T.rest p.2))) = X.toBordismB.outCollar p
  /-- Inside it is a local diffeomorphism. -/
  isLocalDiffeomorphAt_inl : ∀ a ∉ (𝓡∂ (2 + 1)).boundary A.toBordismB.carrier,
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (Q ∘ Sum.inl) a
  isLocalDiffeomorphAt_inr : ∀ a ∉ (𝓡∂ (2 + 1)).boundary B.toBordismB.carrier,
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (Q ∘ Sum.inr) a
  /-- So it is across the poles of the hemispheres. -/
  across : ∀ i s, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
    (Q ∘ T.twoSided A B i s) (0, ofSpace (pole s))
  /-- The ribbons are kept, off the points where they cross the hemispheres. -/
  figure_fst : {z ∈ X.graph.figure.1 |
      ∀ i s, z.1 ≠ Q (Sum.inl (A.toBordismB.outEnd (T.cap i s (ofSpace (pole s)))))} =
    (A.graph.figure.map (Q ∘ Sum.inl)).1 ∪ (B.graph.figure.map (Q ∘ Sum.inr)).1
  /-- The coupons are kept. -/
  figure_snd : X.graph.figure.2 =
    (A.graph.figure.map (Q ∘ Sum.inl)).2 ∪ (B.graph.figure.map (Q ∘ Sum.inr)).2

end FurtherTheory.FRSGluing

end
