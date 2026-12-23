/-
The lasagna machine over a commutative ring: space theory (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SpaceTheory
import Mathlib.RingTheory.Flat.Basic
import Canon.Lemmas.KhovanovStudies.RingMachine.Sign

/-!
# Over a commutative ring: space theory

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SplitProduct`: a product on the homology of separated links.
-/

open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- A product on the homology of separated links. -/
structure SplitProduct {k : Type} [CommRing k] (A : SpaceTheory k) where
  /-- The product of two classes, in the degree that is the sum of theirs. -/
  mul : ∀ {L K : SpaceLink} (hLK : IsSeparated L K) {a b c : ℤ}, a + b = c →
    A.space L a →ₗ[k] A.space K b →ₗ[k] A.space (L.join K hLK) c
  /-- The class of the empty link. -/
  one : ∀ L : SpaceLink, L.1 = 0 → A.space L 0
  /-- It spans the homology of the empty link, which sits in bidegree `(0, 0)`. -/
  one_spans' : ∀ (L : SpaceLink) (hL : L.1 = 0),
    one L hL ∈ A.part L 0 0 ∧ (∀ r : k, r • one L hL = 0 → r = 0) ∧ Submodule.span k {one L hL} = ⊤
        ∧
      ∀ h ≠ 0, Subsingleton (A.space L h)
  /-- Cobordisms on the two sides of a plane act on the two factors. -/
  mul_natural' : ∀ {L L' K K' : SpaceLink} (h : IsSeparated L K) (h' : IsSeparated L' K') (c₀ : ℝ)
    (S : Knot.LinkCobordism L.2 L'.2) (S' : Knot.LinkCobordism K.2 K'.2)
    (T : Knot.LinkCobordism (L.join K h).2 (L'.join K' h').2),
    (∀ p ∈ S.carrier, p.1 0 < c₀) → (∀ p ∈ S'.carrier, c₀ < p.1 0) → IsUnionOf T S S' →
    ∀ {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b),
      A.map T c (mul h hc x y) = mul h' hc (A.map S a x) (A.map S' b y)
  /-- Künneth: the products of all degrees of sum `c` are injective. -/
  mul_injective' : ∀ {L K : SpaceLink} (h : IsSeparated L K) (c : ℤ),
    Function.Injective
      (DirectSum.toModule k ℤ (A.space (L.join K h) c) fun a =>
        TensorProduct.lift (mul h (add_sub_cancel a c)) :
        (⨁ a : ℤ, A.space L a ⊗[k] A.space K (c - a)) →ₗ[k] A.space (L.join K h) c)
  /-- Künneth: they give all of the homology when one factor is flat. -/
  mul_surjective' : ∀ {L K : SpaceLink} (h : IsSeparated L K) (c : ℤ),
    ((∀ a, Module.Flat k (A.space L a)) ∨ ∀ a, Module.Flat k (A.space K a)) →
    Function.Surjective
      (DirectSum.toModule k ℤ (A.space (L.join K h) c) fun a =>
        TensorProduct.lift (mul h (add_sub_cancel a c)) :
        (⨁ a : ℤ, A.space L a ⊗[k] A.space K (c - a)) →ₗ[k] A.space (L.join K h) c)
  /-- An empty first factor is a unit. -/
  one_mul' : ∀ {L K : SpaceLink} (hL : L.1 = 0) (h : IsSeparated L K) {c : ℤ} (hc : 0 + c = c)
    (C : Knot.LinkCobordism K.2 (L.join K h).2), IsProductOver C →
    ∀ y : A.space K c, mul h hc (one L hL) y = A.map C c y
  /-- The product is associative. -/
  mul_assoc' : ∀ {L K M : SpaceLink} (hLK : IsSeparated L K) (hKM : IsSeparated K M)
    (h₁ : IsSeparated (L.join K hLK) M) (h₂ : IsSeparated L (K.join M hKM))
    (C : Knot.LinkCobordism ((L.join K hLK).join M h₁).2 (L.join (K.join M hKM) h₂).2),
    IsProductOver C → ∀ {a b c ab bc d : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
      (h₃ : ab + c = d) (h₄ : a + bc = d) (x : A.space L a) (y : A.space K b) (z : A.space M c),
      A.map C d (mul h₁ h₃ (mul hLK hab x y) z) = mul h₂ h₄ x (mul hKM hbc y z)
  /-- A half turn exchanges the factors with the Koszul sign. -/
  mul_comm' : ∀ {L K L' K' : SpaceLink} (h : IsSeparated L K) (h' : IsSeparated K' L') (θ : ℝ → ℝ)
    (SL : Knot.LinkCobordism L.2 L'.2) (SK : Knot.LinkCobordism K.2 K'.2)
    (S : Knot.LinkCobordism (L.join K h).2 (K'.join L' h').2),
    IsTurnTrack Real.pi θ SL → IsTurnTrack Real.pi θ SK → IsTurnTrack Real.pi θ S →
    ∀ {a b c : ℤ} (hab : a + b = c) (hba : b + a = c) (x : A.space L a) (y : A.space K b),
      A.map S c (mul h hab x y) =
        (negOnePow k ((a * b))) • mul h' hba (A.map SK b y) (A.map SL a x)

end KhovanovStudies.RingMachine

end
