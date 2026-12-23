/-
The lasagna machine without quantum degrees: the structures and their evaluation
(BallProduct).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.BallProduct

/-!
# Without quantum degrees: the structures and their evaluation

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.BallProduct`,
whose other lemmas are used as they are.

## Main definitions and results

* `BallProduct`
-/

open scoped Manifold ContDiff TensorProduct DirectSum
open Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

/-- A product on the homology of a link and a link in a ball outside it. -/
structure BallProduct {k : Type} [Field k] (A : SpaceTheory k) where
  /-- The product of two classes. -/
  mul : ∀ {L K : SpaceLink} {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) {a b c : ℤ}, a + b = c →
    A.space L a →ₗ[k] A.space K b →ₗ[k] A.space (L.insert K hs) c
  /-- The class of the empty link. -/
  one : ∀ L : SpaceLink, L.1 = 0 → A.space L 0
  /-- It spans the homology of the empty link, which sits in bidegree `(0, 0)`. -/
  one_spans' : ∀ (L : SpaceLink) (hL : L.1 = 0),
    one L hL ∈ A.part L 0 0 ∧ one L hL ≠ 0 ∧ Submodule.span k {one L hL} = ⊤ ∧
      ∀ h ≠ 0, Subsingleton (A.space L h)
  /-- Cobordisms outside and inside a moving ball act on the two factors. -/
  mul_natural' : ∀ {L L' K K' : SpaceLink} (o : ℝ → R3) (ρ : ℝ → ℝ),
    ContDiff ℝ ∞ o → ContDiff ℝ ∞ ρ →
    ∀ {o₀ o₁ : R3} {ρ₀ ρ₁ : ℝ} (h : IsBallSplit L K o₀ ρ₀) (h' : IsBallSplit L' K' o₁ ρ₁)
      (S : Knot.LinkCobordism L.2 L'.2) (S' : Knot.LinkCobordism K.2 K'.2)
      (T : Knot.LinkCobordism (L.insert K h).2 (L'.insert K' h').2),
    (∃ ε > 0, (∀ t < ε, o t = o₀ ∧ ρ t = ρ₀) ∧ ∀ t > 1 - ε, o t = o₁ ∧ ρ t = ρ₁) →
    (∀ t, 0 < ρ t) →
    (∀ p ∈ S.carrier, p.1 ∉ closedBall (o p.2) (ρ p.2)) →
    (∀ p ∈ S'.carrier, p.1 ∈ ball (o p.2) (ρ p.2)) → IsUnionOf T S S' →
    ∀ {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b),
      A.map T c (mul h hc x y) = mul h' hc (A.map S a x) (A.map S' b y)
  /-- Künneth. -/
  mul_bijective' : ∀ {L K : SpaceLink} {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) (c : ℤ),
    Function.Bijective
      (DirectSum.toModule k ℤ (A.space (L.insert K hs) c) fun a =>
        TensorProduct.lift (mul hs (add_sub_cancel a c)) :
        (⨁ a : ℤ, A.space L a ⊗[k] A.space K (c - a)) →ₗ[k] A.space (L.insert K hs) c)
  /-- Inserting into the empty link is the identity. -/
  one_mul' : ∀ {L K : SpaceLink} (hL : L.1 = 0) {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ)
    {c : ℤ} (hc : 0 + c = c) (C : Knot.LinkCobordism K.2 (L.insert K hs).2), IsProductOver C →
    ∀ y : A.space K c, mul hs hc (one L hL) y = A.map C c y
  /-- Two insertions commute with the Koszul sign. -/
  mul_comm' : ∀ {L K M : SpaceLink} {o o' : R3} {ρ ρ' : ℝ} (h : IsBallSplit L K o ρ)
    (h' : IsBallSplit L M o' ρ') (h₁ : IsBallSplit (L.insert K h) M o' ρ')
    (h₂ : IsBallSplit (L.insert M h') K o ρ),
    Disjoint (closedBall o ρ) (closedBall o' ρ') →
    ∀ (C : Knot.LinkCobordism ((L.insert K h).insert M h₁).2 ((L.insert M h').insert K h₂).2),
      IsProductOver C → ∀ {a b c ab ac d : ℤ} (hab : a + b = ab) (hac : a + c = ac)
        (e₁ : ab + c = d) (e₂ : ac + b = d) (x : A.space L a) (y : A.space K b) (z : A.space M c),
        A.map C d (mul h₁ e₁ (mul h hab x y) z) =
          ((-1 : k) ^ (b * c)) • mul h₂ e₂ (mul h' hac x z) y
  /-- An insertion inside the ball of an insertion. -/
  mul_assoc' : ∀ {L K M : SpaceLink} {o o' : R3} {ρ ρ' : ℝ} (h : IsBallSplit L K o ρ)
    (hKM : IsBallSplit K M o' ρ') (h₁ : IsBallSplit (L.insert K h) M o' ρ')
    (h₂ : IsBallSplit L (K.insert M hKM) o ρ),
    closedBall o' ρ' ⊆ ball o ρ →
    ∀ (C : Knot.LinkCobordism ((L.insert K h).insert M h₁).2 (L.insert (K.insert M hKM) h₂).2),
      IsProductOver C → ∀ {a b c ab bc d : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
        (e₁ : ab + c = d) (e₂ : a + bc = d) (x : A.space L a) (y : A.space K b) (z : A.space M c),
        A.map C d (mul h₁ e₁ (mul h hab x y) z) = mul h₂ e₂ x (mul hKM hbc y z)

end FloerLinks.LasagnaMachine

end
