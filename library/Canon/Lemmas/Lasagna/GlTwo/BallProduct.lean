/-
Inserting a small split link into a link of space.
-/
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory

/-!
# Insertion of split links

A link `K` inside a round ball that misses the link `L` is split from it.  From a product on
separated links comes a product for this position, natural in cobordisms of `L` outside and of `K`
inside a moving ball.

## Main definitions

* `Lasagna.GlTwo.BallProduct`: the structure.
-/

open scoped Manifold ContDiff TensorProduct DirectSum
open Metric

noncomputable section

namespace Lasagna.GlTwo

/-- A round ball separates a link from another one. -/
structure IsBallSplit (L K : SpaceLink) (o : R3) (ρ : ℝ) : Prop where
  /-- The open ball contains the second link. -/
  subset_ball : K.2.carrier ⊆ ball o ρ
  /-- The closed ball misses the first link, and its radius is positive. -/
  disjoint_and_pos : Disjoint L.2.carrier (closedBall o ρ) ∧ 0 < ρ

theorem IsBallSplit.disjoint {L K : SpaceLink} {o : R3} {ρ : ℝ} (h : IsBallSplit L K o ρ) :
    ∀ i j s t, L.2 i s ≠ K.2 j t := fun i j s t e =>
  Set.disjoint_left.1 h.2.1 (Set.mem_iUnion.2 ⟨i, s, rfl⟩)
    (ball_subset_closedBall (e ▸ h.1 (Set.mem_iUnion.2 ⟨j, t, rfl⟩)))

/-- The union of a link and a split one. -/
abbrev SpaceLink.insert (L K : SpaceLink) {o : R3} {ρ : ℝ} (h : IsBallSplit L K o ρ) : SpaceLink :=
  ⟨L.1 + K.1, L.2.append K.2 h.disjoint⟩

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
  /-- Quantum degrees add. -/
  mul_part' : ∀ {L K : SpaceLink} {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) {a b c : ℤ}
    (hc : a + b = c) (i j : ℤ) (x : A.space L a) (y : A.space K b),
    x ∈ A.part L a i → y ∈ A.part K b j → mul hs hc x y ∈ A.part (L.insert K hs) c (i + j)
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

end Lasagna.GlTwo

end
