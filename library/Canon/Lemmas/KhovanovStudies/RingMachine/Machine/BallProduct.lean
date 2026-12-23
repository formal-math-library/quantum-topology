/-
The lasagna machine over a commutative ring: ball product (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.SpaceTheory

/-!
# Over a commutative ring: ball product

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `BallProduct`: a product on the homology of a link and a link in a ball outside it.
* `flat_of_span_singleton`: a module spanned by a vector that no scalar kills is flat.
* `SpaceTheory.flat_of_spans`: the homology of a link spanned in degree `0` by a free class is
  flat.
-/

open scoped Manifold ContDiff TensorProduct DirectSum
open Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- A product on the homology of a link and a link in a ball outside it. -/
structure BallProduct {k : Type} [CommRing k] (A : SpaceTheory k) where
  /-- The product of two classes. -/
  mul : ∀ {L K : SpaceLink} {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) {a b c : ℤ}, a + b = c →
    A.space L a →ₗ[k] A.space K b →ₗ[k] A.space (L.insert K hs) c
  /-- The class of the empty link. -/
  one : ∀ L : SpaceLink, L.1 = 0 → A.space L 0
  /-- It spans the homology of the empty link, which sits in bidegree `(0, 0)`. -/
  one_spans' : ∀ (L : SpaceLink) (hL : L.1 = 0),
    one L hL ∈ A.part L 0 0 ∧ (∀ r : k, r • one L hL = 0 → r = 0) ∧ Submodule.span k {one L hL} = ⊤
        ∧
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
  /-- Künneth: the products of all degrees of sum `c` are injective. -/
  mul_injective' : ∀ {L K : SpaceLink} {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) (c : ℤ),
    Function.Injective
      (DirectSum.toModule k ℤ (A.space (L.insert K hs) c) fun a =>
        TensorProduct.lift (mul hs (add_sub_cancel a c)) :
        (⨁ a : ℤ, A.space L a ⊗[k] A.space K (c - a)) →ₗ[k] A.space (L.insert K hs) c)
  /-- Künneth: they give all of the homology when one factor is flat. -/
  mul_surjective' : ∀ {L K : SpaceLink} {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) (c : ℤ),
    ((∀ a, Module.Flat k (A.space L a)) ∨ ∀ a, Module.Flat k (A.space K a)) →
    Function.Surjective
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
          (negOnePow k ((b * c))) • mul h₂ e₂ (mul h' hac x z) y
  /-- An insertion inside the ball of an insertion. -/
  mul_assoc' : ∀ {L K M : SpaceLink} {o o' : R3} {ρ ρ' : ℝ} (h : IsBallSplit L K o ρ)
    (hKM : IsBallSplit K M o' ρ') (h₁ : IsBallSplit (L.insert K h) M o' ρ')
    (h₂ : IsBallSplit L (K.insert M hKM) o ρ),
    closedBall o' ρ' ⊆ ball o ρ →
    ∀ (C : Knot.LinkCobordism ((L.insert K h).insert M h₁).2 (L.insert (K.insert M hKM) h₂).2),
      IsProductOver C → ∀ {a b c ab bc d : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
        (e₁ : ab + c = d) (e₂ : a + bc = d) (x : A.space L a) (y : A.space K b) (z : A.space M c),
        A.map C d (mul h₁ e₁ (mul h hab x y) z) = mul h₂ e₂ x (mul hKM hbc y z)

/-- A module spanned by a vector that no scalar kills is flat. -/
theorem flat_of_span_singleton {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {x₀ : V}
    (h0 : ∀ r : k, r • x₀ = 0 → r = 0) (hspan : Submodule.span k {x₀} = ⊤) : Module.Flat k V :=
  Module.Flat.of_linearEquiv (M := k)
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k V x₀)
      ⟨(injective_iff_map_eq_zero _).2 h0, LinearMap.range_eq_top.1
        (by rw [LinearMap.range_toSpanSingleton]; exact hspan)⟩).symm

/-- The homology of a link spanned in degree `0` by a free class is flat. -/
theorem SpaceTheory.flat_of_spans {k : Type} [CommRing k] (A : SpaceTheory k) {L : SpaceLink}
    {x₀ : A.space L 0} (h0 : ∀ r : k, r • x₀ = 0 → r = 0) (hspan : Submodule.span k {x₀} = ⊤)
    (hoth : ∀ h ≠ 0, Subsingleton (A.space L h)) (a : ℤ) : Module.Flat k (A.space L a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact flat_of_span_singleton h0 hspan
  · have := hoth a ha
    infer_instance

end KhovanovStudies.RingMachine

end
