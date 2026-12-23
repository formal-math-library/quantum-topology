/-
Twisted systems of a based diagram with one basepoint exist.
-/
import Canon.Lemmas.FloerApplications.Based.CLS.DiagramPeriodic
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Twist

/-!
# Twisted systems exist

Let a rule give one sign to each periodic domain of a diagram with one basepoint that misses it, the
sign of a sum being the product.  The domain of a class of discs and those of chosen classes from
one generator make a periodic domain, whose sign multiplies under juxtaposition.  So every system
has a twist by the rule.

## Main results

* `FurtherNotions.SuturedTransfer.exists_isTwist`: the twist.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Based
open Manifold3 (circleSet IsPeriodicDomain)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {D : BasedDiagram} {R : SignRule D}

/-- **Every system has a twist** by a rule that gives one sign to each periodic domain that misses
the basepoint and is multiplicative. -/
theorem exists_isTwist (hk : D.k = 1)
    (htot : ∀ F, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) F →
      ∃ ε, R F ε)
    (huniq : ∀ F F' ε ε',
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) F →
      (∀ q ∉ circleSet D.lower ∪ circleSet D.upper, F' q = F q) → R F ε → R F' ε' → ε' = ε)
    (hmul : ∀ F F' ε ε', R F ε → R F' ε' → R (F + F') (ε * ε'))
    (S : Set D.Generator) (o : TamedSystems D) : ∃ o₁, IsTwist R S o o₁ := by
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  let w := D.w ⟨0, hk ▸ Nat.one_pos⟩
  have hw : w ∉ circleSet D.lower ∪ circleSet D.upper := D.w_notMem _
  choose F hF using fun (x y : D.Generator) (φ : DiskClass D x y) => exists_isDomain φ
  choose! g hg using htot
  -- joined generators, and a class from the chosen one of each set of joined generators
  let J : Setoid D.Generator :=
    { r := fun x y => Nonempty (DiskClass D x y)
      iseqv := ⟨fun x => ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩,
        fun {x y} ⟨φ⟩ => ⟨(FarFloer.Signs.exists_inverse x.2 y.2 φ).choose⟩,
        fun {x y z} ⟨φ⟩ ⟨φ'⟩ => ⟨juxtapose φ φ'⟩⟩ }
  let r : D.Generator → D.Generator := fun x => (Quotient.mk J x).out
  have hr : ∀ x, Nonempty (DiskClass D (r x) x) := fun x => Quotient.mk_out (s := J) x
  let C : D.Generator → D.Surface → ℤ := fun x => F (r x) x (hr x).some
  -- the periodic domain of a class
  let N : ∀ x y : D.Generator, DiskClass D x y → D.Surface → ℤ := fun x y φ q =>
    (C x + F x y φ + -C y) q - (C x + F x y φ + -C y) w
  have hN : ∀ {x y : D.Generator} (φ : DiskClass D x y),
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) (N x y φ) :=
    fun {x y} φ => by
    have key : ∀ (z z' : D.Generator), z = z' → ∀ (a : DiskClass D z x) (b : DiskClass D z' y),
        IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) fun q =>
          (F z x a + F x y φ + -F z' y b) q - (F z x a + F x y φ + -F z' y b) w := by
      rintro z _ rfl a b
      obtain ⟨ψ, -, hψ⟩ := FarFloer.Signs.exists_inverse z.2 y.2 b
      exact D.isPeriodicDomain_sub_const (isDomain_juxtapose z.2 y.2 z.2
        (isDomain_juxtapose z.2 x.2 y.2 (hF z x a) (hF x y φ)) (hψ _ (hF z y b))) fun i =>
          congrArg _ (congrArg D.w (Subsingleton.elim _ _))
    exact key _ _ (congrArg Quotient.out (Quotient.sound (s := J) ⟨φ⟩)) _ _
  obtain ⟨o₁, ho⟩ := FarFloer.Signs.exists_orientation_of_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses o (κ := fun x y φ => g (N x y φ))
    (fun x y z φ φ' => (huniq _ _ _ _ (hN (x := x) (y := z) (juxtapose φ φ')) (fun q hq => by
      have h := (hF x z (juxtapose φ φ')).eqOn (isDomain_juxtapose x.2 y.2 z.2 (hF x y φ)
        (hF y z φ'))
      simp only [N, Pi.add_apply, Pi.neg_apply, h hq, h hw]
      ring) (hg _ (hN _)) (hmul _ _ _ _ (hg _ (hN φ)) (hg _ (hN φ')))).symm)
    fun x y φ φ' f f' k hf hf' hkk => huniq _ _ _ _ (hN φ) (fun q hq => by
      simp only [N, Pi.add_apply, Pi.neg_apply, (hF x y φ').eqOn hf' hq, (hF x y φ').eqOn hf' hw,
        (hF x y φ).eqOn hf hq, (hF x y φ).eqOn hf hw, hkk q hq, hkk w hw]
      ring) (hg _ (hN φ)) (hg _ (hN φ'))
  refine ⟨o₁, fun x _ φ f ε hf h0 hε => ?_⟩
  have h : ε = g (N x x φ) := huniq _ _ _ _ (hN φ) (fun q hq => by
    simp only [N, Pi.add_apply, Pi.neg_apply, (hF x x φ).eqOn hf hq, (hF x x φ).eqOn hf hw,
      show f w = 0 from h0 _]
    ring) (hg _ (hN φ)) hε
  exact h ▸ ho φ

end FurtherNotions.SuturedTransfer

end
