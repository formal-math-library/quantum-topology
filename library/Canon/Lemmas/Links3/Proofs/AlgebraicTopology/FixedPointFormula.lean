/-
The localisation sum and the degree of a configuration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Ring
import Canon.Published3.AlgebraicTopology.FixedPointFormula

/-!
# The localisation formula for a configuration

The fixed points of a configuration lie in a tower cut out by the conditions of the pins.  A class
on it is integrated as a class on the whole tower, multiplied by the Euler class of the conditions.
The equivariant classes of the tower are the polynomials in its generators and in one further
variable, which stands for this Euler class.

## Main results

* `Published3.Links.FixedPointFormula.localSum_eq`: the localisation sum of a configuration is the
  sum of the localisation formula.
* `Published3.Links.FixedPointFormula.degree_eq`: the degree is the integral by this formula.
-/

open HodgeRiemann MvPolynomial

namespace Published3.Links.FixedPointFormula

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V) {k : ℕ}
  (arr : Fin k → c.Arrow)

/-- The restriction of the equivariant classes of the tower to a fixed point. -/
noncomputable def restriction (p : c.Point arr) :
    MvPolynomial (Option c.Gen) (MvPolynomial (c.Param k) ℝ) →ₐ[MvPolynomial (c.Param k) ℝ]
      MvPolynomial (c.Param k) ℝ :=
  aeval fun g => g.elim (c.pinned arr p) fun g => c.value arr p (MvPolynomial.X g)

/-- The weights of the torus on the tangent space of the tower at a fixed point. -/
noncomputable def weights (p : c.Point arr) : Multiset (MvPolynomial (c.Param k) ℝ) :=
  (∑ g, ((c.span g).erase (p.1.1.1 g)).val.map fun s =>
      if c.isDual g then MvPolynomial.X (Sum.inl (p.1.1.1 g)) - MvPolynomial.X (Sum.inl s)
      else MvPolynomial.X (Sum.inl s) - MvPolynomial.X (Sum.inl (p.1.1.1 g))) +
    (∑ r, (c.kernel p.1.1.2 r \ c.lowSet p.1.1.2 (c.low r)).val.map fun a =>
      MvPolynomial.X (Sum.inl (p.1.1.2 r)) - MvPolynomial.X (Sum.inl a)) +
    (Finset.univ.erase p.2).val.map fun e => c.root arr p.1 p.2 - c.root arr p.1 e

/-- The class that is integrated over the tower for a polynomial in the generators. -/
noncomputable def integrand (f : MvPolynomial c.Gen ℝ) :
    MvPolynomial (Option c.Gen) (MvPolynomial (c.Param k) ℝ) :=
  map (algebraMap ℝ _) (rename some f) * MvPolynomial.X none

/-- The restriction of the integrand is the restriction of the polynomial, multiplied by the Euler
class of the conditions. -/
theorem restriction_integrand (p : c.Point arr) (f : MvPolynomial c.Gen ℝ) :
    restriction c arr p (integrand c f) = c.value arr p f * c.pinned arr p := by
  have h : ((restriction c arr p).restrictScalars ℝ).comp
      ((mapAlgHom (Algebra.ofId ℝ _)).comp (rename some)) = c.value arr p := by
    ext g
    simp [restriction]
  rw [integrand, map_mul, ← h]
  simp [restriction]

/-- The Euler class of the tower at a fixed point is the product of the weights. -/
theorem prod_weights (p : c.Point arr) : (weights c arr p).prod = c.tangent arr p := by
  rw [weights, Multiset.prod_add, Multiset.prod_add, Multiset.prod_sum, Multiset.prod_sum]
  rfl

variable (f : MvPolynomial c.Gen ℝ)

/-- The localisation sum of a configuration is the sum of the localisation formula. -/
theorem localSum_eq : c.localSum arr f =
    fixedPointSum _ (restriction c arr) (weights c arr) (integrand c f) := by
  simp only [fixedPointSum, restriction_integrand, prod_weights]
  rfl

/-- The degree of a configuration is the integral by the localisation formula if the localisation
sum is a polynomial, and zero otherwise. -/
theorem degree_eq : (∀ h, c.degree arr f =
    fixedPointIntegral (restriction c arr) (weights c arr) (integrand c f) h) ∧
      ((¬ ∃ F : MvPolynomial (c.Param k) ℝ, algebraMap _ _ F = c.localSum arr f) →
        c.degree arr f = 0) := by
  refine ⟨fun h => ?_, fun h => dif_neg fun h' => h (h'.imp fun _ => Eq.symm)⟩
  have h' : ∃ P : MvPolynomial (c.Param k) ℝ, c.localSum arr f = algebraMap _ _ P :=
    h.imp fun _ h => (localSum_eq c arr f).trans h.symm
  rw [Configuration.degree, dif_pos h']
  exact congrArg _ (IsFractionRing.injective _ (FractionRing (MvPolynomial (c.Param k) ℝ))
    (h'.choose_spec.symm.trans ((localSum_eq c arr f).trans h.choose_spec.symm)))

end Published3.Links.FixedPointFormula
