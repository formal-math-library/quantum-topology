/-
Infinitely many knots with trivial symmetry group.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingHyperbolic
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TrivialTwisted

/-!
# Infinitely many knots with trivial symmetry group

The fused knot is twisted along its four rings, with a given number of turns along the first two
rings together.  Infinitely many types of knots with trivial symmetry group arise.

## Main results

* `FurtherProofs.HaydenSundberg.exists_twists`
-/

noncomputable section

open Knot

namespace FurtherProofs.HaydenSundberg

/-- **Infinitely many knots with trivial symmetry group.**  There are infinitely many ways to twist
the fused knot along its rings, with `g` turns along the first two rings together, that give knots
of pairwise different types with trivial symmetry groups. -/
theorem exists_twists (g : ℤ) : ∃ t : ℕ → Fin 4 → ℤ, (∀ n, t n 0 + t n 1 = g) ∧
    (Pairwise fun a b => ¬(twistedLink isTwistSites_ringSite disjoint_ringedKnot
      (t a)).toSphere.UnorientedEquivalent
        (twistedLink isTwistSites_ringSite disjoint_ringedKnot (t b)).toSphere) ∧
    ∀ n, HasTrivialSymmetryGroup
      (twistedLink isTwistSites_ringSite disjoint_ringedKnot (t n)).toSphere := by
  obtain ⟨t, ht, hg, hne⟩ := exists_slopes g
  obtain ⟨S, -, hS⟩ := isHyperbolic_ringLink_ringedKnot
  obtain ⟨φ, -, hφ, hp⟩ := exists_strictMono_not_unorientedEquivalent isTwistSites_ringSite.toSphere
    (disjoint_carrier_toSphere disjoint_ringedKnot) S hS ht
    (eventually_hasTrivialSymmetryGroup isHyperbolic_ringLink_ringedKnot ht hg hne)
  refine ⟨fun n => t (φ n), fun n => hg _, fun a b hab => ?_, fun n => (hφ n).2⟩
  beta_reduce
  rw [toSphere_twistedLink, toSphere_twistedLink]
  exact hp hab

end FurtherProofs.HaydenSundberg

end
