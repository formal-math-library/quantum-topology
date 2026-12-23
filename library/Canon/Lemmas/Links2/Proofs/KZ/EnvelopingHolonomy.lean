/-
The holonomy in the enveloping algebra and its scalar forms, in the proofs and officially.
-/
import Canon.Lemmas.KZ.LoopHolonomyEnveloping
import Canon.Topology.Knot.Kontsevich.KZOneForm

/-!
# The holonomy in the completed enveloping algebra

`KZ.envelopingHolonomy x` sends a class of loops at a configuration `x` of `n` distinct points of
the plane to a series in the enveloping algebra of the Drinfeld–Kohno Lie algebra.  It is the
official `KZ.holonomySeries` of the piecewise smooth loops in the class, a series of iterated
integrals of the scalar forms `KZ.increasingPairForm`.  These are the official
Knizhnik–Zamolodchikov forms up to their norming.

## Main results

* `Published2.Links.KZ.increasingPairForm_eq_smul_oneForm`: the scalar forms.
* `Published2.Links.KZ.envelopingHolonomy_eq_holonomySeries`: the value on a piecewise smooth loop.
* `Published2.Links.KZ.eq_envelopingHolonomy_iff`: these values determine the holonomy.
-/

open ChordDiagram.DrinfeldKohnoLieAlgebra _root_.KZ

namespace Published2.Links.KZ

variable {n : ℕ}

/-- **The scalar forms agree up to their norming**: at every point of the configuration space the
form of a pair `i < j` in the proofs is `(2πi)⁻¹` times the official Knizhnik–Zamolodchikov form. -/
theorem increasingPairForm_eq_smul_oneForm (q : IncreasingPair n)
    (z : KnizhnikZamolodchikov.configurationSpace n) :
    increasingPairForm q z =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • KnizhnikZamolodchikov.oneForm q.1.1 q.1.2 q.2.ne z := by
  rw [increasingPairForm, KnizhnikZamolodchikov.oneForm, smul_smul]
  rfl

variable {x : TopCat.configurationSpace (Fin n) ℂ}

/-- **The holonomies agree**: on the class of a piecewise smooth loop `KZ.envelopingHolonomy` is the
official holonomy series of the loop. -/
theorem envelopingHolonomy_eq_holonomySeries (γ : Path x x)
    (hγ : IsPiecewiseSmooth (pathPoints γ) 0 1) :
    envelopingHolonomy x
        (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      holonomySeries n (pathPoints γ) :=
  (holonomySeries_eq_envelopingHolonomy γ hγ).symm

/-- `KZ.envelopingHolonomy` is the only function on the classes of loops whose values on the
piecewise smooth loops are the official holonomy series. -/
theorem eq_envelopingHolonomy_iff (f : LoopGroup x → GradedCompletion (envelopingPart ℂ n)) :
    f = envelopingHolonomy x ↔ ∀ γ : Path x x, IsPiecewiseSmooth (pathPoints γ) 0 1 →
      f (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        holonomySeries n (pathPoints γ) := by
  refine ⟨fun h γ hγ => h ▸ envelopingHolonomy_eq_holonomySeries γ hγ, fun h => funext fun g => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := exists_isPiecewiseSmooth_representative g
  rw [h γ hγ, envelopingHolonomy_eq_holonomySeries γ hγ]

end Published2.Links.KZ
