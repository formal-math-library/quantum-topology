/-
The holonomy of a class of loops of configurations and the official holonomy series.
-/
import Canon.Lemmas.KZ.LoopHolonomyEnveloping

/-!
# The holonomy of loops of configurations

`KZ.loopHolonomy x` sends a class of loops at a configuration `x` of `n` distinct points of the
plane to a series of horizontal chord diagrams.  The official `KZ.holonomySeries` of a piecewise
smooth path is a series in the enveloping algebra of the Drinfeld–Kohno Lie algebra, the generator
`t i j` of which is the chord between the strands `i` and `j`.  Under this identification of the two
algebras the holonomy of a class is the holonomy series of any piecewise smooth loop in the class;
every class contains such a loop.

## Main results

* `Published2.Links.KZ.loopHolonomy_eq_holonomySeries`: the value on a piecewise smooth loop.
* `Published2.Links.KZ.eq_loopHolonomy_iff`: these values determine the holonomy.
-/

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra _root_.KZ

namespace Published2.Links.KZ

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- **The holonomies agree**: on the class of a piecewise smooth loop `KZ.loopHolonomy` is the
official holonomy series of the loop, read as a series of horizontal chord diagrams. -/
theorem loopHolonomy_eq_holonomySeries (γ : Path x x)
    (hγ : IsPiecewiseSmooth (pathPoints γ) 0 1) :
    loopHolonomy x (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      envelopingEquiv ℂ n (holonomySeries n (pathPoints γ)) := by
  rw [holonomySeries_eq_envelopingHolonomy γ hγ]
  exact ((envelopingEquiv ℂ n).apply_symm_apply _).symm

/-- `KZ.loopHolonomy` is the only function on the classes of loops whose values on the piecewise
smooth loops are the official holonomy series. -/
theorem eq_loopHolonomy_iff
    (f : LoopGroup x → GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)) :
    f = loopHolonomy x ↔ ∀ γ : Path x x, IsPiecewiseSmooth (pathPoints γ) 0 1 →
      f (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        envelopingEquiv ℂ n (holonomySeries n (pathPoints γ)) := by
  refine ⟨fun h γ hγ => h ▸ loopHolonomy_eq_holonomySeries γ hγ, fun h => funext fun g => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := exists_isPiecewiseSmooth_representative g
  rw [h γ hγ, loopHolonomy_eq_holonomySeries γ hγ]

end Published2.Links.KZ
