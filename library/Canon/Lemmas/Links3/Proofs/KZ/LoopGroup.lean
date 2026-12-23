/-
The group of loops at a configuration is the official pure braid group.
-/
import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.KZ.LoopCompletion

/-!
# Loops of configurations and the pure braid group

`KZ.LoopGroup x` is the fundamental group of the space of `n` distinct points of the plane at an
arbitrary configuration `x`.  The official pure braid group `Braid.ConfigPureBraidGroup n` is
taken at the configuration `(1, 2, …, n)`.  In both the left factor of a product runs first.

## Main results

* `Published3.Links.loopGroup_orderedBase`: at the configuration `(1, 2, …, n)` they are the same.
* `Published3.Links.exists_mulEquiv_loopGroup`: at any configuration they are isomorphic, by
  conjugation with a path.
-/

open MulOpposite

noncomputable section

namespace Published3.Links

variable {n : ℕ}

/-- At the configuration `(1, 2, …, n)` the group of loops is the official pure braid group. -/
theorem loopGroup_orderedBase :
    KZ.LoopGroup (Braid.orderedBase n) = Braid.ConfigPureBraidGroup n :=
  rfl

/-- **The group of loops at any configuration is isomorphic to the official pure braid group.**
For every configuration `x` there is a path `δ` from `(1, 2, …, n)` to `x` and an isomorphism
which takes the class of a loop `γ` to the class of the loop that runs back along `δ`, then along
`γ` and then along `δ`. -/
theorem exists_mulEquiv_loopGroup (x : TopCat.configurationSpace (Fin n) ℂ) :
    ∃ (δ : Path (Braid.orderedBase n) x) (e : Braid.ConfigPureBraidGroup n ≃* KZ.LoopGroup x),
      ∀ γ : Path (Braid.orderedBase n) (Braid.orderedBase n),
        e (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
          op (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (δ.symm.trans (γ.trans δ)))) := by
  have : PathConnectedSpace (TopCat.configurationSpace (Fin n) ℂ) :=
    ConfigurationSpace.pathConnectedSpace n
  let δ := PathConnectedSpace.somePath (Braid.orderedBase n) x
  exact ⟨δ, MulEquiv.op (FundamentalGroup.fundamentalGroupMulEquivOfPath δ), fun γ => rfl⟩

end Published3.Links
