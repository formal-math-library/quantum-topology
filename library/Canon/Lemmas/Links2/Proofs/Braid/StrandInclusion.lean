import Canon.Export.FiniteType.StrandInclusion
import Canon.Lemmas.Links2.Proofs.Braid.ConfigurationErasing

/-!
# The standard inclusion of braid groups and loops of configurations

Braids are words in Artin's generators or classes of loops of configurations of points of the plane.
The standard inclusion of the one into the braids on one more strand is the map that adds a point to
the right of all the others.

## Main results

* `Export.map_strandInclusion_eq_adjoinBraid`: the standard inclusion adds a straight strand.
* `Export.map_strandInclusion_eq_toBraid`: on pure braids it is the section of erasing that strand.
-/

open Braid Published2.Links.EraseStrand

namespace Export

variable {n : ℕ} {Φ : BraidGroup n ≃* ConfigBraidGroup n}
  {Ψ : BraidGroup (n + 1) ≃* ConfigBraidGroup (n + 1)}

/-- **The standard inclusion adds a straight strand on the right.**  Here `Φ` and `Ψ` read a word as
a class of loops of configurations, the generators as half twists. -/
theorem map_strandInclusion_eq_adjoinBraid (hΦ : ∀ j, Φ (BraidGroup.σ j) = halfTwistClass j)
    (hΨ : ∀ j, Ψ (BraidGroup.σ j) = halfTwistClass j) (b : BraidGroup n) :
    Ψ (strandInclusion n b) = adjoinBraid n (Φ b) :=
  DFunLike.congr_fun (BraidGroup.hom_ext (φ := Ψ.toMonoidHom.comp (strandInclusion n))
    (ψ := (adjoinBraid n).comp Φ.toMonoidHom) fun j => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hΦ, strandInclusion,
        BraidGroup.inclSucc, BraidGroup.lift_σ, hΨ]
      exact (adjoinBraid_halfTwistClass j).symm) b

/-- **On pure braids the standard inclusion is the section of erasing the last strand** that adds a
straight strand on the right: it takes the word of the pure braid `x` to a word of
`ConfigPureBraidGroup.adjoinStrand n x`. -/
theorem map_strandInclusion_eq_toBraid (hΦ : ∀ j, Φ (BraidGroup.σ j) = halfTwistClass j)
    (hΨ : ∀ j, Ψ (BraidGroup.σ j) = halfTwistClass j) {b : BraidGroup n}
    {x : ConfigPureBraidGroup n} (h : Φ b = ConfigPureBraidGroup.toBraid n x) :
    Ψ (strandInclusion n b) =
      ConfigPureBraidGroup.toBraid (n + 1) (ConfigPureBraidGroup.adjoinStrand n x) := by
  rw [map_strandInclusion_eq_adjoinBraid hΦ hΨ, h, toBraid_adjoinStrand]

end Export
