import Canon.Braid.Artin.Proofs.GeometricBraids
import Canon.Published3.Braid.LoopBraid

/-!
# Braids as loops of configurations: two versions that agree

A proof in the library reads a geometric braid on `n` strands as a loop of unordered configurations
of the plane.  Its maps between loops and braids are the official ones: the set of the points of a
configuration, the loop of a family of strands, the geometric braid of a loop and the homomorphism
from the fundamental group to the group of geometric braids.

## Main results

In the namespace `Published3.Links.LoopBraid`:

* `points_eq_configurationPoints`, `strandPath_eq_strandLoop`
* `loopBraid_eq`, `graphHom_eq_loopBraidHom`
-/

open Function Set unitInterval

namespace Published3.Links.LoopBraid

section Configuration

variable {ι M : Type*} [TopologicalSpace M]

/-- The proof's set of the points of an unordered configuration is the official one. -/
theorem points_eq_configurationPoints (c : UnorderedConfigurationSpace ι M) :
    UnorderedConfigurationSpace.points c = configurationPoints c :=
  rfl

/-- The proof's loop of strands with ends among the points of a configuration `w₀` is the official
one: distinct points among those of `w₀` form the configuration of `w₀`, so that the conditions on
the ends are those of the official loop. -/
theorem strandPath_eq_strandLoop [Finite ι] {w₀ : TopCat.configurationSpace ι M} (f : ι → C(I, M))
    (hf : ∀ t, Injective fun i => f i t) (h₀ : ∀ i, f i 0 ∈ range w₀.1)
    (h₁ : ∀ i, f i 1 ∈ range w₀.1) :
    UnorderedConfigurationSpace.strandPath f hf h₀ h₁ =
      strandLoop (UnorderedConfigurationSpace.mk w₀) f hf
        (UnorderedConfigurationSpace.mk_eq_of_forall_mem h₀)
        (UnorderedConfigurationSpace.mk_eq_of_forall_mem h₁) :=
  rfl

end Configuration

variable (n : ℕ)

variable {n} in
/-- The proof's geometric braid of a loop of configurations of the plane is the official one. -/
theorem loopBraid_eq (γ : Path (Braid.planeBase n) (Braid.planeBase n)) :
    Braid.loopBraid γ = Published3.loopBraid γ :=
  rfl

/-- The proof's homomorphism from the fundamental group of the configurations of the plane to the
group of geometric braids is the official one. -/
theorem graphHom_eq_loopBraidHom : Braid.graphHom n = loopBraidHom n :=
  MonoidHom.ext fun _ => rfl

end Published3.Links.LoopBraid
