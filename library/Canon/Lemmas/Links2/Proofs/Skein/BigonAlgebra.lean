import Canon.Lemmas.Links2.Proofs.Skein.BigonEntries
import Canon.Lemmas.Skein.BigonBasis
import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis

/-!
# Parallel arcs in the bigon

The stated skein algebras of the bigon of the proofs and of the official one are isomorphic, by the
isomorphism that sends an arc across the bigon to the arc with the same states.  It sends every
diagram of parallel arcs to the diagram with the same states, and the canonical basis onto the
canonical basis.

## Main results

* `Published2.Links.Skein.bigonEquiv_parallelArcs`: the diagrams of parallel arcs.
* `Published2.Links.Skein.image_canonicalBasis`: the canonical bases agree.
-/

open Canon.Skein.BigonSkeinAlgebra
open Skein.Bigon (arcs arcs_zero mk_arcs_one_succ)

namespace Published2.Links.Skein

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- **Parallel arcs.**  A diagram of any number of parallel arcs, with any states at the ends, goes
to the official diagram with the same states. -/
theorem bigonEquiv_parallelArcs : ∀ {n : ℕ} (η μ : Fin n → ℤˣ),
    bigonEquiv u (parallelArcs u η μ) = arcs R u η μ
  | 0, η, μ => by
    rw [parallelArcs_zero, map_one, arcs, arcs_zero, Skein.StatedSkein.one_def]
  | n + 1, η, μ => by
    rw [arcs, mk_arcs_one_succ, ← arcs, ← arcs, ← bigonEquiv_arc, ← bigonEquiv_parallelArcs,
      ← map_mul, ← parallelArcs_snoc]
    exact congrArg _ (congrArg₂ _ (Fin.snoc_init_self η).symm (Fin.snoc_init_self μ).symm)

/-- **The canonical basis** of the stated skein algebra of the bigon in the proofs corresponds to
the official one. -/
theorem image_canonicalBasis :
    bigonEquiv u '' canonicalBasis u = Skein.Bigon.canonicalBasis R u := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, rfl⟩
    rw [bigonEquiv_parallelArcs]
    exact Skein.Bigon.mk_arcs_one_mem_canonicalBasis R u hη hμ
  · obtain ⟨n, η, μ, hη, hμ, rfl⟩ := Skein.Bigon.exists_of_mem_canonicalBasis R u hx
    exact ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, bigonEquiv_parallelArcs u η μ⟩

end Published2.Links.Skein
