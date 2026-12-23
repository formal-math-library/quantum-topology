/-
An invariant horoball inside every invariant neighbourhood of a cusp.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.HoroballNest

/-!
# Invariant neighbourhoods of a cusp contain a connected one

Whether or not a neighbourhood of a cusp that its generators map onto itself is connected, it
contains a horoball that they map onto itself. A continuous logarithm on the neighbourhood is
therefore determined up to one constant on this horoball, so that the amounts added to it by the
group of the cusp do not depend on the neighbourhood.

* `Hyperbolic.CompleteStructure.IsCuspGenerators.exists_invariant_horoball_subset`.
-/

noncomputable section

namespace Hyperbolic.CompleteStructure

open Matrix Set

/-- A set between two horoballs that the first generator of a cusp group maps onto itself
contains, inside the inner horoball, a preconnected horoball that the whole group of the cusp
maps onto itself. -/
theorem IsCuspGenerators.exists_invariant_horoball_subset {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {m l : S.Γ} (hg : S.IsCuspGenerators m l)
    {g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ} {N : Set UpperHalfSpace}
    (h1 : horoball g₂ ⊆ N) (h2 : N ⊆ horoball g₁)
    (h3 : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N) :
    ∃ g₃ : SpecialLinearGroup (Fin 2) ℂ, horoball g₃ ⊆ horoball g₂ ∧
      IsPreconnected (horoball g₃) ∧
      (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball g₃ = horoball g₃ ∧
      (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball g₃ = horoball g₃ := by
  obtain ⟨g₀, a, b, hab, hm, hl, -⟩ := hg
  obtain ⟨T, hT0, hT⟩ := exists_forall_lt_t_smul_mem_horoball (hab.ne_zero 0) hm h1 h2 h3
  refine ⟨g₀ * dilationMatrix (T + 1) (by linarith), ?_⟩
  rw [horoball_mul_dilationMatrix]
  exact ⟨fun _ ⟨p, hp, e⟩ => e ▸ hT p ((lt_add_one T).trans hp),
    isPreconnected_image_smul_setOf_lt_t g₀ (by linarith),
    image_smul_setOf_t_mem_of_shift hm (Ioi (T + 1)),
    image_smul_setOf_t_mem_of_shift hl (Ioi (T + 1))⟩

end Hyperbolic.CompleteStructure

end
