import Canon.Lemmas.SharedLemmasB.Proofs.AmenableSubfactor
import Canon.Lemmas.Links.Proofs.Subfactor.Models

/-!
# Amenable subfactors, with and without a Hilbert space

A subfactor of finite index is amenable when the squared norm of its principal graph is its
index. The graph can be read in a Jones tower of a `Canon.Subfactor`, or off the bimodules of an
inclusion of factors on a Hilbert space. Both readings give the same subfactors.

## Main results

* `Published.Links.SubfactorIsAmenable.isAmenable_iff`: a `Canon.Subfactor` is amenable exactly
  when the inclusions it is a copy of are amenable.
-/

universe u v

namespace Published.Links.SubfactorIsAmenable

open SubfactorModels

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N R : VonNeumannAlgebra H} {M : Type v} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M]
  [Canon.IIOneFactor M] {P : Canon.Subfactor M} {θ : M ≃⋆ₐ[ℂ] R.toStarSubalgebra}

/-- `Canon.Subfactor.IsAmenable` and `Subfactor.IsAmenable` are the same notion: when an
isomorphism carries the subfactor `P ⊆ M` onto the inclusion `N ≤ R` of factors of type II₁ on a
Hilbert space, one is amenable exactly when the other is. -/
theorem isAmenable_iff (h : IsCopy N R P θ) : P.IsAmenable ↔ Subfactor.IsAmenable N R := by
  obtain ⟨τ, hτ⟩ := h.isIIOneFactor_snd.2.2
  exact (SharedLemmasB.isAmenable_iff_copy h.isIIOneFactor_fst h.isIIOneFactor_snd h.le hτ
    (tr_eq hτ θ) h.mem_iff).symm

end Published.Links.SubfactorIsAmenable
