import Canon.Other.Proofs.Subfactor.TraceSequence
import Canon.Published2.LimitTrace

/-!
# Tracial states on an inductive limit

The proofs about towers of relative commutants describe the tracial states on the inductive limit of
a sequence of algebras by four conditions on the functionals of the stages.  They are the official
tracial states, and so are the extreme ones.

## Main results

* `isTracialStateOnTower_iff`, `isExtremeTracialState_iff`.
-/

namespace Published2.Links.Subfactor

variable {A : ℕ → Type*} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ}

/-- For every sequence of complex `*`-algebras and all functionals on them, the tracial states of
the proofs on the inductive limit are the official ones. -/
theorem isTracialStateOnTower_iff :
    Canon.Subfactor.IsTracialStateOnTower ι φ ↔ LimitTrace.IsTracialState ι φ :=
  ⟨fun ⟨h, h1, h2, h3⟩ => ⟨h3, h1, h2, h⟩,
    fun h => ⟨h.map_next, h.map_one, h.map_mul_comm, h.nonneg⟩⟩

/-- For every sequence of complex `*`-algebras and all functionals on them, the extreme tracial
states of the proofs are the official ones. -/
theorem isExtremeTracialState_iff :
    Canon.Subfactor.IsExtremeTracialState ι φ ↔ LimitTrace.IsExtremeTracialState ι φ := by
  simp only [Canon.Subfactor.IsExtremeTracialState, LimitTrace.IsExtremeTracialState,
    isTracialStateOnTower_iff]

end Published2.Links.Subfactor
