/-
Coalgebras spanned by group-like elements are cosemisimple.
-/
import Canon.RingTheory.Coalgebra.Semisimple
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Coalgebras spanned by group-like elements

* `HandleCalculus.Coalg.isCosemisimple_of_basis`: a coalgebra with a basis of group-like
  elements is a direct sum of simple subcoalgebras, whatever its dimension.
* `HandleCalculus.Coalg.isCosemisimple_monoidAlgebra`: so is every monoid algebra.
-/

open Coalgebra TensorProduct

namespace HandleCalculus.Coalg

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- A coalgebra with a basis of group-like elements is the direct sum of their lines. -/
theorem isCosemisimple_of_basis {ι : Type*} (b : Module.Basis ι k C)
    (hb : ∀ i, IsGroupLikeElem k (b i)) : Coalgebra.IsCosemisimple k C := by
  refine ⟨Set.range fun i => Submodule.span k {b i}, ?_,
    b.linearIndependent.iSupIndep_span_singleton.sSupIndep_range, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun x hx => ?_, by simpa [Submodule.span_singleton_eq_bot] using b.ne_zero i,
      fun E hE _ => ((nonzero_span_atom _ (b.ne_zero i)).le_iff).1 hE⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, (hb i).comul_eq_tmul_self]
    exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _
      (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _))
  · rw [sSup_range, ← Submodule.span_range_eq_iSup, b.span_eq]

/-- A monoid algebra, for example the Laurent polynomials as the algebra of the integers, is
cosemisimple. -/
theorem isCosemisimple_monoidAlgebra (k G : Type*) [Field k] [Monoid G] :
    Coalgebra.IsCosemisimple k (MonoidAlgebra k G) :=
  isCosemisimple_of_basis (MonoidAlgebra.basis G k) fun g => by
    rw [MonoidAlgebra.basis_apply]
    exact MonoidAlgebra.isGroupLikeElem_single_one g

end HandleCalculus.Coalg
