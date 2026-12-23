/-
Towers reached by their generators are generated.
-/
import Canon.Lemmas.BMW.MinusSpan
import Canon.Lemmas.KazhdanWenzl.BCD.TowerKernel

/-!
# Towers reached by their generators

* `TubaWenzl.Tower.isGenerated_of_surjective`: if the algebras of Birman, Wenzl and Murakami map
  onto the levels of a tower, each level is spanned by the products of the level below with `1`,
  the last crossing or the last cup over a cap.
-/

namespace TubaWenzl.Tower

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A)

/-- A tower reached by its generators is generated. -/
theorem isGenerated_of_surjective (h : ∀ n, Function.Surjective (T.genHom n)) :
    T.IsGenerated := by
  refine ⟨fun a => ?_, fun n => Submodule.eq_top_iff'.2 fun a => ?_⟩
  · obtain ⟨x, rfl⟩ := h 1 a
    obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl x
    exact ⟨algebraMap k _ c, by rw [AlgHom.commutes, AlgHom.commutes]⟩
  · obtain ⟨x, rfl⟩ := h (n + 2) a
    refine BWMAlgebra.induction_last P.r P.d (-P.eta) (C := fun x => T.genHom (n + 2) x ∈ _)
      (fun u v => ?_) (fun u v => ?_) (fun u v => ?_) (fun x y hx hy => ?_) (fun r x hx => ?_) x
    · refine Submodule.subset_span ⟨T.genHom (n + 1) u, T.genHom (n + 1) v, Or.inl ?_⟩
      rw [map_mul, genHom_incl, genHom_incl]
    · refine Submodule.subset_span ⟨T.genHom (n + 1) u, T.genHom (n + 1) v, Or.inr (Or.inl ?_)⟩
      rw [map_mul, map_mul, genHom_incl, genHom_incl, genHom_gLast]
    · refine Submodule.subset_span ⟨T.genHom (n + 1) u, T.genHom (n + 1) v, Or.inr (Or.inr ?_)⟩
      rw [map_mul, map_mul, genHom_incl, genHom_incl, genHom_eLast]
    · rw [map_add]
      exact add_mem hx hy
    · rw [map_smul]
      exact Submodule.smul_mem _ r hx

end TubaWenzl.Tower
