/-
The values of a split diagram under a monoidal lasagna algebra.
-/
import Canon.Lasagna.KhovanovTheory

/-!
# Values of split diagrams

If the total evaluation of a two-ball diagram is onto, the values of the diagram on homogeneous
labels span the module of its output link.

## Main results

* `Lasagna.Theory.span_evaluate_eq_top`.
-/

open scoped DirectSum TensorProduct

noncomputable section

namespace Lasagna.Theory

variable {k : Type} [Field k] {N : ℕ}

/-- If the total evaluation of a two-ball diagram is onto, its values span. -/
theorem span_evaluate_eq_top (A : Theory.{0} k N) {L : Bool → SphereLink} {T : SphereLink}
    {E : Diagram L T} (h : Function.Surjective (A.totalEvaluate E)) :
    Submodule.span k (Set.range fun q : Σ d : Bool → ℤ × ℤ, ∀ b, A.space (L b) (d b) =>
      DirectSum.of (fun p => A.space T p) (E.surface.degree N q.1) (A.evaluate E q.1 q.2)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨z, rfl⟩ := h y
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add z w hz hw => rw [map_add]; exact add_mem (hz trivial) (hw trivial)
  | of d t =>
    rw [totalEvaluate, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [map_smul, LinearMap.comp_apply, PiTensorProduct.lift.tprod, DirectSum.lof_eq_of]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨d, v⟩, rfl⟩)
    | add t t' ht ht' => rw [map_add]; exact add_mem (ht trivial) (ht' trivial)

end Lasagna.Theory

end
