/-
The gauge class of a perturbed critical point.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.Admissible

/-!
# The gauge class of a perturbed critical point

## Main result

* `SingularInstanton.AuxData.mem_gaugeClass_self`: a critical point lies in its gauge class.
-/

open scoped Quaternion

namespace SingularInstanton.AuxData

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- A critical point lies in its gauge class. -/
theorem mem_gaugeClass_self {a : AuxData Γ M} {β : Form}
    (h : β ∈ criticalSet Γ.complement a.metric M a.perturbation) : β ∈ a.gaugeClass β :=
  ⟨h, h, fun _ => 1, ⟨contDiffOn_const, by simp⟩, fun k _ hx => (gaugeTransform_of_eq_one
    Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter (fun _ _ => rfl) β k hx).symm⟩

end SingularInstanton.AuxData
