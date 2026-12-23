/-
The auxiliary data that are used for the Floer complex of a link with an arc are tame.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.ExistsData

/-!
# The data of the Floer complex

The Floer complex of a link with an arc is defined with tame auxiliary data, if there are any.  Tame
data exist for every link with an arc.

## Main result

* `FurtherNotions.InstantonSigns.isTame_tame`: the data used for the complex are tame.
-/

open scoped Quaternion
open SingularInstanton

namespace FurtherNotions.InstantonSigns

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}

/-- **The data used for the Floer complex are tame**, since tame data exist. -/
theorem isTame_tame (a : AuxData Γ A₀) :
    IsTame Γ.complement a.tame.metric A₀ a.tame.perturbation := by
  obtain ⟨-, -, hG, -, -, hA, -⟩ := a.isAdmissible
  obtain ⟨f, hf, h⟩ := hG.exists_isTame hA
  have h1 : ∃ b : AuxData Γ A₀, IsTame Γ.complement b.metric A₀ b.perturbation :=
    ⟨⟨a.metric, f, A₀, h⟩, hf⟩
  unfold AuxData.tame
  split_ifs with h2
  exacts [h2, h1.choose_spec]

end FurtherNotions.InstantonSigns
