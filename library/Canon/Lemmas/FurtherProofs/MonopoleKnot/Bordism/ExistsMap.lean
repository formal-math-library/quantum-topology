/-
The monopoles on a bordism with a spin-c structure can be counted.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Glue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.IsMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Twist
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.ExistsRegular

/-!
# Maps of bordisms exist

On each bordism with a spin-c structure there is a regular metric and perturbation.  So the spin-c
structure has a map of chains which counts its monopoles.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.Model.exists_isRegularOver`: the metric and perturbation.
* `FurtherProofs.MonopoleKnot.Bordism.Structure.exists_isMap`: the map.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X : Bordism Y Y'}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

/-- **A regular metric and perturbation**: that of the bordism, with one self-dual form. -/
theorem Model.exists_isRegularOver (M : X.Model N N') : ∃ P : M.bundle.Family Unit,
    P.metric () = 1 ∧ P.IsOver M.ends ∧ (∀ m, ∃ k, P.neckTerm m = M.ends.endTerm k) ∧
      P.IsRegularOver M.ends (fun _ _ => ()) univ 0 := by
  obtain ⟨P, h1, hP, hr, hn, -⟩ := M.ends.exists_isRegularOver
    (Sum.rec (fun i => (N i).isRegular) fun i => (N' i).isRegular)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ hU hne => M.exists_lt_time 0 hU hne) 0
  exact ⟨P, h1, hP, hn, hr⟩

/-- **The map** of a spin-c structure. -/
theorem Structure.exists_isMap (σ : X.SignSystem) (S : X.Structure N N') : ∃ f, S.IsMap σ f := by
  obtain ⟨M, hM⟩ := S.exists_model
  obtain ⟨P, -, hP, -, hr⟩ := M.exists_isRegularOver
  exact ⟨_, X, .refl X.Space, ⟨⟨(MetricFrame.isIdentification_refl_iff.2 rfl).isPositive, rfl, rfl,
    fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩, fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩⟩, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩, M, P, Structure.IsEquiv.agreesAlong (S := M.toStructure) hM, hP, hr, rfl⟩

end FurtherProofs.MonopoleKnot.Bordism
