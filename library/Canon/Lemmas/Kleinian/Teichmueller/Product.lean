/-
Finite products of spaces of deformations.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Parameter

/-!
# Finite products of spaces of deformations

The space of a finite family of frames carries the largest of the distances of the components.
It inherits the paths of almost the distance and the parameters by invariant coefficients, the
forms in which the fixed point theorem of the gluing map uses them.

## Main results

* `Kleinian.Teichmueller.Space.exists_path_pi`: the paths.
* `Kleinian.Teichmueller.Space.eventually_exists_param_pi`: parameters of almost the distance.
-/

noncomputable section

open Filter MeasureTheory Set Topology

namespace Kleinian.Teichmueller.Space

variable {ι : Type*} [Fintype ι] {A : ι → Frame}

/-- **Almost shortest paths in a product.** -/
theorem exists_path_pi (v w : ∀ i, Space (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → ∀ i, Space (A i), γ 0 = v ∧ γ 1 = w ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) ≤ (dist v w + ε) * |s - t| := by
  choose γ h0 h1 hγ using fun i => exists_path (v i) (w i) hε
  refine ⟨fun t i => γ i t, funext h0, funext h1, fun s hs t ht => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg (add_nonneg dist_nonneg hε.le) (abs_nonneg _))).2 fun i =>
    (hγ i s hs t ht).trans ?_
  gcongr
  exact dist_le_pi_dist v w i

/-- Near a point the parameters can be chosen of almost the distance. -/
theorem eventually_exists_param_pi (v : ∀ i, Space (A i)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in 𝓝 v, ∃ f : ∀ i, coefficientSpace (v i).rep,
      (fun i => param (v i).rep (f i)) = u ∧ ‖f‖ ≤ (1 + η) * dist u v :=
  Eventually.of_forall fun u => by
    choose f hf _ hb using fun i => exists_param_eq (v i).rep (u i) hη
    refine ⟨f, funext hf, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hb i).trans ?_⟩
    rw [mk_rep]
    gcongr
    exact dist_le_pi_dist u v i

end Kleinian.Teichmueller.Space
