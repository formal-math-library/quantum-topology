/-
Lower bounds for the adjoint at nearly constant connections on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Isolated
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovedDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OntoBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Dual bounds at nearly constant connections

If all critical connections on a closed three-manifold are non-degenerate, the linearised equation
is an isomorphism at the constant connections on the cylinder.  There are finitely many classes, and
the perturbation acts slice by slice.  So its adjoint is bounded below, with one constant, on all
pieces of the cylinder where a connection is near a constant one up to a gauge transformation.

## Main result

* `FurtherProofs.InstantonKnot.SliceDatum.exists_hasDualBound`: the bound.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] (N : SliceDatum J)

/-- The bound at a constant connection. -/
private theorem exists_hasDualBound_liftForm (hN : N.term.IsRegular) (s : N.CriticalClass) :
    ∃ c, N.perturbation.HasDualBound (fun p => liftForm (s.out.1 p.2)) univ c := by
  have hA : N.bundle.cylinder.IsConnection fun p => liftForm (s.out.1 p.2) :=
    s.out.2.1.path.isConnection_pathForm
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    s.out.2.1.1.continuous_norm.continuousOn
  have hb : ∃ K, ∀ p : ℝ × N.Slice, ‖liftForm (s.out.1 p.2)‖ ≤ K := ⟨K, fun p => by
    have h := hK p.2 (mem_univ _)
    rw [norm_norm] at h
    simpa [liftForm, PiLp.norm_eq_of_L2, Fin.sum_univ_succ] using h⟩
  obtain ⟨C, hC⟩ := N.frame.exists_isSobolevPiece_cylinder
  refine Perturbation.IsOntoAt.exists_hasDualBound ⟨hA, hb, fun C hC => ?_⟩
    (N.bundle.cylinder.imaginaryForms.isEmbedded hC)
  exact (isInvertible_sliceDeriv s.out.2.1 (hN _ s.out.2) hA hb (fun _ => rfl) hC).bijective.2

/-- **The dual bound at nearly constant connections** on pieces of the cylinder. -/
theorem exists_hasDualBound [ConnectedSpace N.Slice] (hN : N.term.IsRegular) :
    ∃ (c : ℝ≥0) (δ : ℝ), 0 < δ ∧
      ∀ (A : ℝ × N.Slice → FormSpace) (s : N.CriticalClass) (Θ : Set ℝ), IsOpen Θ →
        N.bundle.cylinder.IsConnection A → (∃ g ∈ N.bundle.cylinder.gaugeGroup, ∀ t ∈ Θ, ∀ y,
          ‖N.bundle.cylinder.gaugeTransform g A (t, y) - liftForm (s.out.1 y)‖ ≤ δ) →
        N.perturbation.HasDualBound A (Θ ×ˢ univ) c := by
  have := N.term.finite_criticalClass hN
  have := Fintype.ofFinite N.CriticalClass
  choose c hc using N.exists_hasDualBound_liftForm hN
  set b := 32 + N.perturbation.majorant.bound ^ 2
  set d := ∑ s, c s
  refine ⟨2 * d, (2 * (d + 1) * b : ℝ≥0)⁻¹, by positivity, fun A s Θ _ hA ⟨g, hg, h⟩ => ?_⟩
  have h1 := (hc s).mono subset_rfl (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s))
  refine Perturbation.HasDualBound.of_gaugeTransform (h1.of_near (δ := (2 * (d + 1) * b)⁻¹)
    s.out.2.1.path.isConnection_pathForm (hA.gaugeTransform hg) (subset_univ _) subset_rfl
      (fun f h hfh p hp => N.term.majorant_perturbation_congr _ _ fun _ y => hfh ⟨hp.1, mem_univ y⟩)
        (fun p hp => h p.1 hp.1 p.2) ?_) hA hg
  have hb : b ≠ 0 := by positivity
  rw [mul_inv, mul_comm _ b⁻¹, mul_inv_cancel_left₀ hb, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) two_pos, one_mul, mul_comm]
  exact mul_le_mul_right le_self_add _

end FurtherProofs.InstantonKnot.SliceDatum
