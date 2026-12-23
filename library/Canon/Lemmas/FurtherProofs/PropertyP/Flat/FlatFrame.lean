/-
Flat connections in two frames.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleNumber
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.DoubleGauge
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.CirclePieces

/-!
# Flat connections in two frames

Let two frames differ by rotations off a compact set.  Then flat connections with trivial ends have
the same properties in both frames, and gauge transformations are the same.

## Main results

* `FurtherProofs.PropertyP.isGaugeEquivalent_formIn_iff`: gauge equivalent connections.
* `FurtherProofs.PropertyP.IsDoubleGauge.formIn`: double-valued gauge transformations.
* `FurtherProofs.PropertyP.hasTrivialEnds_formIn`: connections with trivial ends.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

private theorem continuous_formTurn :
    Continuous fun p : (Fin 4 → Fin 4 → ℝ) × FormSpace => formTurn (Matrix.of p.1) p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_)
  have h1 : Continuous fun p : (Fin 4 → Fin 4 → ℝ) × FormSpace => p.1 i j := by fun_prop
  have h2 : Continuous fun p : (Fin 4 → Fin 4 → ℝ) × FormSpace => p.2 j := by fun_prop
  exact h1.smul h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {A B : Fin 4 → M → ℍ[ℝ]} {w : M → ℍ[ℝ]} {τ τ' : M → ℝ}

/-- Double-valued gauge transformations in a second frame. -/
theorem IsDoubleGauge.formIn (h : IsDoubleGauge e q w A B) :
    IsDoubleGauge f q w (formIn he f A) (formIn he f B) :=
  { h with
    exists_contMDiffAt := fun x => by
      obtain ⟨u, hu, hwu, hB⟩ := h.exists_contMDiffAt x
      refine ⟨u, hu, hwu, fun i => ?_⟩
      rw [gaugeTransform_formIn]
      simp only [PropertyP.formIn, hB] }

/-- Gauge equivalent connections in a second frame. -/
theorem isGaugeEquivalent_formIn_iff (hf : IsLocalFrameOn I E ∞ f univ) :
    IsGaugeEquivalent f q (formIn he f A) (formIn he f B) ↔ IsGaugeEquivalent e q A B := by
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [gaugeTransform_formIn]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← formIn_formIn hf he B, ← h, formIn_formIn]

/-- Flat connections in a second frame. -/
theorem curvature_formIn_eq_zero [CompleteSpace E] (hf : IsLocalFrameOn I E ∞ f univ)
    (hA : IsConnection I q A) {x : M} (h : ∀ i j, curvature he A i j x = 0) (i j : Fin 4) :
    curvature hf (formIn he f A) i j x = 0 := by
  rw [curvature_formIn fun i => (hA i).1.mdifferentiableAt (by simp)]
  simp [rotated, h]

/-- The inverse of a rotation is a rotation. -/
theorem frameMatrix_symm_mem (hf : IsLocalFrameOn I E ∞ f univ) {x : M}
    (h : frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    frameMatrix hf e x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have h1 : frameMatrix hf e x = star (frameMatrix he f x) := by
    rw [← one_mul (frameMatrix hf e x), ← Unitary.star_mul_self_of_mem
      (Matrix.mem_specialOrthogonalGroup_iff.1 h).1, mul_assoc, frameMatrix_mul_symm he hf, mul_one]
  exact h1 ▸ (star (⟨_, h⟩ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)).2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M]
  (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ) {K : Set M}
  (hK : IsCompact K)
  (hO : ∀ x ∉ K, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
include hf hK hO

/-- Connections with trivial ends in a second frame, which differs from the first one by rotations
far out. -/
theorem hasTrivialEnds_formIn (h : HasTrivialEnds e q τ A) (hτ : ∀ R, IsCompact {x | τ x ≤ R})
    (hτ' : Continuous τ') : HasTrivialEnds f q τ' (formIn he f A) := by
  obtain ⟨u, R, hu, hL, C, hC⟩ := h
  obtain ⟨R', hR'⟩ := ((hK.union (hτ R)).image hτ').bddAbove
  have h1 {x : M} (hx : R' < τ' x) : x ∉ K ∧ R < τ x := by
    have h1 : x ∉ K ∪ {x | τ x ≤ R} := fun h1 => (hR' (mem_image_of_mem _ h1)).not_gt hx
    simpa using h1
  have h2 {x : M} (hx : R' < τ' x) : ‖toForm (gaugeTransform f u (formIn he f A)) x‖ =
      ‖toForm (gaugeTransform e u A) x‖ := by
    rw [gaugeTransform_formIn, toForm_formIn, norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1
      (hO x (h1 hx).1)).1]
  have hS : MeasurableSet {x | R' < τ' x} := measurableSet_lt measurable_const hτ'.measurable
  refine ⟨u, R', fun x hx => hu x (h1 hx).2, ?_, C, fun x hx => (h2 hx).trans_le (hC x (h1 hx).2)⟩
  rw [restrict_frameVolume_eq he hf hS fun x hx => hO x (h1 hx).1]
  have h3 := hL.mono_measure (Measure.restrict_mono (fun x hx => (h1 hx).2) le_rfl)
  refine h3.congr_norm ?_ ((ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => (h2 hx).symm))
  have h4 := h3.aestronglyMeasurable
  have h5 : Continuous fun x i j => frameMatrix he f x i j :=
    continuous_pi fun i => continuous_pi fun j => (contMDiff_frameMatrix he hf i j).continuous
  rw [gaugeTransform_formIn, show toForm (formIn he f (gaugeTransform e u A)) = fun x => formTurn
    (Matrix.of fun i j => frameMatrix he f x i j) (toForm (gaugeTransform e u A) x) from rfl]
  generalize toForm (gaugeTransform e u A) = v at h4 ⊢
  have h6 := continuous_formTurn.comp_aestronglyMeasurable (h5.aestronglyMeasurable.prodMk h4)
  exact h6

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [SigmaCompactSpace M] in
/-- Bounded forms in a second frame. -/
theorem exists_norm_formIn_le (hA : ∃ L, ∀ i x, ‖A i x‖ ≤ L) :
    ∃ L, ∀ i x, ‖formIn he f A i x‖ ≤ L := by
  obtain ⟨L, hL⟩ := hA
  have h1 : ∀ i j, ∃ C, ∀ x ∈ K, ‖frameMatrix he f x i j‖ ≤ C := fun i j =>
    hK.exists_bound_of_continuousOn (contMDiff_frameMatrix he hf i j).continuous.continuousOn
  choose C hC using h1
  have h2 : ∀ i j x, ‖frameMatrix he f x i j‖ ≤ max (C i j) 1 := fun i j x => by
    by_cases hx : x ∈ K
    · exact (hC i j x hx).trans (le_max_left _ _)
    · exact (entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1
        (hO x hx)).1 i j).trans (le_max_right _ _)
  obtain ⟨B, hB⟩ := (finite_range fun i => ∑ j, max (C i j) 1 * L).bddAbove
  refine ⟨B, fun i x => (norm_sum_le_of_le _ fun j _ => ?_).trans (hB ⟨i, rfl⟩)⟩
  rw [norm_smul]
  exact mul_le_mul (h2 i j x) (hL j x) (norm_nonneg _) (by positivity)

end FurtherProofs.PropertyP
