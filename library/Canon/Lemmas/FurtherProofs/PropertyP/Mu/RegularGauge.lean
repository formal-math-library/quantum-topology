/-
Regular solutions with insertions and gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number

/-!
# Gauge transformations of regular solutions

Gauge transformations carry regular solutions of the equation and of the conditions of insertions to
regular solutions.  Nothing is assumed on the perturbation off the regions.

## Main results

* `FurtherProofs.PropertyP.IsRegularInsertion.gaugeTransform`: the theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q}
  {A : Fin 4 → M → ℍ[ℝ]} {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ]
  [NormedSpace ℂ Φ] {C : Insertions e G ι κ Φ} {x : ι → M}

/-- **Gauge transformations of regular solutions** with insertions. -/
theorem IsRegularInsertion.gaugeTransform (h : IsRegularInsertion he P C A x) (ht : IsTwist e q)
    {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hC : C.IsAdmissible P)
    (hA : IsConnection I q A) (hb : ∃ b, ∀ i x, ‖A i x‖ ≤ b) {v : M → ℍ[ℝ]}
    (hv : v ∈ gaugeGroup I q) (hb' : ∃ b, ∀ i x, ‖gaugeTransform e v A i x‖ ≤ b)
    (hx : C.value q A x = 0) : IsRegularInsertion he P C (gaugeTransform e v A) x := by
  obtain ⟨a, ha⟩ := hb
  obtain ⟨b, hb⟩ := hb'
  obtain ⟨⟨D, l⟩, hl, hinv⟩ := h
  dsimp only at hl hinv
  have hB := hA.gaugeTransform ht he hv
  have hu := inv_mem_gaugeGroup hv
  have hbu : ∃ C, ∀ i x, ‖frameDeriv e i (fun y => (v y)⁻¹) x‖ ≤ C :=
    exists_norm_frameDeriv_inv_le hv ⟨b + a, fun i x => by
      rw [frameDeriv_eq_of_gaugeTransform (ne_zero_of_mem_gaugeGroup hv x)]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hv.2.1, one_mul, mul_one]
      exact add_le_add (hb i x) (ha i x)⟩
  have hl' := hl.gaugeTransform ht hA
    (memLp_top_deformationPotential (fun i => (hA i).1.continuous) hN ha) hK₀ hd hC hv hbu
      (memLp_top_deformationPotential (fun i => (hB i).1.continuous) hN hb)
  have hui := inv_mem_gaugeGroup hu
  have hR := isBoundedField_twistForm hui (exists_norm_frameDeriv_inv_le hu hbu)
  have h1 := twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hu)
  have h2 := twistForm_inv_twistForm (ne_zero_of_mem_gaugeGroup hu)
  have hU : (conjugateJets he hu hbu ht).inverse.IsInvertible :=
    (isInvertible_twistedJetMul he ht _ _ hR (isTwistedField_twistForm hui) h1 h2).inverse
  have hU' : (conjugateLp hu hbu).IsInvertible :=
    isInvertible_twistedField _ _ hR.memLp_top (isTwistedField_twistForm hui) h1 h2
  have hT : (conditionTurn Φ (fun i => (v (x i))⁻¹) fun i => v (C.base i)).IsInvertible :=
    isInvertible_conditionTurn (fun i => inv_ne_zero (ne_zero_of_mem_gaugeGroup hv _))
      fun i => ne_zero_of_mem_gaugeGroup hv _
  have hid : (ContinuousLinearMap.id ℝ (ι → ℍ[ℝ])).IsInvertible := ⟨.refl ℝ _, rfl⟩
  refine ⟨(_, _), hl', ?_⟩
  convert (hU'.prodMap hT).comp (hinv.comp (hU.prodMap hid)) using 1
  rw [hC.derivPoints_gaugeTransform ht he hA hv x hx]
  exact ContinuousLinearMap.ext fun y => by simp

end FurtherProofs.PropertyP
