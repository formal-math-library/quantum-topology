/-
The linearised equations at connections which are near each other, with a term on an end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.NearOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Operators
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Decay

/-!
# The linearised equation in a class of connections

Let the perturbation be a term of the slices on an end.  Then the linearised equations at two
connections whose difference is bounded and in `L²` differ by a compact operator.

## Main results

* `FurtherProofs.PropertyP.IsNear.deformationOperator_sub_mem_approximable`: the deformation
  operators.
* `FurtherProofs.PropertyP.Perturbation.IsTermOver.sliceDeriv_sub_mem_approximable`: the
  linearised equations.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {A B : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} {τ : M → ℝ}
  {P : Perturbation (I := I) e q} (h : IsNear e A B) (ht : IsTwist e q) (hA : IsConnection I q A)
  (hB : IsConnection I q B) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
  (hm' : MemLp (deformationPotential he B) ∞ (frameVolume e)) (hC : IsEmbedded he q C)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_formBracket_apply_le (a : FormSpace) : ‖formBracket a‖ ≤ 32 * ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b =>
    (norm_formBracket_le a b).trans_eq (mul_assoc _ _ _).symm

include h

include hC in
/-- **The deformation operators of connections which are near each other** differ by a compact
operator. -/
theorem IsNear.deformationOperator_sub_mem_approximable :
    deformationOperator ht hA hm - deformationOperator ht hB hm' ∈
      approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
  have hc : Continuous (toForm (A - B)) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ((hA.sub hB) i).1.continuous)
  have hκ : Continuous fun x => formBracket (toForm (A - B) x) := formBracket.continuous.comp hc
  refine mem_approximable_of_memLp_four hκ (h.memLp_four.of_le_mul (c := 32)
    hκ.aestronglyMeasurable (ae_of_all _ fun x => norm_formBracket_apply_le _)) hC fun J => ?_
  filter_upwards [coeFn_deformationOperator ht hA hm J, coeFn_deformationOperator ht hB hm' J,
    Lp.coeFn_sub (deformationOperator ht hA hm J).1 (deformationOperator ht hB hm' J).1]
    with x h1 h2 h3
  refine h3.trans ?_
  have h4 : (WithLp.toLp 2 fun i => A i x : FormSpace) =
      (WithLp.toLp 2 fun i => B i x) + toForm (A - B) x := by
    ext i : 1
    exact (add_sub_cancel _ _).symm
  have h5 : deformationPotential he A x =
      deformationPotential he B x + formBracket (toForm (A - B) x) := by
    rw [deformationPotential_eq he A, deformationPotential_eq he B, h4, map_add, add_assoc]
  rw [Pi.sub_apply, h1, h2, h5, add_apply]
  abel

/-- **The linearised equations at connections which are near each other** differ by a compact
operator, if the perturbation is a term of the slices far out. -/
theorem Perturbation.IsTermOver.sliceDeriv_sub_mem_approximable (hP : P.IsTermOver τ)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) :
    sliceDeriv P ht hA hm hC hd 0 - sliceDeriv P ht hB hm' hC hd 0 ∈
      approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
  obtain ⟨K, hK⟩ := h.exists_norm_le
  have hβ := hA.sub hB
  refine (Submodule.isClosed_topologicalClosure _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ linearBound P C * (δ : ℝ) < ε := by
    have hL : 0 < (linearBound P C : ℝ) + 1 := by positivity
    refine ⟨⟨ε / (linearBound P C + 1), by positivity⟩, div_pos hε hL, ?_⟩
    show (linearBound P C : ℝ) * (ε / (linearBound P C + 1)) < ε
    rw [mul_div_assoc', div_lt_iff₀ hL]
    nlinarith
  obtain ⟨r, hr⟩ := ((tendsto_eLpNorm_indicator_le hτ.contMDiff.continuous.measurable (by norm_num)
    (by norm_num) h.memLp_four).eventually (gt_mem_nhds (ENNReal.coe_pos.2 hδ))).exists
  set φ : M → ℝ := fun x => stepCutoff r (τ x)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := (contDiff_stepCutoff r).comp_contMDiff hτ.contMDiff
  set w : M → FormSpace := fun x => φ x • toForm (A - B) x
  have hφβ : IsConnection I q (components w) := hβ.fun_smul hφ fun g x => by simp only [φ, hτG]
  obtain ⟨J, hJ⟩ : ∃ J : TwistedJets (twistForm q) imaginaryForms he, IsSmoothJet J w := by
    refine exists_isSmoothJet ht
      (PiLp.contDiff_toLp.comp_contMDiff (contMDiff_pi_space.2 fun i => (hφβ i).1))
      (.intro (hτ.isCompact_le (r + 1)) fun x hx => ?_)
      ⟨fun x i => (hφβ i).2.1 x, fun g x => PiLp.ext fun i => (hφβ i).2.2 g x⟩
    have h1 : φ x = 0 := stepCutoff_eq_zero (not_le.1 hx).le
    simp only [w, h1, zero_smul]
  have hm'' : MemLp (deformationPotential he (B + components w)) ∞ (frameVolume e) := by
    refine memLp_top_of_bound (E := FormSpace →L[ℝ] FormSpace) (continuous_deformationPotential he
      fun i => ((hB.add hJ.isConnection) i).1.continuous).aestronglyMeasurable
      ((eLpNormEssSup (deformationPotential he B) (frameVolume e)).toReal + 32 * K) ?_
    filter_upwards [enorm_ae_le_eLpNormEssSup (deformationPotential he B) (frameVolume e)] with x hx
    have h1 : deformationPotential he (B + components w) x =
        deformationPotential he B x + formBracket (w x) := by
      rw [deformationPotential_eq, deformationPotential_eq he B, add_assoc, ← map_add]
      rfl
    have h2 := norm_add_le (deformationPotential he B x) (formBracket (w x))
    rw [h1]
    refine h2.trans (add_le_add ?_ ((norm_formBracket_apply_le _).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))))
    · have h3 := ENNReal.toReal_mono (eLpNorm_exponent_top (f := deformationPotential he B) ▸
        hm'.2.ne) hx
      rwa [toReal_enorm] at h3
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_stepCutoff_le_one r _)).trans (hK x)
  refine ⟨sliceDeriv P ht (hB.add hJ.isConnection) hm'' hC hd 0 - sliceDeriv P ht hB hm' hC hd 0,
    ?_, ?_⟩
  · exact (sliceDeriv_add_mem_weightedOperators ht hB hm' hC hd hP hτ hτG le_rfl hJ hm'').1
  · rw [dist_sub_right, dist_comm, dist_eq_norm]
    exact (norm_sliceDeriv_sub_le_of_near ht hA (hB.add hJ.isConnection) hm hm'' hC hd
      ((eLpNorm_mono (norm_toForm_truncate_sub_le B A r)).trans hr.le)).trans_lt hδε

end FurtherProofs.PropertyP
