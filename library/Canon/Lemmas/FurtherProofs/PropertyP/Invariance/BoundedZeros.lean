/-
Zeros of the equation with time are smooth, and bounded on manifolds whose ends have translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.FarOut

/-!
# Smooth and bounded zeros

The zeros of the equation near a solution of a path are smooth.  If the ends of the manifold have
translations, then they are bounded: on the ends they solve an elliptic equation with a quadratic
term, and they lie in `L⁴`.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.exists_isSmoothJet_of_equation_eq_zero`: they are smooth.
* `FurtherProofs.PropertyP.SolutionSpace.sliceEquation_eq_zero`: smooth zeros.
* `FurtherProofs.PropertyP.SolutionSpace.exists_norm_le_of_equation_eq_zero`: they are bounded.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP.SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  (z : SolutionSpace he P A₀)
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {C : ℝ≥0}
  (ht : IsTwist e q) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  {s : Λ} {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}
  (hw : IsSmoothJet J w) (h : z.equation hP hN hA₀ ht hC hd (s, J) = 0)

include h in
/-- **Zeros of the equation with time are smooth.** -/
theorem exists_isSmoothJet_of_equation_eq_zero (hE : finrank ℝ E = 4) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) {S : ℝ≥0} (hS : IsSobolevPiece I e univ S) :
    ∃ w, IsSmoothJet J w := by
  have hA := z.isSolution.isConnection
  set b : κ → ℝ := fun m => -(c m (z.time + s) - c m z.time)
  obtain ⟨N, hN'⟩ := id hN
  have h1 : sliceMap (P (z.time + s)) ht hA (z.memLp_deformationPotential hN hA₀) hC hd J =
      ∑ m, b m • perturbationForm hA (hP.support_ne_top m) := by
    simp only [b, neg_smul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left ((pathMap_eq hP ht hA hC hd _ z.time (s, J)).symm.trans h)
  refine exists_isSmoothJet_of_sliceMap (P := P (z.time + s)) ht hA
    (z.memLp_deformationPotential hN hA₀) hC hd hE hτ hN' (hτ.eLpNorm_four_le hS)
    (h := selfDualForm (∑ m, b m • (Q m).toFun z.form)) ?_ ?_
  · refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 (Fin.cases contMDiff_const fun i => ?_))
    simp only [Fin.cons_succ, Finset.sum_apply, Pi.smul_apply]
    exact ContMDiff.sum fun m _ => (contDiff_const_smul (b m)).comp_contMDiff ((Q m).contMDiff i hA)
  · rw [h1]
    filter_upwards [coeFn_sum_smul b fun m => perturbationForm hA (hP.support_ne_top m),
      ae_all_iff.2 fun m => (memLp_perturbation hA (hP.support_ne_top m)).coeFn_toLp] with x h2 h3
    rw [h2, selfDualForm_sum_smul]
    exact Finset.sum_congr rfl fun m _ => congrArg (b m • ·) (h3 m)

include hw h

/-- **Smooth zeros of the equation with time** solve the equation everywhere. -/
theorem sliceEquation_eq_zero : sliceEquation he (P (z.time + s)) z.form w = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have hA := z.isSolution.isConnection
  refine ((continuous_sliceEquation _ hA hw.isConnection).ae_eq_iff_eq (frameVolume e)
    continuous_zero).1 ?_
  refine (coeFn_pathMap hP ht hA hC hd (z.memLp_deformationPotential hN hA₀)
    z.isSolution.selfDualCurvature_add s hw).symm.trans ?_
  rw [show pathMap hP ht hA hC hd (z.memLp_deformationPotential hN hA₀) z.time (s, J) = 0 from h]
  exact Lp.coeFn_zero _ _ _

/-- **Smooth zeros of the equation with time are bounded** on manifolds whose ends have
translations. -/
theorem exists_norm_le_of_equation_eq_zero {τ : M → ℝ} (hτ : HasTranslations e τ)
    (hτc : Continuous τ) (hc : ∀ r, IsCompact {x | τ x ≤ r}) : ∃ K, ∀ x, ‖w x‖ ≤ K := by
  have hA := z.isSolution.isConnection
  have h0 := z.sliceEquation_eq_zero hP hN hA₀ ht hC hd hw h
  obtain ⟨N, hN⟩ := hN
  obtain ⟨K, hK⟩ := z.exists_norm_form_le hA₀
  exact hτ.exists_norm_le_of_sliceEquation hτc hc hA (R := 0)
    (fun x _ => norm_deformationPotential_le (hN x) fun i => hK i x)
    (fun x _ => (P z.time).norm_selfDualCurvature_le hA fun i =>
      z.isSolution.selfDualCurvature_add i x) hw.contMDiff hw.isConnection
    ⟨hw.contMDiff.continuous.aestronglyMeasurable, (hw.eLpNorm_le hC).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩ fun x _ => congrFun h0 x

end FurtherProofs.PropertyP.SolutionSpace
