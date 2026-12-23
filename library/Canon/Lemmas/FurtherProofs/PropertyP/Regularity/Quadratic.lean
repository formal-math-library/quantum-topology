/-
Solutions of class `L²_1` of quadratic systems of Dirac type in dimension four are smooth.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Gain
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SmallField

/-!
# Smoothness of solutions of quadratic systems

A solution of class `L²_1` of a quadratic system of Dirac type on a framed four-manifold is smooth,
if the right side is as regular as the solution.  The solution is moved by a smooth function which
is close to it in `L²_1`; the difference is small in `L⁴`, so that its derivatives are again of
class `L²_1`, and so on.

## Main results

* `FurtherProofs.PropertyP.exists_memFrameL2Sobolev_one`: weak solutions with a small potential.
* `FurtherProofs.PropertyP.exists_contMDiff_of_quadratic`: smoothness.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {τ : M → ℝ} (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ)
  {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {S : ℝ≥0}
  (hV : ∀ J : ↥(frameSobolevJets V he),
    eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ)
  (hW : ∀ J : ↥(frameSobolevJets W he),
    eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ)

omit [DecidableEq ι] [T2Space M] [SigmaCompactSpace M] in
/-- The value and the derivatives of a jet. -/
private theorem memLp_jet (J : ↥(frameSobolevJets V he)) :
    MemLp (fun x => (J.1 x).1) 2 (frameVolume e) ∧
      ∀ i, MemLp (fun x => (J.1 x).2 i) 2 (frameVolume e) :=
  ⟨(ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp J.1), fun i =>
    ((ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V).comp
      (ContinuousLinearMap.snd ℝ V (ι → V))).comp_memLp' (Lp.memLp J.1)⟩

include hτ hγ hN hV hW

/-- **Weak solutions of linear systems** whose potential depends on a function that is small in
`L⁴`. -/
theorem exists_memFrameL2Sobolev_one (B : V →L[ℝ] V →L[ℝ] W) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : M → V, AEStronglyMeasurable v (frameVolume e) →
      eLpNorm v 4 (frameVolume e) ≤ ε → ∀ (f : M → V) (k : M → W), MemLp f 2 (frameVolume e) →
        MemLp k 2 (frameVolume e) → IsWeakSolution he γ f (fun x => k x - B (v x) (f x)) →
          MemFrameL2Sobolev he 1 f := by
  obtain ⟨ε, hε, hreg⟩ := exists_jet_of_smallField hτ hγ hN hV hW
  refine ⟨ε / (‖B‖₊ + 1), by positivity, fun v hv hvε f k hf hk hfk => ?_⟩
  have h1 : eLpNorm (fun x => B (v x)) 4 (frameVolume e) ≤ ε := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ‖B‖₊) (ae_of_all _ fun x =>
      NNReal.coe_le_coe.1 (B.le_opNorm (v x))) 4).trans ?_
    refine (mul_le_mul_right hvε _).trans ?_
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_div_left_comm]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ le_self_add (by positivity))
  obtain ⟨F, hF, -⟩ := hreg _ ⟨B.continuous.comp_aestronglyMeasurable hv,
    h1.trans_lt ENNReal.coe_lt_top⟩ h1 f k hf hk hfk
  exact ⟨hf, fun i x => (F.1 x).2 i, fun i =>
    ⟨(F.2 i).congr hF (ae_eq_refl _), (memLp_jet F).2 i⟩⟩

/-- **Smoothness.**  A jet of class `L²_1` which solves `∑ k, γ k (e k v) + Z v + q v v = κ` is that
of a smooth function, if `κ` is as regular as its value. -/
theorem exists_contMDiff_of_quadratic (hE : finrank ℝ E = 4) {Z : M → V →L[ℝ] W}
    (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z) (q : V →L[ℝ] V →L[ℝ] W) (J : ↥(frameSobolevJets V he))
    {κ : M → W} (hκ : ∀ k, MemLocFrameL2Sobolev he (k + 1) (fun x => (J.1 x).1) →
      MemLocFrameL2Sobolev he (k + 1) κ)
    (heq : ∀ᵐ x ∂frameVolume e, ∑ k, γ k ((J.1 x).2 k) + Z x (J.1 x).1 + q (J.1 x).1 (J.1 x).1 =
      κ x) :
    ∃ w : M → V, ContMDiff I 𝓘(ℝ, V) ∞ w ∧ (fun x => (J.1 x).1) =ᵐ[frameVolume e] w := by
  obtain ⟨ε, hε, hreg⟩ := exists_memFrameL2Sobolev_one hτ hγ hN hV hW (q + q.flip)
  -- a smooth function close to the solution
  set s : Set ↥(frameSobolevJets V he) := {J₀ | ∃ w : M → V, ContMDiff I 𝓘(ℝ, V) ∞ w ∧
    ∀ᵐ x ∂frameVolume e, J₀.1 x = (w x, fun i => frameDeriv e i w x)}
  have hcl : J ∈ closure s := hτ.induction_on_smooth (P := fun J => J ∈ closure s) isClosed_closure
    (fun J₀ w hw _ h => subset_closure ⟨w, hw, h⟩) J
  obtain ⟨J₀, ⟨w, hw, hJ₀⟩, hJJ₀⟩ :=
    Metric.mem_closure_iff.1 hcl (ε / (S + 1)) (by positivity)
  set K := J - J₀
  have hK : ∀ᵐ x ∂frameVolume e, J.1 x = K.1 x + (w x, fun i => frameDeriv e i w x) := by
    filter_upwards [hJ₀, Lp.coeFn_sub J.1 J₀.1] with x h1 h2
    rw [← h1]
    exact sub_eq_iff_eq_add.1 h2.symm
  have hv := memLp_jet K
  have hv4 : eLpNorm (fun x => (K.1 x).1) 4 (frameVolume e) ≤ ε := by
    refine (hV K).trans ?_
    rw [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    have h1 : ‖K‖ < ε / (S + 1) := by rwa [← dist_eq_norm]
    rw [lt_div_iff₀ (by positivity)] at h1
    push_cast
    nlinarith [norm_nonneg K]
  have hdw := fun k => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hw
  have hg : ContMDiff I 𝓘(ℝ, W) ∞ fun x =>
      ∑ k, γ k (frameDeriv e k w x) + Z x (w x) + q (w x) (w x) :=
    ((ContMDiff.sum fun k _ => (γ k).contDiff.comp_contMDiff (hdw k)).add
      (hZ.clm_apply hw)).add (contMDiff_bilin q hw hw)
  have hall := memLocFrameL2Sobolev_of_quadratic (γ := γ) (v := fun x => (K.1 x).1)
    (v' := fun i x => (K.1 x).2 i) (Z := fun x => Z x + (q + q.flip) (w x)) (B := q + q.flip)
    (q := q) (κ := fun x => κ x - (∑ k, γ k (frameDeriv e k w x) + Z x (w x) + q (w x) (w x))) hE
    (hZ.add ((q + q.flip).contDiff.comp_contMDiff hw))
    (memLocFrameL2Sobolev_one_of_forall (hreg _ hv.1.1 hv4) fun θ hθ hθc =>
      memLp_smul_of_restrict (fun L _ => hv.1.restrict L) hθ.continuous hθc) (fun _ _ => rfl)
    ⟨fun L _ => hv.1.restrict L, fun i L _ => (hv.2 i).restrict L, K.2⟩ (fun k hk => ?_) ?_
  · obtain ⟨v₀, hv₀, hvv₀⟩ := exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev he
      fun k => (hall k).of_succ
    refine ⟨v₀ + w, hv₀.add hw, ?_⟩
    filter_upwards [hK, hvv₀] with x h1 h2
    rw [h1, Pi.add_apply, ← h2]
    rfl
  · refine (hκ k ((hk.add (memLocFrameL2Sobolev_of_contMDiff he _ hw)).congr_ae ?_)).sub
      (memLocFrameL2Sobolev_of_contMDiff he _ hg)
    filter_upwards [hK] with x hx
    rw [hx]
    rfl
  · filter_upwards [hK, heq] with x h1 h2
    rw [← h2, h1]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib, add_apply,
      ContinuousLinearMap.flip_apply]
    abel

end FurtherProofs.PropertyP
