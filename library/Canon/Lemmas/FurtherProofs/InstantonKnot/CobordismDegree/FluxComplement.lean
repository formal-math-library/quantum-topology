/-
Locally constant functions from the fluxes of slowly growing forms through cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.AdjointForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.FunctionEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.LocallyConstant
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.SlowSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndFunctions

/-!
# The fluxes of slowly growing solutions

On a four-manifold with cylindrical ends with connected slices let `s k` be numbers, one for each
end, for which the sum of the products with the fluxes is zero for all slowly growing solutions of
`(d*, d⁺) a = 0`.  Then there is a locally constant function with the value `s k` on the end `k`.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_mem_locallyConstant`: the function.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.IsEndSystem

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {κ : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J}

/-- **Smooth functions with given values** far out on the ends. -/
private theorem exists_map_eq_of_le (h : IsEndSystem τ Φ) (s : κ → ℝ) : ∃ χ : M → ℝ,
    ContMDiff I 𝓘(ℝ) ∞ χ ∧ ∀ k (p : ℝ × (Φ k).Slice), 2 ≤ (Φ k).sign * p.1 →
      χ ((Φ k).map p) = s k := by
  obtain ⟨v, hv⟩ := h.exists_map_eq_apply fun k _ => s k
  refine ⟨fun x => Real.smoothTransition (τ x - 1) * v x, fun x => ?_, fun k p hp => ?_⟩
  · rcases lt_or_ge (τ x) 1 with hx | hx
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (le_of_lt hy)), zero_mul]
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (one_pos.trans_le hx)
      refine ((Real.smoothTransition.contDiff.contMDiff.comp (h.contMDiff.sub
        (contMDiff_const (c := (1 : ℝ))))).contMDiffAt.mul
          (contMDiffAt_const (c := s k))).congr_of_eventuallyEq ?_
      filter_upwards [(Φ k).map.open_target.mem_nhds ((Φ k).map.map_source hp)] with y hy
      have h1 := hv k _ ((Φ k).map.map_target hy)
      rw [(Φ k).map.right_inv hy] at h1
      rw [h1]
      rfl
  · have hp' := ((Φ k).mem_source_map p).2 (two_pos.trans_le hp)
    show Real.smoothTransition (τ ((Φ k).map p) - 1) * v ((Φ k).map p) = s k
    rw [hv k p hp', h.apply_map k p hp', Real.smoothTransition.one_of_one_le (by linarith), one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [Fintype κ]

/-- **Numbers on the ends** which are orthogonal to the fluxes of all slowly growing solutions are
the values of a locally constant function. -/
theorem exists_mem_locallyConstant (h : IsEndSystem τ Φ) (hc : ∀ k, ConnectedSpace (Φ k).Slice)
    {δ : ℝ} (hδ : 0 < δ) (hA : HasAlternative T τ δ) {s : κ → ℝ}
    (hs : ∀ a ∈ slowForms T τ δ, ∑ k, s k * ((Φ k).sign *
      ∫ y, a ((Φ k).map ((Φ k).sign, y)) 0 ∂(Φ k).frame.volume) = 0) :
    ∃ q ∈ T.locallyConstant, ∀ k, ∀ p ∈ (Φ k).map.source, q ((Φ k).map p) = s k := by
  obtain ⟨δ₁, hδ₁, h2⟩ := h.exists_gradient_eq_zero_of_flux hc
  obtain ⟨χ, hχ, hχs⟩ := h.exists_map_eq_of_le s
  have hχ' : (trivial T ℝ).IsSmooth χ := isSmooth_trivial.2 hχ
  have hg : (trivial T ℝ).forms.IsSmooth ((trivial T ℝ).gradient χ) := isSmooth_gradient hχ'
  have hg0 (x : M) (hx : 2 < τ x) : (trivial T ℝ).gradient χ x = 0 := by
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (two_pos.trans hx)
    have h3 : χ =ᶠ[𝓝 ((Φ k).map p)] fun _ => s k := by
      filter_upwards [(Φ k).map.open_target.mem_nhds ((Φ k).map.map_source hp),
        (isOpen_lt continuous_const h.contMDiff.continuous).mem_nhds hx] with y hy hy'
      have h3 := (Φ k).map.map_target hy
      have h4 := (h.apply_map k _ h3).symm
      rw [(Φ k).map.right_inv hy] at h4
      rw [← (Φ k).map.right_inv hy]
      exact hχs k _ ((le_of_lt hy').trans_eq h4.symm)
    ext i
    rw [gradient_apply, deriv_trivial, frameDeriv, h3.mfderiv_eq]
    exact frameDeriv_fun_const T.frame i (s k) _
  have hgc : HasCompactSupport ((trivial T ℝ).gradient χ) :=
    HasCompactSupport.intro (h.isCompact_le 2) fun x hx => hg0 x (not_le.1 hx)
  have hds : ContMDiff I 𝓘(ℝ) ∞ (decay τ (-δ)) :=
    Real.contDiff_exp.comp_contMDiff (h.isExponent_lateTime.const_mul (- -δ)).contMDiff
  have hgd : MemLp (fun x => decay τ (-δ) x • (trivial T ℝ).gradient χ x) 2 T.volume :=
    (hg.smul hds).memLp 2 (HasCompactSupport.intro (h.isCompact_le 2) fun x hx => by
      rw [hg0 x (not_le.1 hx), smul_zero])
  obtain ⟨b, hb, hbw, hb1, hb2⟩ := hA.exists_value _ hg hgd fun a ha' => by
    have ha := mem_slowForms_iff.1 ha'
    have hd (x : M) : (trivial T ℝ).divergence a x = 0 := by
      rw [← sum_valueSymbol_deriv_zero, ha.2.1]
      rfl
    have hd' (x : M) : (trivial T ℝ).divergence (fun x => χ x • a x) x =
        ⟪(trivial T ℝ).gradient χ x, a x⟫ := by
      rw [divergence_smul _ (hχ.mdifferentiableAt (by simp)) (ha.1.isDiffAt x), hd, smul_zero,
        zero_add, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gradient_apply, deriv_trivial]
      exact mul_comm _ _
    choose c hc using h.exists_flux ha.1 hd
    have h3 := h.sum_flux_eq_integral_divergence (a := fun x => χ x • a x) (ha.1.smul hχ) (R := 2)
      (fun x hx => by rw [hd', hg0 x hx, inner_zero_left]) (c := fun k => s k * c k)
      fun k t ht => by
        have h4 (y : (Φ k).Slice) := hχs k (t, y) (le_of_lt ((le_max_right _ _).trans_lt ht))
        simp only [h4, PiLp.smul_apply, smul_eq_mul, integral_const_mul]
        rw [hc k t ((le_max_left _ _).trans_lt ht)]
    simp only [hd'] at h3
    rw [← h3, ← hs a ha']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc k _ ((Φ k).sign_mul_self.symm ▸ one_pos)]
    ring
  have hf : ContMDiff I 𝓘(ℝ) ∞ fun x => b x 0 :=
    isSmooth_trivial.1 ((trivial T ℝ).isParallel_values_proj.isSmooth hb)
  have hf' : (trivial T ℝ).IsSmooth fun x => b x 0 := isSmooth_trivial.2 hf
  have hw {u : M → ℝ} (hu : StronglyMeasurable u)
      (hL : MemLp (fun x => decay τ (-δ) x * u x) 2 T.volume) : MemLp u 2 T.volume := by
    refine hL.of_le hu.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, decay, neg_neg, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hδ.le
      (neg_le_iff_add_nonneg.1 ?_)))
    exact (lateTime_of_nonpos (min_le_right _ 0)).ge.trans (monotone_lateTime (min_le_left _ 0))
  have hg2 : MemLp ((trivial T ℝ).gradient fun x => b x 0) 2 T.volume :=
    MemLp.of_eval_piLp fun i => hw (hf'.stronglyMeasurable_deriv i)
      (((hb2.eval_piLp i).eval_piLp 0).ae_eq (ae_of_all _ fun x => congrArg (_ * ·)
        ((trivial T ℝ).isParallel_values_proj.deriv (hb.isDiffAt x) i).symm))
  have hq1 : (trivial T ℝ).gradient (fun x => χ x - b x 0) = fun x =>
      (trivial T ℝ).gradient χ x - (trivial T ℝ).gradient (fun x => b x 0) x := funext fun x => by
    ext i
    exact deriv_sub (hχ'.isDiffAt x) (hf'.isDiffAt x)
  have hq0 : (trivial T ℝ).gradient (fun x => χ x - b x 0) = 0 := by
    refine h2 0 le_rfl hδ₁ _ (hχ.sub hf) (funext fun x => ?_) (fun k t ht => ?_) ?_
    · have h3 := congrFun (divergence_eq_of_sum_adjoint hb hbw hg) x
      rw [hq1, Pi.zero_apply, ← sub_eq_zero.2 h3]
      simp only [divergence, deriv_sub (hg.isDiffAt x) ((isSmooth_gradient hf').isDiffAt x)]
      exact Finset.sum_sub_distrib _ _
    · rw [hq1]
      exact h.integral_sub_gradient_eq_zero hb hbw ht
    · refine ((hg.memLp 2 hgc).sub hg2).ae_eq (ae_of_all _ fun x => ?_)
      simp only [decay, neg_zero, zero_mul, Real.exp_zero, one_smul, hq1]
      rfl
  have hqc := (⟨hχ.sub hf, hq0⟩ : (fun x => χ x - b x 0) ∈ T.locallyConstant)
  refine ⟨_, hqc, fun k p hp => ?_⟩
  have hs : IsPreconnected (Φ k).map.source := by
    have : (Φ k).map.source = {t | 0 < (Φ k).sign * t} ×ˢ univ := by
      ext p
      simp [(Φ k).mem_source_map]
    rw [this]
    have := hc k
    exact (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (Φ k).sign) 0).isPreconnected.prod
      isPreconnected_univ
  have h3 (p' : ℝ × (Φ k).Slice) (hp' : 2 < (Φ k).sign * p'.1) :
      b ((Φ k).map p') 0 = s k - (χ ((Φ k).map p) - b ((Φ k).map p) 0) := by
    have h4 := mem_locallyConstant_iff.1 hqc ((Φ k).map p) ((Φ k).map p')
      ((hs.image _ (Φ k).map.continuousOn).subset_connectedComponent (mem_image_of_mem _ hp)
        (mem_image_of_mem _ (((Φ k).mem_source_map _).2 (two_pos.trans hp'))))
    simp only at h4
    rw [← h4, hχs k p' hp'.le, sub_sub_cancel]
  have := hc k
  exact (sub_eq_zero.1 (MetricFrame.End.eq_zero_of_memLp
    (hw hf'.stronglyMeasurable (hb1.eval_piLp 0)) h3)).symm

end FurtherProofs.InstantonKnot.IsEndSystem
