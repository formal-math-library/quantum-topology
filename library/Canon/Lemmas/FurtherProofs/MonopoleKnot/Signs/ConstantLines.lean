/-
Operators over the cylinder with constant terms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedLine

/-!
# Operators over the cylinder with constant terms

The operator over the cylinder with a constant symmetric term is invertible if there is a lower
bound for sections over long pieces of lines on which the terms are nearly constant.  The complex
linear part of a symmetric term is symmetric.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_line_of_forall`: constant lines.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isSymmetric_deformedTerm`: complex linear parts.
-/

open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace
open Set Manifold MeasureTheory Metric UniformSpace WithLp Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- Slow functions of the time. -/
private theorem exists_slow {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ c : ℝ, ∃ ψ : ℝ → ℝ,
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ t, R < |t - c| → ψ t = 0) ∧
      0 < ∫ t, ψ t ^ 2 ∧ ∫ t, deriv ψ t ^ 2 ≤ ε * ∫ t, ψ t ^ 2 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h0 : 0 < ∫ t, f t ^ 2 := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (f.continuous.pow 2)
      (f.hasCompactSupport.comp_left (g := (· ^ 2)) (by simp)) (fun t => sq_nonneg _) (x := 0) ?_
    simp [f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)]
  obtain ⟨s, hs, h1⟩ : ∃ s > 0, ∫ t, deriv f t ^ 2 ≤ s ^ 2 * (ε * ∫ t, f t ^ 2) := by
    set I := ∫ t, deriv f t ^ 2
    set J := ε * ∫ t, f t ^ 2
    have hJ : 0 < J := by positivity
    have hI : 0 ≤ I := integral_nonneg fun t => sq_nonneg _
    refine ⟨I / J + 1, by positivity, ?_⟩
    have h2 : I = I / J * J := by field_simp
    nlinarith [sq_nonneg (I / J), div_nonneg hI hJ.le]
  have hz (c t : ℝ) (ht : 2 * s < |t - c|) : f ((t - c) / s) = 0 := by
    refine f.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hs, le_div_iff₀ hs]
    exact ht.le
  refine ⟨2 * s, fun c => ⟨fun t => f ((t - c) / s),
    f.contDiff.comp ((contDiff_id.sub contDiff_const).div_const s),
    .intro (isCompact_closedBall c (2 * s)) fun t ht => hz c t ?_, hz c, ?_⟩⟩
  · rwa [mem_closedBall, Real.dist_eq, not_le] at ht
  · have h2 (g : ℝ → ℝ) : ∫ t, g ((t - c) / s) = s * ∫ t, g t := by
      rw [integral_sub_right_eq_self (fun t => g (t / s)), Measure.integral_comp_div,
        abs_of_pos hs, smul_eq_mul]
    have h3 (t : ℝ) : deriv (fun t => f ((t - c) / s)) t = deriv f ((t - c) / s) / s := by
      have h4 := (f.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        ((t - c) / s)).hasDerivAt.comp t (((hasDerivAt_id t).sub_const c).div_const s)
      rw [← mul_one_div]
      exact h4.deriv
    simp only [h3, div_pow, integral_div]
    rw [h2 (fun t => f t ^ 2), h2 (fun t => deriv f t ^ 2)]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- A constant operator is bounded below if there is a bound for a slow function of the time. -/
private theorem mul_norm_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A Q : End ℝ S} {β : Completion S →L[ℝ] Completion S} (hβ : ∀ v : S, β v = Q v)
    {b : ℝ → Completion S →L[ℝ] Completion S} {K R c : ℝ} (hK : 0 < K) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (h0 : ∀ t, R < |t - c| → ψ t = 0)
    (hpos : 0 < ∫ t, ψ t ^ 2) (hd : ∫ t, deriv ψ t ^ 2 ≤ 1 / (12 * K ^ 2) * ∫ t, ψ t ^ 2)
    (hb : ∀ t, |t - c| ≤ R → ‖b t - β‖ ≤ 1 / (6 * K)) (v : S)
    (h : ∫ t, ‖ψ t • v‖ ^ 2 ≤ K ^ 2 * ∫ t, ‖((deriv ψ t • v + A (ψ t • v) : S) : Completion S) +
      b t ((ψ t • v : S))‖ ^ 2) : 1 / (3 * K) * ‖v‖ ≤ ‖(A + Q) v‖ := by
  have h1 (t : ℝ) : ‖((deriv ψ t • v + A (ψ t • v) : S) : Completion S) +
      b t ((ψ t • v : S))‖ ^ 2 ≤ 3 * ‖v‖ ^ 2 * deriv ψ t ^ 2 +
        3 * (‖(A + Q) v‖ ^ 2 + (1 / (6 * K)) ^ 2 * ‖v‖ ^ 2) * ψ t ^ 2 := by
    have h2 : ‖(b t - β) ((ψ t • v : S))‖ ≤ |ψ t| * (1 / (6 * K) * ‖v‖) := by
      rcases eq_or_ne (ψ t) 0 with h3 | h3
      · simp [h3, Completion.coe_zero]
      · have h4 := (b t - β).le_of_opNorm_le (hb t (not_lt.1 fun h => h3 (h0 t h)))
          ((ψ t • v : S) : Completion S)
        rw [Completion.norm_coe, norm_smul, Real.norm_eq_abs] at h4
        linarith
    have h3 : ((deriv ψ t • v + A (ψ t • v) : S) : Completion S) + b t ((ψ t • v : S)) =
        ((deriv ψ t • v + ψ t • (A + Q) v : S) : Completion S) + (b t - β) ((ψ t • v : S)) := by
      rw [sub_apply, hβ, LinearMap.add_apply, map_smul, map_smul, smul_add, ← add_assoc,
        Completion.coe_add _ (ψ t • Q v)]
      abel
    have h4 := norm_add_le (deriv ψ t • v) (ψ t • (A + Q) v)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← Completion.norm_coe] at h4
    have h5 := norm_add_le ((deriv ψ t • v + ψ t • (A + Q) v : S) : Completion S)
      ((b t - β) ((ψ t • v : S)))
    rw [← h3] at h5
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (h5.trans (add_le_add h4 h2)) 2
    have h7 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have h8 := h6.trans (h7 _ _ _)
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, mul_pow] at h8
    linarith
  have hsq {f : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) :
      Integrable fun t => f t ^ 2 := by
    have h2 : HasCompactSupport fun t => f t ^ 2 :=
      hfs.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
    exact (hf.pow 2).integrable_of_hasCompactSupport h2
  have hi := hsq hψ.continuous hs
  have hi' := hsq (hψ.continuous_deriv (by simp)) hs.deriv
  have h2 := integral_mono_of_nonneg (.of_forall fun t => sq_nonneg _)
    ((hi'.const_mul _).add (hi.const_mul _)) (.of_forall h1)
  simp only [Pi.add_apply] at h2
  rw [integral_add (hi'.const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul] at h2
  have h3 : ∫ t, ‖ψ t • v‖ ^ 2 = (∫ t, ψ t ^ 2) * ‖v‖ ^ 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_mul_const]
  have h4 := h.trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add
    (mul_le_mul_of_nonneg_left hd (by positivity)) le_rfl)) (sq_nonneg K))
  rw [h3] at h4
  set m := ∫ t, ψ t ^ 2
  set x := ‖(A + Q) v‖
  have h5 : K ^ 2 * (3 * ‖v‖ ^ 2 * (1 / (12 * K ^ 2) * m) +
      3 * (x ^ 2 + (1 / (6 * K)) ^ 2 * ‖v‖ ^ 2) * m) =
        m * (1 / 3 * ‖v‖ ^ 2 + 3 * K ^ 2 * x ^ 2) := by
    field_simp
    ring
  rw [h5] at h4
  have h6 := le_of_mul_le_mul_left h4 hpos
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hx : 0 ≤ x := norm_nonneg _
  have h7 : ‖v‖ ^ 2 ≤ (x * (3 * K)) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg x)]
  exact le_of_sq_le_sq h7 (by positivity)

variable {D : SliceDatum}

private theorem norm_pairLp (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    ‖D.pairLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ((coeFn_pairLp f).mono fun p hp =>
    (congrArg norm hp).trans (slicePair.norm_map _)))

/-- A section over the slice, multiplied by a function of the time. -/
private theorem exists_smul (v : SmoothSection D.pairs) (b : ℝ →ᵇ D.ZeroTerm) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) : ∃ J : D.spinc.pairs.jets,
      (∀ᵐ p ∂D.metric.cylinder.volume, ψ p.1 = 0 → D.spinc.pairs.jetValue J p = 0) ∧
      ‖D.spinc.pairs.jetValue J‖ ^ 2 = ∫ t, ‖ψ t • v‖ ^ 2 ∧
      ‖D.line b J‖ ^ 2 = ∫ t, ‖((deriv ψ t • v +
        D.isParallelSymbol_slicePairSymbol.operator (ψ t • v) : SmoothSection D.pairs) :
          Completion (SmoothSection D.pairs)) + b t ((ψ t • v : SmoothSection D.pairs))‖ ^ 2 := by
  have hu : D.pairs.cylinder.IsSmooth fun p => ψ p.1 • v p.2 :=
    v.isSmooth.comp_snd.smul (hψ.contMDiff.comp contMDiff_fst)
  have hus : HasCompactSupport fun p : ℝ × D.Slice => ψ p.1 • v p.2 :=
    .intro (hs.isCompact.prod isCompact_univ) fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (f := ψ) fun h => hp ⟨h, mem_univ _⟩, zero_smul]
  obtain ⟨J, hJ⟩ := hu.exists_isJet hus
  have h1 (t : ℝ) : hJ.isSmooth.path t = ψ t • v := DFunLike.ext _ _ fun y => rfl
  have h2 (t : ℝ) : hJ.isSmooth.cylinder_deriv_zero.path t = deriv ψ t • v := by
    refine (hJ.isSmooth.hasDerivAt_path t).unique ?_
    rw [funext h1]
    exact ((hψ.differentiable (by simp) t).hasDerivAt).smul_const v
  have h3 := PropertyP.norm_sq_eq_integral
    (D.isParallelSymbol_slicePairSymbol.coeFn_sliceEquiv_evolution inner_slicePairSymbol
      slicePairSymbol_slicePairSymbol hJ (B := b))
  have h4 := PropertyP.norm_sq_eq_integral (hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq)
  have h5 : D.pairs.cylinder.jetValue J =
      D.pairLp (D.spinc.pairs.jetValue (D.pairJets.symm J)) := by
    rw [← jetValue_pairJets, D.pairJets.apply_symm_apply]
  have h6 : D.pairs.evolution slicePairSymbol b J = D.pairLp (D.line b (D.pairJets.symm J)) := by
    rw [← evolution_pairJets, D.pairJets.apply_symm_apply]
  rw [D.pairs.sliceEquiv.norm_map] at h3 h4
  refine ⟨D.pairJets.symm J, ?_, ?_, ?_⟩
  · filter_upwards [coeFn_pairLp (D.spinc.pairs.jetValue (D.pairJets.symm J)), hJ.fst_ae_eq]
      with p h7 h8 h9
    rw [← h5] at h7
    exact slicePair.map_eq_zero_iff.1 (h7.symm.trans (h8.trans (by rw [h9, zero_smul])))
  · rw [← norm_pairLp, ← h5]
    refine h4.trans ?_
    simp only [h1, Completion.norm_coe]
  · rw [← norm_pairLp, ← h6, h3]
    simp only [h1, h2]

/-- **Constant lines are invertible** if there are bounds for long parts of lines. -/
theorem isInvertible_line_of_forall {β : D.ZeroTerm} {Q : Module.End ℝ (SmoothSection D.pairs)}
    (hQ : Q.IsSymmetric) (hβ : ∀ v : SmoothSection D.pairs, β v = Q v) {K : ℝ}
    (h : ∀ R η : ℝ, 0 < η → ∃ (b : ℝ →ᵇ D.ZeroTerm) (c : ℝ),
      (∀ t, |t - c| ≤ R → ‖b t - β‖ ≤ η) ∧ ∀ J : D.spinc.pairs.jets,
        (∀ᵐ p ∂D.metric.cylinder.volume, R < |p.1 - c| → D.spinc.pairs.jetValue J p = 0) →
          ‖D.spinc.pairs.jetValue J‖ ≤ K * ‖D.line b J‖) :
    (D.line (.const ℝ β)).IsInvertible := by
  set A := D.isParallelSymbol_slicePairSymbol.operator
  have hA : A.IsSymmetric :=
    D.isParallelSymbol_slicePairSymbol.isSymmetric_operator inner_slicePairSymbol
  have hK : 0 < |K| + 1 := by positivity
  have h1 (v : SmoothSection D.pairs) : 1 / (3 * (|K| + 1)) * ‖v‖ ≤ ‖(A + Q) v‖ := by
    obtain ⟨R, hR⟩ := exists_slow (ε := 1 / (12 * (|K| + 1) ^ 2)) (by positivity)
    obtain ⟨b, c, hb, hJ⟩ := h R (1 / (6 * (|K| + 1))) (by positivity)
    obtain ⟨ψ, hψ, hs, h0, hpos, hd⟩ := hR c
    obtain ⟨J, hJ0, hJ1, hJ2⟩ := exists_smul v b hψ hs
    refine mul_norm_le hβ hK hψ hs h0 hpos hd hb v ?_
    rw [← hJ1, ← hJ2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hJ J (hJ0.mono fun p hp ht => hp (h0 _ ht))).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) (norm_nonneg _))) 2
  exact (isInvertible_line_iff _).2 (D.isParallelSymbol_slicePairSymbol.isInvertible_evolution
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol (by positivity)
      (isHyperbolic_of_isSymmetric hβ hQ
        ((isNormalPair_of_isSymmetric (hA.add hQ) h1).isPathBounded (by positivity))))

/-- The complex linear part of a symmetric operator is symmetric. -/
private theorem exists_isSymmetric {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A Q P : End ℝ S} (hA : A.IsSymmetric) (hQ : Q.IsSymmetric) (hP : P.IsSymmetric)
    {J : S ≃ₗᵢ[ℝ] S} (hJ : ∀ v, J (J v) = -v) (δ : ℝ) : ∃ Q' : End ℝ S, Q'.IsSymmetric ∧
      ∀ v, Q' v = (1 / 2 : ℝ) • (Q v + A v - J (Q (J v) + A (J v))) - A v - δ • P v := by
  have h1 (v w : S) : ⟪J v, w⟫ = -⟪v, J w⟫ := by
    rw [← J.inner_map_map, hJ, inner_neg_left]
  have h2 : LinearMap.IsSymmetric (J.toLinearEquiv.toLinearMap * (Q + A) *
      J.toLinearEquiv.toLinearMap) := fun v w => by
    show ⟪J ((Q + A) (J v)), w⟫ = ⟪v, J ((Q + A) (J w))⟫
    rw [h1, hQ.add hA, h1, neg_neg]
  exact ⟨(1 / 2 : ℝ) • (Q + A - J.toLinearEquiv.toLinearMap * (Q + A) *
    J.toLinearEquiv.toLinearMap) - A - δ • P, ((((hQ.add hA).sub h2).smul (conj_trivial _)).sub
      hA).sub (hP.smul (conj_trivial _)), fun v => rfl⟩

/-- The complex linear part of a symmetric term is symmetric. -/
theorem exists_isSymmetric_deformedTerm
    {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
      WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
    (hG : IsComplexField D.pairs slicePairSymbol (structureOf G)) (δ : ℝ) {β : D.ZeroTerm}
    {Q : Module.End ℝ (SmoothSection D.pairs)} (hQ : Q.IsSymmetric)
    (hβ : ∀ v : SmoothSection D.pairs, β v = Q v) :
    ∃ Q' : Module.End ℝ (SmoothSection D.pairs), Q'.IsSymmetric ∧
      ∀ v : SmoothSection D.pairs, deformedTerm hG δ β v = Q' v := by
  choose P hP hP' using exists_spinorTerm_coe (D := D)
  let P' : Module.End ℝ (SmoothSection D.pairs) :=
    { toFun := P
      map_add' v w := DFunLike.ext _ _ fun y => by
        show P (v + w) y = P v y + P w y
        rw [hP', hP', hP']
        exact ofLp_injective 2 (Prod.ext (add_zero 0).symm rfl)
      map_smul' c v := DFunLike.ext _ _ fun y => by
        show P (c • v) y = c • P v y
        rw [hP', hP']
        exact ofLp_injective 2 (Prod.ext (smul_zero c).symm rfl) }
  have h1 : P'.IsSymmetric := fun v w => by
    rw [SmoothSection.inner_def, SmoothSection.inner_def]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show ⟪P v y, w y⟫ = ⟪v y, P w y⟫
    rw [hP', hP', WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp
  obtain ⟨Q', hQ', h2⟩ := exists_isSymmetric
    (D.isParallelSymbol_slicePairSymbol.isSymmetric_operator inner_slicePairSymbol) hQ h1
      hG.sections_sections δ
  refine ⟨Q', hQ', fun v => ?_⟩
  have h3 : ∃ b₀, hG.IsLinearTerm D.isParallelSymbol_slicePairSymbol b₀ ∧
      deformedTerm hG δ β v = hG.linearPart b₀ β v - δ • D.spinorTerm v :=
    ⟨_, Exists.choose_spec _, rfl⟩
  obtain ⟨b₀, hb₀, h4⟩ := h3
  rw [h4, eq_sub_of_add_eq (hG.linearPart_add_operator hb₀ β v), hP, hβ, hβ, h2]
  simp only [← Completion.coe_add, hG.term_coe, ← Completion.coe_sub, ← Completion.coe_smul]
  rfl

end FurtherProofs.MonopoleKnot.SliceDatum
