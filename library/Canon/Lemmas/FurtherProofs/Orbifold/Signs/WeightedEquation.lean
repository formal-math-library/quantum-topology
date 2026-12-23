/-
The linearised equation over a four-orbifold with ends with a small weight.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.ExponentialFactor
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.DiracOver

/-!
# The linearised equation with a small weight

Over a four-orbifold with cylindrical ends the linearised equation of anti-self-duality at a
connection with non-degenerate limits does not change its index with a small exponential weight in
the time, and it is onto if and only if it is so without a weight, since its solutions decay
exponentially.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.eventually_exists_isJet`: decaying forms with a
  small weight.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.eventually_withWeight`: **small weights.**
-/

open scoped NNReal Quaternion Topology
open Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart imaginarySymbol
  norm_imaginaryPart_le toForm_imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- Small multiples of another operator change neither the index nor surjectivity. -/
private theorem eventually_sub_smul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {L : X →L[ℝ] Y}
    (hL : L.IsFredholm) (K : X →L[ℝ] Y) : ∀ᶠ δ : ℝ in 𝓝 0, ((L - δ • K).IsFredholm ∧
      (L - δ • K).toLinearMap.index = L.toLinearMap.index) ∧
      (Function.Surjective L → Function.Surjective (L - δ • K)) := by
  have h : Tendsto (fun δ : ℝ => L - δ • K) (𝓝 0) (𝓝 L) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp)
  exact (h.eventually (FloerAnalysis.eventually_isFredholm_index_eq hL)).and
    (eventually_imp_distrib_left.2 fun h1 => h.eventually
      (FloerAnalysis.eventually_surjective_of_closedComplemented h1 hL.closedComplemented_ker))

omit [I.Boundaryless] [T2Space M] in
/-- The weights which are multiples of one function. -/
private theorem withWeight_const_mul {τ : M → ℝ} (hτ : T.IsExponent τ) (δ : ℝ)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    F.withWeight (hτ.const_mul δ) L =
      L - δ • T.weightTerm imaginarySymbol hτ ∘L F.imaginaryForms.jetValue := by
  refine congrArg (L - ·) (ContinuousLinearMap.ext fun K => Lp.ext ?_)
  filter_upwards [T.coeFn_weightTerm imaginarySymbol (hτ.const_mul δ) (F.imaginaryForms.jetValue K),
    T.coeFn_weightTerm imaginarySymbol hτ (F.imaginaryForms.jetValue K),
    Lp.coeFn_smul δ (T.weightTerm imaginarySymbol hτ (F.imaginaryForms.jetValue K))] with x e1 e2 e3
  refine e1.trans (Eq.trans ?_ e3.symm)
  simp only [Pi.smul_apply, e2, Finset.smul_sum, hτ.frameDeriv_const_mul, mul_smul]

omit [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The time on the ends is bounded by the time of the end system. -/
private theorem exists_abs_le {τ : M → ℝ} {c : κ → ℝ} (hτ : W.IsClock τ c) :
    ∃ D, ∀ x, |τ x| ≤ W.time x + D := by
  obtain ⟨D, hD⟩ := (W.isEndSystem.isCompact_le 0).exists_bound_of_continuousOn
    (hτ.contMDiff.continuous.abs.sub W.isEndSystem.contMDiff.continuous).continuousOn
  obtain ⟨D', hD'⟩ := (Set.finite_range fun k => |c k|).bddAbove
  refine ⟨max D D', fun x => sub_le_iff_le_add'.1 ?_⟩
  rcases le_or_gt (W.time x) 0 with hx | hx
  · exact (le_abs_self _).trans ((hD x hx).trans (le_max_left _ _))
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have h1 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
    have h2 : |ε k| = 1 := (W.toEnd k).toEnd.abs_sign
    have h3 : 0 < ε k * p.1 := h1 ▸ hx
    have h4 : |p.1| = ε k * p.1 := by rw [← abs_of_pos h3, abs_mul, h2, one_mul]
    refine le_trans ?_ ((hD' ⟨k, rfl⟩).trans (le_max_right _ _))
    refine sub_le_iff_le_add'.2 (((congrArg abs (hτ.apply_map k p h3)).trans_le
      (abs_add_le _ _)).trans_eq ?_)
    rw [h4, ← h1]
    rfl

/-- **Forms which decay exponentially with their first derivatives**, with a small exponential
weight. -/
theorem eventually_exists_isJet {τ : M → ℝ} {c : κ → ℝ} (hτ : W.IsClock τ c) {w : M → FormSpace}
    (hw : F.IsConnection w) {r : ℝ} (hr : 0 < r) {C : ℝ≥0}
    (hC : ∀ x, F.forms.orderSize 1 w x ≤ C * ENNReal.ofReal (Real.exp (-r * W.time x))) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ J : F.imaginaryForms.jets, F.imaginaryForms.IsJet J.1 fun x =>
      Real.exp (δ * τ x) • imaginaryPart (w x) := by
  obtain ⟨D, hD⟩ := exists_abs_le hτ
  obtain ⟨B, hB⟩ := hτ.isExponent.exists_bound
  filter_upwards [Metric.ball_mem_nhds 0 hr] with δ hδ
  have h1 : IsSmoothFunction I fun x => Real.exp (δ * τ x) :=
    Real.contDiff_exp.comp_contMDiff (hτ.isExponent.const_mul δ).contMDiff
  have h2 := hw.isSmooth_imaginaryPart
  refine (exists_isJet_of_exp (W := W) (h2.smul h1) (sub_pos.2 (mem_ball_zero_iff.1 hδ))
    (C := (Real.exp (|δ| * D) * (1 + √(4 : ℕ) * (|δ| * |B|))).toNNReal * C) fun x => ?_).2
  have h3 (i) : |T.frameDeriv i (fun x => Real.exp (δ * τ x)) x| ≤
      Real.exp (δ * τ x) * (|δ| * |B|) := by
    have h4 : HasDerivAt (fun t => Real.exp (δ * t)) (Real.exp (δ * τ x) * δ) (τ x) := by
      simpa using ((hasDerivAt_id (τ x)).const_mul δ).exp
    rw [T.frameDeriv_fun_comp hτ.contMDiff h4.differentiableAt, h4.deriv, abs_mul, abs_mul,
      Real.abs_exp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hB x i).trans (le_abs_self B))
      (abs_nonneg δ)) (Real.exp_pos _).le
  have h4 := T.norm_tensorDeriv_le (V := ImaginaryForm 4) (by positivity) h3
  have h5 := ((isParallel_imaginaryPart (F := F)).orderSize_le norm_imaginaryPart_le 1 hw.1
    x).trans (hC x)
  rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero] at h5 ⊢
  rw [MetricBundle.gradient_smul (h1.isDiffFunctionAt x) (h2.isDiffAt x)]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5 ⊢
  have h6 : Real.exp (δ * τ x) ≤ Real.exp (|δ| * D) * Real.exp (|δ| * W.time x) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← mul_add, add_comm D]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le (by gcongr; exact hD x))
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  refine (add_le_add (norm_smul _ _).le ((norm_add_le _ _).trans (add_le_add (norm_smul _ _).le
    (ContinuousLinearMap.le_of_opNorm_le _ h4 _)))).trans ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  generalize F.imaginaryForms.gradient (fun x => imaginaryPart (w x)) x = g at *
  calc _ ≤ Real.exp (δ * τ x) * (1 + √(4 : ℕ) * (|δ| * |B|)) * (‖imaginaryPart (w x)‖ + ‖g‖) := by
        have : 0 ≤ √(4 : ℕ) * (Real.exp (δ * τ x) * (|δ| * |B|)) * ‖g‖ := by positivity
        linarith
    _ ≤ Real.exp (|δ| * D) * Real.exp (|δ| * W.time x) * (1 + √(4 : ℕ) * (|δ| * |B|)) *
        (C * Real.exp (-r * W.time x)) := by gcongr; exact h5
    _ = _ := by
      rw [neg_sub, sub_mul, sub_eq_add_neg, Real.exp_add, neg_mul]
      ring

variable {P : Perturbation F} {R : ℝ} {A A₁ : M → FormSpace}
  {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hN : ∀ k, (N k).term.IsRegular) (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
  (hB : ∀ k, (N k).term.IsCritical (B k)) (hA₁ : F.IsConnection A₁)
  (hA₁B : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
  (hA : F.IsConnection A) (hd : A - A₁ ∈ W.decayingForms) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  {C : NNReal} (hC : F.imaginaryForms.IsEmbedded C)

include hN hP hB hA₁ hA₁B hd

/-- **Small weights** change neither the index of the linearised equation nor whether it is onto. -/
theorem eventually_withWeight {τ : M → ℝ} {c : κ → ℝ} (hτ : W.IsClock τ c)
    (hL : F.IsDiracOver τ (P.sliceDeriv hA hb hC 0)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ),
      (F.withWeight (hτ.isExponent.const_mul δ) (P.sliceDeriv hA hb hC 0)).IsFredholm ∧
      (F.withWeight (hτ.isExponent.const_mul δ) (P.sliceDeriv hA hb hC 0)).toLinearMap.index =
        (P.sliceDeriv hA hb hC 0).toLinearMap.index ∧
      (Function.Surjective (F.withWeight (hτ.isExponent.const_mul δ) (P.sliceDeriv hA hb hC 0)) ↔
        Function.Surjective (P.sliceDeriv hA hb hC 0)) := by
  obtain ⟨hF, k, m, u, z, hi, hu, hu', -, -, hz⟩ :=
    exists_kernel_cokernel hN hP hB hA₁ hA₁B hA hd hb hC
  have hs := surjective_iff hN hP hB hA₁ hA₁B hA hd hb hC
  have hu₀ (j) : P.sliceDeriv hA hb hC 0 (formJet W ⟨u j, (hu' j).1⟩) = 0 :=
    ((equation_iff hA hb hC (hu' j).1.1 (isJet_formJet ⟨u j, (hu' j).1⟩) 0).1
      (funext (hu' j).2)).trans (map_zero (valueClass W))
  obtain ⟨B', hB', hL'⟩ := hL
  generalize P.sliceDeriv hA hb hC 0 = L at *
  have h1 := eventually_sub_smul hF (T.weightTerm imaginarySymbol hτ.isExponent ∘L
    F.imaginaryForms.jetValue)
  simp only [← withWeight_const_mul] at h1
  have h2 (j) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ J : F.imaginaryForms.jets, F.imaginaryForms.IsJet J.1 fun x =>
      Real.exp (δ * τ x) • imaginaryPart (u j x) :=
    let ⟨hw, _, hr, h⟩ := (hu' j).1
    let ⟨_, hC⟩ := h 1
    eventually_exists_isJet hτ hw hr hC
  filter_upwards [h1, eventually_all.2 h2] with δ ⟨⟨h3, h4⟩, h5⟩ h6
  refine ⟨h3, h4, fun h => ?_, h5⟩
  -- the solutions with a weight
  let U (j : Fin k) : F.imaginaryForms.smoothSections := ⟨_, h6 j⟩
  have hU (j) : F.imaginaryForms.smoothJet (U j) ∈
      (F.withWeight (hτ.isExponent.const_mul δ) L).ker := by
    subst hL'
    refine Lp.ext ((MetricBundle.diracOperator_exp_smul hτ.isExponent hB' δ
      (isJet_formJet ⟨u j, (hu' j).1⟩) (MetricBundle.isJet_smoothJet (U j))).trans ?_)
    rw [hu₀]
    filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx
    rw [hx, Pi.zero_apply, smul_zero]
  let Ψ : (M → ImaginaryForm 4) →ₗ[ℝ] M → FormSpace :=
    LinearMap.pi fun x => Real.exp (-(δ * τ x)) •
      (InstantonKnot.toForm : ImaginaryForm 4 →ₗᵢ[ℝ] FormSpace).toLinearMap ∘ₗ LinearMap.proj x
  have h7 : LinearIndependent ℝ U := by
    refine .of_comp (Ψ ∘ₗ F.imaginaryForms.smoothSections.subtype) ?_
    convert hu using 1
    refine funext fun j => funext fun x => ?_
    show Real.exp (-(δ * τ x)) •
      InstantonKnot.toForm (Real.exp (δ * τ x) • imaginaryPart (u j x)) = u j x
    rw [map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
      toForm_imaginaryPart ((hu' j).1.1.2 x)]
  have h8 : LinearIndependent ℝ fun j =>
      (⟨_, hU j⟩ : (F.withWeight (hτ.isExponent.const_mul δ) L).ker) := by
    refine .of_comp (Submodule.subtype _) (h7.map' F.imaginaryForms.smoothJet ?_)
    refine LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext ?_
    exact (hw ▸ MetricBundle.isJet_smoothJet w).section_eq .zero
  have := h3.finite_ker
  have h9 := h8.fintype_card_le_finrank
  have h10 := LinearMap.index_of_surjective (f := (F.withWeight _ L).toLinearMap) h
  rw [Fintype.card_fin] at h9
  rw [h4, ← hi] at h10
  obtain rfl : m = 0 := by omega
  refine hs.1 fun y hy => ?_
  obtain ⟨c, ⟨r, hr, h⟩, -⟩ := hz y hy
  exact ⟨r, hr, h.trans (by simp)⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
