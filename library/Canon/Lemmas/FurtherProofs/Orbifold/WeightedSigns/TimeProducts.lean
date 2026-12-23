/-
Products with functions of the time, for equations over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PathEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineFredholm

/-!
# Products with functions of the time

Sections over a cylinder are paths of sections over the slice.  The product with a function `θ` of
the time acts on these paths.  It changes the operator of an equation over the cylinder by the
logarithmic derivative of `θ`.  If `θ` has no zeros, the products are dense.

## Main results

* `FurtherProofs.Orbifold.coeFn_sliceEquiv_smul`: the paths.
* `FurtherProofs.Orbifold.denseRange_lpSmul`: the products are dense.
* `FurtherProofs.Orbifold.MetricBundle.injective_jetSmul`: products with functions without
  zeros.
* `FurtherProofs.Orbifold.lineOperator_jetSmul`: the operator.
* `FurtherProofs.Orbifold.isFredholm_lineOperator`: operators with regular limits.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (lpSmul coeFn_lpSmul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I N n} {χ : ℝ → ℝ}

private theorem isSmoothFunction_fst (hχ : ContDiff ℝ ∞ χ) :
    IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × N => χ p.1 :=
  hχ.contMDiff.comp contMDiff_fst

/-- The derivatives of functions of the time. -/
private theorem frameDeriv_comp_fst (hχ : ContDiff ℝ ∞ χ) (p : ℝ × N) :
    T.cylinder.frameDeriv 0 (fun p : ℝ × N => χ p.1) p = deriv χ p.1 ∧
      ∀ i : Fin n, T.cylinder.frameDeriv i.succ (fun p : ℝ × N => χ p.1) p = 0 :=
  have h1 := (isSmoothFunction_fst (I := I) (N := N) hχ).isDiffFunctionAt p
  ⟨T.frameDeriv_cylinder_zero h1,
    fun i => (T.frameDeriv_cylinder_succ i h1).trans (T.frameDeriv_fun_const i (χ p.1) _)⟩

/-- Functions of the time with a bounded derivative. -/
theorem isBoundedCutoff_fst (T : MetricFrame I N n) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ t, |χ t| ≤ C ∧ |deriv χ t| ≤ C) :
    T.cylinder.IsBoundedCutoff fun p : ℝ × N => χ p.1 := by
  refine ⟨isSmoothFunction_fst hχ, C, fun p => ⟨(hC p.1).1, Fin.cases ?_ fun i => ?_⟩⟩
  · rw [(frameDeriv_comp_fst hχ p).1]
    exact (hC p.1).2
  · rw [(frameDeriv_comp_fst hχ p).2 i, abs_zero]
    exact (abs_nonneg _).trans (hC p.1).1

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable [I.Boundaryless] [T2Space N] [CompactSpace N] {F : MetricBundle T V}

/-- The product with a function of the time acts on the path of sections over the slice. -/
theorem coeFn_sliceEquiv_smul (hχ : ContDiff ℝ ∞ χ) {K : ℝ} (hK : ∀ t, |χ t| ≤ K)
    {f g : Lp V 2 T.cylinder.volume} (h : g =ᵐ[T.cylinder.volume] fun p => χ p.1 • f p) :
    F.sliceEquiv g =ᵐ[volume] fun t => χ t • F.sliceEquiv f t := by
  let C : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    .ofNormedAddCommGroup (fun t => χ t • ContinuousLinearMap.id ℝ _)
      (hχ.continuous.smul (continuous_const
        (y := ContinuousLinearMap.id ℝ (Completion (SmoothSection F))))) K
      fun t => (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        ContinuousLinearMap.norm_id_le).trans (hK t))
  have hA : MemLp (fun p : ℝ × N => χ p.1 • ContinuousLinearMap.id ℝ V) ⊤ T.cylinder.volume :=
    memLp_top_of_bound ((hχ.continuous.comp continuous_fst).aestronglyMeasurable.smul_const _) K
      (.of_forall fun p => (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        ContinuousLinearMap.norm_id_le).trans (hK p.1)))
  have h1 (f : Lp V 2 T.cylinder.volume) :
      fieldMulL T.cylinder.volume _ hA f = F.sliceTerm C f := by
    refine ((F.cylinder.denseRange_jetValue).comp MetricBundle.denseRange_smoothJet
      F.cylinder.jetValue.continuous).induction_on f (isClosed_eq (fieldMulL _ _ hA).continuous
        (F.sliceTerm C).continuous) fun w => ?_
    have hw := MetricBundle.isJet_smoothJet w
    refine MetricBundle.eq_sliceTerm hw.isSmooth hw.fst_ae_eq
      (.smul (isSmoothFunction_fst hχ) hw.isSmooth) ?_
      fun t => (Completion.coe_smul (χ t) (hw.isSmooth.path t)).symm
    filter_upwards [coeFn_fieldMulL hA (F.cylinder.jetValue (F.cylinder.smoothJet w)), hw.fst_ae_eq]
      with p h1 h2
    exact h1.trans (congrArg (χ p.1 • ·) h2)
  have h2 : g = F.sliceTerm C f := (h1 f).symm ▸ Lp.ext (h.trans (coeFn_fieldMulL hA f).symm)
  rw [h2]
  exact F.coeFn_sliceEquiv_sliceTerm C f

/-- The symbol at the differential of a function of the time. -/
theorem coeFn_sliceEquiv_lpSymbol {γ : Fin (n + 1) → V →L[ℝ] V} (hγ : γ 0 = .id ℝ V)
    (hχ : ContDiff ℝ ∞ χ) {C : ℝ} (hC : ∀ t, |χ t| ≤ C ∧ |deriv χ t| ≤ C)
    (f : Lp V 2 T.cylinder.volume) :
    F.sliceEquiv (T.cylinder.lpSymbol γ (isBoundedCutoff_fst T hχ hC) f) =ᵐ[volume]
      fun t => deriv χ t • F.sliceEquiv f t := by
  refine coeFn_sliceEquiv_smul hχ.deriv' (fun t => (hC t).2) ?_
  filter_upwards [T.cylinder.coeFn_lpSymbol (γ := γ) (isBoundedCutoff_fst T hχ hC) f] with p hp
  rw [hp, Fin.sum_univ_succ, hγ, Finset.sum_eq_zero fun i _ => ?_, add_zero]
  · exact congrArg (· • f p) (frameDeriv_comp_fst hχ p).1
  · rw [(frameDeriv_comp_fst hχ p).2 i, zero_smul]

end Time

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {θ : M → ℝ}

/-- Products with functions without zeros are dense. -/
theorem denseRange_lpSmul (hθ : T.IsBoundedCutoff θ) (h0 : ∀ x, θ x ≠ 0) :
    DenseRange (lpSmul V hθ : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume) := by
  have h1 : (lpSmul V hθ : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume).rangeᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg => ?_
    have h2 : ⟪lpSmul V hθ (lpSmul V hθ g), g⟫ = 0 := (Submodule.mem_orthogonal _ g).1 hg _ ⟨_, rfl⟩
    have h3 : ⟪lpSmul V hθ (lpSmul V hθ g), g⟫ = ⟪lpSmul V hθ g, lpSmul V hθ g⟫ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_lpSmul hθ (lpSmul V hθ g), coeFn_lpSmul hθ g] with x e1 e2
      rw [e1, real_inner_smul_left, ← real_inner_smul_right, ← e2]
    rw [h3, inner_self_eq_zero] at h2
    refine Lp.ext ?_
    filter_upwards [coeFn_lpSmul hθ g, Lp.coeFn_zero V 2 T.volume] with x e1 e2
    rw [h2, e2, Pi.zero_apply, eq_comm, smul_eq_zero_iff_right (h0 x)] at e1
    rw [e1, e2, Pi.zero_apply]
  exact Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 h1)

/-- Products with functions without zeros are injective. -/
theorem MetricBundle.injective_jetSmul (hθ : T.IsBoundedCutoff θ) (h0 : ∀ x, θ x ≠ 0) :
    Function.Injective (F.jetSmul hθ) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h1 := coeFn_jetValue_jetSmul hθ u
  have h2 := coeFn_jetGradient_jetSmul hθ u
  rw [hu, map_zero] at h1 h2
  have h3 : ∀ᵐ x ∂T.volume, F.jetValue u x = 0 := by
    filter_upwards [h1, Lp.coeFn_zero V 2 T.volume] with x e1 e2
    rwa [e2, Pi.zero_apply, eq_comm, smul_eq_zero_iff_right (h0 x)] at e1
  refine Subtype.ext (jetSpace_ext ?_ ?_)
  · filter_upwards [h3, Lp.coeFn_zero V 2 T.volume] with x e1 e2
    exact e1.trans e2.symm
  · filter_upwards [h2, h3, Lp.coeFn_zero (PiLp 2 fun _ : Fin n => V) 2 T.volume] with x e1 e2 e3
    rw [e2, map_zero, add_zero, e3, Pi.zero_apply, eq_comm, smul_eq_zero_iff_right (h0 x)] at e1
    exact e1.trans e3.symm

end Jets

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {γ : Fin (n + 1) → V →L[ℝ] V}

/-- The operator is the sum of its principal part and the slice term. -/
theorem lineOperator_id_apply
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (u : F.cylinder.jets) : F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b u =
      F.cylinder.diracOperator γ 0 u + F.sliceTerm b (F.cylinder.jetValue u) := by
  have h1 (f : Lp V 2 Ψ.frame.cylinder.volume) :
      (ContinuousLinearMap.id ℝ V).compLpL 2 Ψ.frame.cylinder.volume f = f :=
    Lp.ext (ContinuousLinearMap.coeFn_compLpL _ f)
  refine (MetricBundle.diracOperator_eq_add u).trans ?_
  simp only [ContinuousLinearMap.comp_apply, h1]

/-- **Products with functions of the time** change the slice term. -/
theorem lineOperator_jetSmul (hγ : γ 0 = .id ℝ V) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {C : ℝ}
    (hC : ∀ t, |θ t| ≤ C ∧ |deriv θ t| ≤ C)
    {b b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ t, θ t • b' t = θ t • b t - deriv θ t • .id ℝ _) (u : F.cylinder.jets) :
    F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b'
      (F.cylinder.jetSmul (isBoundedCutoff_fst Ψ.frame hθ hC) u) =
        lpSmul V (isBoundedCutoff_fst Ψ.frame hθ hC)
          (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b u) := by
  set hθ' := isBoundedCutoff_fst Ψ.frame hθ hC
  set v := F.cylinder.jetValue u
  have e1 := MetricBundle.jetValue_jetSmul (F := F.cylinder) hθ' u
  have e2 := MetricBundle.diracOperator_jetSmul (F := F.cylinder) (γ := γ) (B := 0) hθ' u (by
    rw [zero_apply, zero_apply, map_zero])
  refine ((lineOperator_id_apply b' _).trans
    (congrArg₂ (· + ·) e2 (congrArg (F.sliceTerm b') e1))).trans
      (.trans ?_ ((congrArg (lpSmul V hθ') (lineOperator_id_apply b u)).trans (map_add _ _ _)).symm)
  rw [add_assoc]
  refine congrArg _ (F.sliceEquiv.injective (Lp.ext ?_))
  rw [map_add]
  filter_upwards [Lp.coeFn_add (F.sliceEquiv (Ψ.frame.cylinder.lpSymbol γ hθ' v))
      (F.sliceEquiv (F.sliceTerm b' (lpSmul V hθ' v))),
    coeFn_sliceEquiv_lpSymbol (F := F) hγ hθ hC v,
    F.coeFn_sliceEquiv_sliceTerm b' (lpSmul V hθ' v), F.coeFn_sliceEquiv_sliceTerm b v,
    coeFn_sliceEquiv_smul (F := F) hθ (fun t => (hC t).1) (coeFn_lpSmul hθ' v),
    coeFn_sliceEquiv_smul (F := F) hθ (fun t => (hC t).1)
      (coeFn_lpSmul hθ' (F.sliceTerm b v))] with t e1 e2 e3 e4 e5 e6
  have h3 (x : Completion (SmoothSection F)) : deriv θ t • x + b' t (θ t • x) = θ t • b t x := by
    have h3 := DFunLike.congr_fun (hb t) x
    rw [smul_apply, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply] at h3
    rw [map_smul, h3, add_sub_cancel]
  exact (e1.trans (congrArg₂ (· + ·) e2 (e3.trans (congrArg (b' t) e5)))).trans
    ((h3 _).trans (e6.trans (congrArg (θ t • ·) e4)).symm)

/-- Operators depend continuously on the slice term. -/
theorem continuous_lineOperator (F : MetricBundle Ψ.frame V) (γ : Fin (n + 1) → V →L[ℝ] V) :
    Continuous fun b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) =>
      F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b := by
  unfold MetricBundle.lineOperator MetricBundle.diracOperator
  fun_prop

/-- **Operators with regular limits** are Fredholm operators. -/
theorem isFredholm_lineOperator [I.Boundaryless]
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h₀ : Tendsto b atBot (𝓝 β₀)) (h₁ : Tendsto b atTop (𝓝 β₁))
    (i₀ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ β₀)).IsInvertible)
    (i₁ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ β₁)).IsInvertible) :
    IsFredholm (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b) := by
  rcases mul_self_eq_one_iff.1 Ψ.sign_mul_self with h | h
  · exact MetricBundle.isFredholm_of_mem_lineOperators F.isIdentification_translate i₀ i₁
      ⟨b, by simpa only [h, one_mul] using h₀, by simpa only [h, one_mul] using h₁, rfl⟩
  · exact MetricBundle.isFredholm_of_mem_lineOperators F.isIdentification_translate i₁ i₀
      ⟨b, by simpa only [h, neg_one_mul, Function.comp_def] using h₁.comp tendsto_neg_atBot_atTop,
        by simpa only [h, neg_one_mul, Function.comp_def] using h₀.comp tendsto_neg_atTop_atBot,
        rfl⟩

end Operator

end FurtherProofs.Orbifold
