/-
Solutions of the equations of a family of perturbations for parameters which converge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.MovingMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Rebase

/-!
# Solutions for parameters which converge

Solutions of the equations of a family of perturbations, for parameters which converge, are
approximate solutions for the limit of the parameters.

## Main results

* `FurtherProofs.InstantonKnot.Family.isApproximateSolution`: **solutions for parameters which
  converge** are approximate solutions.
* `FurtherProofs.InstantonKnot.Family.equation_components_of_notMem`: off the core the equation is
  the same for all parameters.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {x : M}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The equation where two metrics agree. -/
theorem QuaternionBundle.equation_congr {G G' : T.Stretch} {A : M → FormSpace}
    (hA : F.forms.IsSmoothAt A x) (h : G.toFun x = G'.toFun x) :
    F.theory.equation G A x = F.theory.equation G' A x := by
  refine congrArg (WithLp.toLp 2) (congrArg _ (funext fun i => ?_))
  simp only [selfDualCurvature, F.curvature_stretch _ hA, h]

namespace Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l₀ : Λ}
  {Q : Perturbation (F.stretch (P.metric l₀))} (hQ : Q.toFun = (P.rebase l₀).term l₀)
  {ι : Type*} {𝓁 : Filter ι} {l : ι → Λ} {A : ι → M → FormSpace}

omit [SigmaCompactSpace M] [I.Boundaryless] [T2Space M] in
/-- The terms for parameters which converge. -/
private theorem eventually_norm_term_sub_le (hl : Tendsto l 𝓁 (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (A n)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in 𝓁, ∀ y, ‖P.term l₀ (A n) y - P.term (l n) (A n) y‖ ≤ δ := by
  have h1 : Tendsto (fun n => ∑ m, |P.coefficient m l₀ - P.coefficient m (l n)| *
      (P.localTerm m).bound) 𝓁 (𝓝 0) := by
    have h2 : Tendsto (fun n => ∑ m, |P.coefficient m l₀ - P.coefficient m (l n)| *
        ((P.localTerm m).bound : ℝ)) 𝓁 (𝓝 (∑ m : P.Index, |P.coefficient m l₀ -
          P.coefficient m l₀| * ((P.localTerm m).bound : ℝ))) :=
      tendsto_finsetSum _ fun m _ => ((tendsto_const_nhds.sub
        (((P.contDiff_coefficient m).continuous.tendsto l₀).comp hl)).abs).mul_const _
    simpa using h2
  filter_upwards [h1.eventually_le_const hδ] with n hn y
  refine le_trans ?_ hn
  have h2 : P.term l₀ (A n) y - P.term (l n) (A n) y =
      ∑ m, (P.coefficient m l₀ - P.coefficient m (l n)) • (P.localTerm m).toFun (A n) y := by
    simp only [term, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_smul]
  rw [h2]
  refine norm_sum_le_of_le _ fun m _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h3 := (P.localTerm m).enorm_le y (hA n)
  rw [enorm_eq_nnnorm] at h3
  exact_mod_cast h3

include hQ

/-- The equation for one parameter as that of one perturbation. -/
theorem equation_components (A : M → FormSpace) (x : M) :
    Q.equation ((P.metric l₀).components A) x =
      F.theory.equation (P.metric l₀) A x + P.term l₀ A x := by
  have h1 : (P.rebase l₀).term l₀ ((P.metric l₀).components A) x =
      P.term l₀ ((P.metric l₀).inv.components ((P.metric l₀).components A)) x := rfl
  rw [Perturbation.equation, Pi.add_apply, hQ, h1, (P.metric l₀).components_inv]
  rfl

/-- Off the core the equation is the same for all parameters. -/
theorem equation_components_of_notMem {A : M → FormSpace} (hA : F.IsConnection A) {x : M}
    (hx : x ∉ P.core) (l : Λ) : Q.equation ((P.metric l₀).components A) x =
      F.theory.equation (P.metric l) A x + P.term l A x := by
  rw [P.equation_components hQ, P.term_eq_of_notMem _ hx, P.term_eq_of_notMem _ hx,
    F.equation_congr (hA.1.isSmoothAt x)
      ((P.metric_eq_one l₀ hx).trans (P.metric_eq_one l hx).symm)]

/-- **Near solutions for parameters which converge** are approximate solutions for the limit.  Where
the metrics do not change it is enough that the left sides of the equations are small. -/
theorem isApproximateSolution_of_isSmallOn [FiniteDimensional ℝ Λ] (hl : Tendsto l 𝓁 (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (A n)) {𝓠 : Set (Perturbation (F.stretch (P.metric l₀)))} {τ : M → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hC : ∃ C : ℝ≥0, ∀ᶠ n in 𝓁,
      ∫⁻ x, (F.stretch (P.metric l₀)).endDensity τ ((P.metric l₀).components (A n)) x
        ∂(T.stretch (P.metric l₀)).volume ≤ C)
    (h𝓠 : ∃ t₀ : ℝ, ∀ t : ℝ, ∀ᶠ n in 𝓁, ∃ Q ∈ 𝓠, ∀ x, t₀ < τ x → τ x < t →
      Q.equation ((P.metric l₀).components (A n)) x = 0) {b : ℝ≥0}
    (h : ∀ x, ∃ V ∈ 𝓝 x, (T.IsSmallOn b V 𝓁 fun n =>
        F.theory.equation (P.metric (l n)) (A n) + P.term (l n) (A n)) ∧
      ((∀ᶠ z in 𝓝 (l₀, x), (P.metric z.1).toFun z.2 = (P.metric l₀).toFun z.2) ∨
        ∀ᶠ n in 𝓁, ∀ y ∈ V,
          F.theory.equation (P.metric (l n)) (A n) y + P.term (l n) (A n) y = 0)) :
    Q.IsApproximateSolution 𝓠 τ ε 𝓁 fun n => (P.metric l₀).components (A n) := by
  obtain ⟨C, hC1, hvol, -⟩ :=
    (P.metric l₀).exists_volume_le P.isCompact_core fun _ => P.metric_eq_one l₀
  refine P.isSmoothFamily_metric.isApproximateSolution (b := b + 1) hl hA hε hC h𝓠 fun x => ?_
  obtain ⟨V, hV, h1, h2⟩ := h x
  -- where the metric does not change
  have hc (h3 : ∀ᶠ z in 𝓝 (l₀, x), (P.metric z.1).toFun z.2 = (P.metric l₀).toFun z.2) :
      ∃ V ∈ 𝓝 x, (T.stretch (P.metric l₀)).IsSmallOn (b + 1) V 𝓁 fun n =>
        Q.equation ((P.metric l₀).components (A n)) := by
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 h3
    have key (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in 𝓁, ∀ y ∈ V ∩ W,
        ‖Q.equation ((P.metric l₀).components (A n)) y‖ ≤
          ‖(F.theory.equation (P.metric (l n)) (A n) + P.term (l n) (A n)) y‖ + δ := by
      filter_upwards [hl hU, eventually_norm_term_sub_le (P := P) hl hA hδ] with n hn h4 y hy
      have h5 : (P.metric (l n)).toFun y = (P.metric l₀).toFun y := hUW (mk_mem_prod hn hy.2)
      rw [P.equation_components hQ, ← F.equation_congr ((hA n).1.isSmoothAt y) h5,
        ← add_sub_cancel (P.term (l n) (A n) y) (P.term l₀ (A n) y), ← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (h4 y))
    refine ⟨V ∩ W, inter_mem hV hW, ?_, fun δ hδ => ?_⟩
    · filter_upwards [h1.norm_le, key 1 one_pos] with n h1 h2 y hy
      exact (h2 y hy).trans (by simpa using h1 y hy.1)
    · have hC0 : (0 : ℝ) < C := one_pos.trans_le (by exact_mod_cast hC1)
      filter_upwards [h1.volume_le _ (lt_min (half_pos hδ) (div_pos hδ hC0)),
        key (δ / 2) (half_pos hδ)] with n h1 h2
      have h3 : {y ∈ V ∩ W | δ < ‖Q.equation ((P.metric l₀).components (A n)) y‖} ⊆ {y ∈ V |
          min (δ / 2) (δ / C) <
            ‖(F.theory.equation (P.metric (l n)) (A n) + P.term (l n) (A n)) y‖} := fun y hy =>
        ⟨hy.1.1, (min_le_left _ _).trans_lt (by linarith [hy.2.trans_le (h2 y hy.1)])⟩
      refine (hvol _).trans ((mul_le_mul' le_rfl (((measure_mono h3).trans h1).trans
        (ENNReal.ofReal_le_ofReal (min_le_right _ _)))).trans_eq ?_)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, mul_div_cancel₀ _ hC0.ne']
  refine (P.isSeparated l₀ x).elim (fun h3 => .inl (hc h3)) fun h3 => ?_
  refine h2.elim (fun h4 => .inl (hc h4)) fun h4 => .inr ?_
  -- where there is no perturbation
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 h3
  have h5 {l : Λ} (hl : l ∈ U) {y : M} (hy : y ∈ W) (B : M → FormSpace) : P.term l B y = 0 := by
    have h6 := hUW (mk_mem_prod hl hy)
    rw [term, P.fixedTerm.eq_zero h6.1, zero_add]
    refine Finset.sum_eq_zero fun m _ => (h6.2 m).elim (fun h7 => ?_) fun h7 => ?_
    · exact (congrArg (· • (P.localTerm m).toFun B y) h7).trans (zero_smul _ _)
    · rw [(P.localTerm m).eq_zero h7, smul_zero]
  refine ⟨V ∩ W, inter_mem hV hW, ?_⟩
  filter_upwards [h4, hl hU] with n h4 hn y hy
  have h6 := h4 y hy.1
  rw [h5 hn hy.2, add_zero] at h6
  refine ⟨?_, fun i => congrArg (fun a : FormSpace => a i.succ) h6⟩
  have h7 : (P.rebase l₀).term l₀ ((P.metric l₀).components (A n)) y =
      P.term l₀ ((P.metric l₀).inv.components ((P.metric l₀).components (A n))) y := rfl
  rw [hQ, h7, h5 (mem_of_mem_nhds hU) hy.2]

/-- **Solutions for parameters which converge** are approximate solutions for the limit.  Where the
metrics do not change it is enough that the left sides of the equations converge to zero. -/
theorem isApproximateSolution [FiniteDimensional ℝ Λ] (hl : Tendsto l 𝓁 (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (A n)) {𝓠 : Set (Perturbation (F.stretch (P.metric l₀)))} {τ : M → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hC : ∃ C : ℝ≥0, ∀ᶠ n in 𝓁,
      ∫⁻ x, (F.stretch (P.metric l₀)).endDensity τ ((P.metric l₀).components (A n)) x
        ∂(T.stretch (P.metric l₀)).volume ≤ C)
    (h𝓠 : ∃ t₀ : ℝ, ∀ t : ℝ, ∀ᶠ n in 𝓁, ∃ Q ∈ 𝓠, ∀ x, t₀ < τ x → τ x < t →
      Q.equation ((P.metric l₀).components (A n)) x = 0)
    (h : ∀ x, ∃ V ∈ 𝓝 x, (∀ δ > 0, ∀ᶠ n in 𝓁, ∀ y ∈ V,
        ‖F.theory.equation (P.metric (l n)) (A n) y + P.term (l n) (A n) y‖ ≤ δ) ∧
      ((∀ᶠ z in 𝓝 (l₀, x), (P.metric z.1).toFun z.2 = (P.metric l₀).toFun z.2) ∨
        ∀ᶠ n in 𝓁, ∀ y ∈ V,
          F.theory.equation (P.metric (l n)) (A n) y + P.term (l n) (A n) y = 0)) :
    Q.IsApproximateSolution 𝓠 τ ε 𝓁 fun n => (P.metric l₀).components (A n) :=
  P.isApproximateSolution_of_isSmallOn hQ hl hA hε hC h𝓠 fun x => (h x).imp fun _ h =>
    ⟨h.1, MetricFrame.isSmallOn_of_forall h.2.1 one_pos, h.2.2⟩

end Family

end FurtherProofs.InstantonKnot
