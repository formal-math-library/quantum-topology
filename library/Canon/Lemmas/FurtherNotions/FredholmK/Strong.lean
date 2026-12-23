import Canon.Lemmas.FurtherNotions.FredholmK.Calculus
import Canon.Lemmas.FurtherNotions.FredholmK.Copies

/-!
# Strongly continuous families of operators

Families of operators whose values depend continuously on the point and the vector.  After a norm
continuous family of compact operators they are norm continuous.

## Main definitions

* `FurtherNotions.StrongAt`: strong continuity at a point.

## Main results

* `FurtherNotions.StrongAt.comp_of_isCompactOperator`: a strongly continuous family after a norm
  continuous one of compact operators is norm continuous.
* `FurtherNotions.StrongAt.cfc`: functions of a strongly continuous family are strongly continuous.
* `FurtherNotions.StrongAt.continuousAt_cfc`: they are norm continuous if they vanish at `1` and `-1`
  and the squares are `1` up to a norm continuous family of compact operators.
-/

open Filter Topology Polynomial
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions

variable {Z V V' W : Type*} [TopologicalSpace Z] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {z₀ : Z}

/-- A family of operators is strongly continuous at a point if its values depend continuously on the
point and the vector. -/
def StrongAt (A : Z → V →L[ℂ] W) (z₀ : Z) : Prop :=
  ∀ v, ContinuousAt (fun p : Z × V => A p.1 p.2) (z₀, v)

/-- Norm continuous families are strongly continuous. -/
lemma _root_.ContinuousAt.strongAt {A : Z → V →L[ℂ] W} (hA : ContinuousAt A z₀) : StrongAt A z₀ :=
  fun v => (hA.comp (x := (z₀, v)) continuousAt_fst).clm_apply continuousAt_snd

namespace StrongAt

variable {A : Z → V' →L[ℂ] W}

/-- The values at continuous points and vectors. -/
lemma apply {Y : Type*} [TopologicalSpace Y] {y₀ : Y} {f : Y → Z} {g : Y → V'}
    (hA : StrongAt A (f y₀)) (hf : ContinuousAt f y₀) (hg : ContinuousAt g y₀) :
    ContinuousAt (fun y => A (f y) (g y)) y₀ :=
  ContinuousAt.comp (f := fun y => (f y, g y)) (g := fun p : Z × V' => A p.1 p.2) (hA (g y₀))
    (hf.prodMk hg)

lemma comp (hA : StrongAt A z₀) {B : Z → V →L[ℂ] V'} (hB : StrongAt B z₀) :
    StrongAt (fun z => A z ∘L B z) z₀ := fun v =>
  hA.apply (y₀ := (z₀, v)) continuousAt_fst (hB v)

lemma add {A B : Z → V →L[ℂ] W} (hA : StrongAt A z₀) (hB : StrongAt B z₀) :
    StrongAt (fun z => A z + B z) z₀ := fun v => (hA v).add (hB v)

lemma sub {A B : Z → V →L[ℂ] W} (hA : StrongAt A z₀) (hB : StrongAt B z₀) :
    StrongAt (fun z => A z - B z) z₀ := fun v => (hA v).sub (hB v)

/-- A strongly continuous family is bounded near the point. -/
lemma exists_eventually_norm_le (hA : StrongAt A z₀) : ∃ C, ∀ᶠ z in 𝓝 z₀, ‖A z‖ ≤ C := by
  have h : {p : Z × V' | ‖A p.1 p.2‖ < 1} ∈ 𝓝 (z₀, (0 : V')) :=
    (hA 0).norm.eventually_lt continuousAt_const (by simp)
  obtain ⟨U, hU, B, hB, h⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨2 / δ, mem_of_superset hU fun z hz => ContinuousLinearMap.opNorm_le_of_shell hδ
    (by positivity) (c := (2 : ℂ)) (by norm_num) fun v h₁ h₂ => ?_⟩
  have h₃ : ‖A z v‖ < 1 := h (Set.mk_mem_prod hz (hB (by simpa using h₂)))
  have h₄ : δ / 2 ≤ ‖v‖ := by simpa using h₁
  refine h₃.le.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

/-- **A strongly continuous family after a norm continuous one of compact operators is norm
continuous.** -/
theorem comp_of_isCompactOperator (hA : StrongAt A z₀) {K : Z → V →L[ℂ] V'}
    (hK : ContinuousAt K z₀) (hc : IsCompactOperator (K z₀)) :
    ContinuousAt (fun z => A z ∘L K z) z₀ := by
  obtain ⟨C, hC⟩ := hA.exists_eventually_norm_le
  have h₁ : Tendsto (fun z => A z ∘L (K z - K z₀)) (𝓝 z₀) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z => C * ‖K z - K z₀‖) ?_ ?_
    · filter_upwards [hC] with z hz
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    · simpa using ((hK.sub (continuousAt_const (y := K z₀))).norm.tendsto).const_mul C
  have h₂ : Tendsto (fun z => (A z - A z₀) ∘L K z₀) (𝓝 z₀) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h := (hc.isCompact_closure_image_closedBall 1).eventually_forall_of_forall_eventually
      (x₀ := z₀) (P := fun z v => ‖A z v - A z₀ v‖ < ε / 2) fun v _ =>
        ((hA v).sub ((A z₀).continuous.comp continuous_snd).continuousAt).norm.eventually_lt
          continuousAt_const (by simpa using hε)
    filter_upwards [h] with z hz
    rw [dist_zero_right]
    refine (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le fun v hv => ?_).trans_lt
      (half_lt_self hε)
    exact (hz _ (subset_closure ⟨v, by simp [hv], rfl⟩)).le
  have h₃ := (h₁.add h₂).add_const (A z₀ ∘L K z₀)
  rw [add_zero, zero_add] at h₃
  refine h₃.congr fun z => ?_
  ext v
  simp

/-- **A norm continuous family of compact self-adjoint operators between two strongly continuous
families is norm continuous.** -/
theorem sandwich [CompleteSpace V] [CompleteSpace V'] [CompleteSpace W] (hA : StrongAt A z₀)
    {B : Z → V' →L[ℂ] V} (hB : StrongAt B z₀) {K : Z → V' →L[ℂ] V'} (hK : ContinuousAt K z₀)
    (hs : ∀ z, IsSelfAdjoint (K z)) (hc : IsCompactOperator (K z₀)) :
    ContinuousAt (fun z => A z ∘L K z ∘L (B z).adjoint) z₀ := by
  have h₁ : ContinuousAt (fun z => K z ∘L (B z).adjoint) z₀ := by
    refine ((ContinuousLinearMap.adjoint (𝕜 := ℂ)).continuous.continuousAt.comp
      (hB.comp_of_isCompactOperator hK hc)).congr (.of_forall fun z => ?_)
    rw [Function.comp, ContinuousLinearMap.adjoint_comp, (hs z).adjoint_eq]
  exact hA.comp_of_isCompactOperator h₁ (hc.comp_clm _)

/-- A bounded family is strongly continuous if it is continuous on vectors that span a dense
subspace. -/
lemma of_dense {B : Z → V →L[ℂ] W} {C : ℝ} (hB : ∀ᶠ z in 𝓝 z₀, ‖B z‖ ≤ C) {s : Set V}
    (hs : Dense (Submodule.span ℂ s : Set V)) (h : ∀ v ∈ s, ContinuousAt (fun z => B z v) z₀) :
    StrongAt B z₀ := by
  have h' : ∀ v ∈ Submodule.span ℂ s, ContinuousAt (fun z => B z v) z₀ := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => exact h v hv
    | zero => simpa using continuousAt_const
    | add v w _ _ hv hw => exact (hv.add hw).congr (.of_forall fun z => (map_add (B z) v w).symm)
    | smul c v _ hv => exact (hv.const_smul c).congr (.of_forall fun z => (map_smul (B z) c v).symm)
  refine fun v₀ => continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨w, hw, hw'⟩ := Metric.dense_iff.1 hs v₀ (ε / (|C| + 1)) (by positivity)
  refine ⟨_, prod_mem_nhds hB (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.2 hw)),
    fun p => B p.1 w, ContinuousAt.comp (f := Prod.fst) (x := (z₀, v₀)) (h' w hw') continuousAt_fst,
    fun p hp => hu ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have h₁ : ‖p.2 - w‖ < ε / (|C| + 1) := by simpa [dist_eq_norm] using hp.2
  calc ‖B p.1 (p.2 - w)‖ ≤ C * ‖p.2 - w‖ := (B p.1).le_of_opNorm_le hp.1 _
    _ ≤ (|C| + 1) * ‖p.2 - w‖ := by gcongr; linarith [le_abs_self C]
    _ < (|C| + 1) * (ε / (|C| + 1)) := by gcongr
    _ = ε := by field_simp

/-- A family of isometries is strongly continuous if its adjoints are. -/
lemma of_adjoint [CompleteSpace V] [CompleteSpace W] {A : Z → V →L[ℂ] W}
    (hA : ∀ z v, ‖A z v‖ = ‖v‖) (h : StrongAt (fun z => (A z).adjoint) z₀) : StrongAt A z₀ := by
  refine fun v₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have e (p : Z × V) : ‖A p.1 p.2 - A z₀ v₀‖ ^ 2 =
      ‖p.2‖ ^ 2 - 2 * Complex.re ⟪p.2, (A p.1).adjoint (A z₀ v₀)⟫_ℂ + ‖v₀‖ ^ 2 := by
    have h := norm_sub_sq (𝕜 := ℂ) (A p.1 p.2) (A z₀ v₀)
    rwa [hA, hA, ← ContinuousLinearMap.adjoint_inner_right] at h
  have h₀ : ContinuousAt (fun p : Z × V => (A p.1).adjoint (A z₀ v₀)) (z₀, v₀) :=
    h.apply (f := Prod.fst) (y₀ := (z₀, v₀)) continuousAt_fst continuousAt_const
  have h₁ : ContinuousAt (fun p : Z × V => ‖A p.1 p.2 - A z₀ v₀‖ ^ 2) (z₀, v₀) := by
    simp only [e]
    exact ((continuousAt_snd.norm.pow 2).sub ((Complex.continuous_re.continuousAt.comp
      (continuousAt_snd.inner (𝕜 := ℂ) h₀)).const_mul 2)).add continuousAt_const
  simpa using h₁.sqrt.tendsto

section Calculus

variable [CompleteSpace V] {F : Z → V →L[ℂ] V} (hF : StrongAt F z₀)

include hF

omit [CompleteSpace V] in
/-- Polynomials of a strongly continuous family are strongly continuous. -/
lemma aeval (q : ℝ[X]) : StrongAt (fun z => Polynomial.aeval (F z) q) z₀ := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [map_add]
    exact hq.add hr
  | monomial n a =>
    have h (n : ℕ) : StrongAt (fun z => F z ^ n) z₀ := by
      induction n with
      | zero => exact fun v => continuousAt_snd
      | succ n ih =>
        simp only [pow_succ]
        exact ih.comp hF
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact fun v => (h n v).const_smul a

variable (hs : ∀ z, IsSelfAdjoint (F z)) {f : ℝ → ℝ} (hf : Continuous f)

include hs hf

/-- **Functions of a strongly continuous family are strongly continuous.** -/
theorem cfc : StrongAt (fun z => _root_.cfc f (F z)) z₀ := by
  intro v₀
  obtain ⟨M, hM⟩ := hF.exists_eventually_norm_le
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  set δ := ε / (2 * (‖v₀‖ + 1)) with hδ
  have hδ₀ : 0 < δ := by positivity
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf.continuousOn _ hδ₀
  refine ⟨_, prod_mem_nhds hM ((isOpen_lt continuous_norm continuous_const).mem_nhds
    (lt_add_one ‖v₀‖)), fun p => Polynomial.aeval (F p.1) q p.2, hF.aeval q v₀, fun p hp => hu ?_⟩
  have h := norm_cfc_sub_aeval_le (hs p.1) hf hp.1 hδ₀.le (p := q) fun t ht => (hq t ht).le
  rw [dist_eq_norm]
  calc ‖_root_.cfc f (F p.1) p.2 - Polynomial.aeval (F p.1) q p.2‖ ≤ δ * ‖p.2‖ :=
        (_root_.cfc f (F p.1) - Polynomial.aeval (F p.1) q).le_of_opNorm_le h _
    _ ≤ δ * (‖v₀‖ + 1) := by gcongr; exact le_of_lt hp.2
    _ = ε / 2 := by rw [hδ]; field_simp
    _ < ε := half_lt_self hε

/-- Functions of a strongly continuous family are norm continuous if they are multiples of
`t ^ 2 - 1` and the squares are `1` up to a norm continuous family of compact operators. -/
theorem continuousAt_cfc (hk : ContinuousAt (fun z => F z * F z - 1) z₀)
    (hc : IsCompactOperator (F z₀ * F z₀ - 1 : V →L[ℂ] V)) :
    ContinuousAt (fun z => _root_.cfc (fun t => f t * (t * t - 1)) (F z)) z₀ := by
  refine ((hF.cfc hs hf).comp_of_isCompactOperator hk hc).congr (.of_forall fun z => ?_)
  have := hs z
  beta_reduce
  rw [cfc_mul _ _ _ (by fun_prop) (by fun_prop), cfc_sub _ _ _ (by fun_prop) (by fun_prop),
    cfc_mul _ _ _ (by fun_prop) (by fun_prop), cfc_id' ℝ (F z), cfc_const_one ℝ (F z)]
  rfl

end Calculus

/-- The vectors at one site span a dense subspace. -/
lemma _root_.FurtherNotions.Copies.dense_span_single {ι : Type*} [DecidableEq ι] :
    Dense (Submodule.span ℂ {f : Copies ι V | ∃ i v, Copies.single i v = f} : Set (Copies ι V)) :=
  fun f => mem_closure_of_tendsto
    (lp.hasSum_single (E := fun _ : ι => V) (p := 2) (by norm_num) f) (.of_forall fun s =>
      sum_mem fun i _ => Submodule.subset_span ⟨i, f i, rfl⟩)

/-- A strongly continuous family acts strongly continuously at every site. -/
lemma mapC {ι : Type*} (hA : StrongAt A z₀) :
    StrongAt (fun z => (Copies.mapC (A z) : Copies ι V' →L[ℂ] Copies ι W)) z₀ := by
  classical
  obtain ⟨C, hC⟩ := hA.exists_eventually_norm_le
  refine .of_dense (hC.mono fun z hz => (lp.norm_mapCLM_le 2 (fun _ : ι => A z) (norm_nonneg (A z))
    fun _ => le_rfl).trans hz) Copies.dense_span_single ?_
  rintro _ ⟨i, v, rfl⟩
  refine ((Copies.single i).continuous.continuousAt.comp (hA.apply (f := id) (g := fun _ => v)
    continuousAt_id continuousAt_const)).congr (.of_forall fun z => Copies.ext fun j => ?_)
  simp only [Function.comp, Copies.single_apply, Copies.mapC_apply, id]
  split_ifs <;> simp

end StrongAt

/-- A differentiable function that vanishes at `1` and `-1` is a multiple of `t ^ 2 - 1`. -/
lemma exists_eq_mul_of_eq_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h₁ : f 1 = 0)
    (h₂ : f (-1) = 0) : ∃ g : ℝ → ℝ, Continuous g ∧ f = fun t => g t * (t * t - 1) := by
  have h (t : ℝ) : f t = (t - 1) * dslope f 1 t := by
    simpa [h₁] using (sub_smul_dslope f 1 t).symm
  have h' (t : ℝ) : dslope f 1 t = (t + 1) * dslope (dslope f 1) (-1) t := by
    have h₀ : dslope f 1 (-1) = 0 := by
      have := h (-1)
      rw [h₂] at this
      linarith
    simpa [h₀] using (sub_smul_dslope (dslope f 1) (-1) t).symm
  refine ⟨dslope (dslope f 1) (-1), ?_, funext fun t => by rw [h, h']; ring⟩
  have hd : DifferentiableAt ℝ (dslope f 1) (-1) :=
    (differentiableAt_dslope_of_ne (by norm_num)).2 hf.differentiableAt
  have hc : ContinuousOn (dslope f 1) Set.univ :=
    (continuousOn_dslope Filter.univ_mem).2 ⟨hf.continuous.continuousOn, hf.differentiableAt⟩
  exact continuousOn_univ.1 ((continuousOn_dslope Filter.univ_mem).2 ⟨hc, hd⟩)

end FurtherNotions
