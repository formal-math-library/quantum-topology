/-
Smooth families of sections as smooth maps to the sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets

/-!
# Smooth families of sections of class `L²_1`

Smooth sections with support in one compact set which depend smoothly on finitely many parameters
are a smooth map from the parameters to the sections of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily.contDiff_jets`: the map is smooth.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily.isJet_iteratedDeriv`: its derivatives.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : MetricBundle T V} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → M → V}
  {K : Set M}

/-- Multiples of a section with a smooth function of the parameter. -/
theorem _root_.FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.isSmoothFamily_smul {φ : P → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {v : M → V} (hv : F.IsSmooth v) :
    F.IsSmoothFamily univ fun p x => φ p • v x :=
  fun k => ((hφ.contMDiff.comp contMDiff_fst).contMDiffOn.smul
    ((hv k).comp contMDiff_snd.contMDiffOn fun _ hz => hz.2)).congr fun _ _ => map_smul _ _ _

section Uniform

variable [FiniteDimensional ℝ P] (hf : F.IsSmoothFamily univ f) (hK : IsCompact K) (p₀ : P)
include hf hK

/-- The derivatives in the parameter vary little on a compact set. -/
private theorem eventually_norm_fderiv_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K,
      ‖_root_.fderiv ℝ (fun q => f q x) p - _root_.fderiv ℝ (fun q => f q x) p₀‖ ≤ ε := by
  refine hK.eventually_forall_of_forall_eventually fun x₀ _ => ?_
  set k := T.index x₀
  set D : P × M → P →L[ℝ] V := fun z => _root_.fderiv ℝ (fun q => F.read k (f q) z.2) z.1
  have hO : IsOpen ((univ : Set P) ×ˢ T.source k) := isOpen_univ.prod (T.isOpen_source k)
  have h1 : ContinuousOn D (univ ×ˢ T.source k) := continuousOn_clm_apply.2 fun w =>
    (contMDiffOn_fderiv_fst hO (hf k) w).continuousOn
  have hx₀ : (p₀, x₀) ∈ (univ : Set P) ×ˢ T.source k := ⟨mem_univ _, T.mem_source_index x₀⟩
  have h2 : ContinuousAt (fun z : P × M => ‖D z - D (p₀, z.2)‖) (p₀, x₀) := by
    have h3 := h1.continuousAt (hO.mem_nhds hx₀)
    refine (h3.sub (h3.comp_of_eq (f := fun z : P × M => (p₀, z.2)) ?_ rfl)).norm
    exact continuousAt_const.prodMk continuousAt_snd
  have h3 : ∀ᶠ z in 𝓝 (p₀, x₀), ‖D z - D (p₀, z.2)‖ < ε :=
    h2.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [h3] with z hz
  have h4 (p : P) : D (p, z.2) = (F.turn k z.2).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      _root_.fderiv ℝ (fun q => f q z.2) p :=
    (F.turn k z.2).toContinuousLinearEquiv.comp_fderiv
  rw [show D z = D (z.1, z.2) from rfl, h4, h4, ← ContinuousLinearMap.comp_sub] at hz
  exact ((F.turn k z.2).toLinearIsometry.norm_toContinuousLinearMap_comp).symm.trans_le hz.le

/-- A smooth family is differentiable in the parameter uniformly on a compact set. -/
private theorem eventually_norm_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K,
      ‖f p x - f p₀ x - _root_.fderiv ℝ (fun q => f q x) p₀ (p - p₀)‖ ≤ ε * ‖p - p₀‖ := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_norm_fderiv_sub_le hK p₀ hε)
  filter_upwards [Metric.ball_mem_nhds p₀ hδ] with p hp x hx
  exact (convex_ball p₀ δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun q _ => ((contDiffOn_univ.1 (hf.contDiffOn x)).differentiable (by simp)) q)
    (fun q hq => h q hq x hx) (Metric.mem_ball_self hδ) hp

end Uniform

omit [InnerProductSpace ℝ V] [TopologicalSpace M] in
/-- The derivatives in the parameter have support in the same set. -/
private theorem fderiv_eq_zero [NormedSpace ℝ V] (h0 : ∀ p, ∀ x ∉ K, f p x = 0) (w p : P) (x : M)
    (hx : x ∉ K) : _root_.fderiv ℝ (fun q => f q x) p w = 0 := by
  rw [show (fun q => f q x) = fun _ => 0 from funext fun q => h0 q x hx]
  simp

omit [InnerProductSpace ℝ V] [TopologicalSpace M] in
/-- The norm in `L²` of a function with support in a set of finite volume. -/
private theorem norm_le_of_forall_norm_le [MeasurableSpace M] {μ : Measure M} (hK : μ K ≠ ⊤)
    {u : Lp V 2 μ} {g : M → V} (hu : u =ᵐ[μ] g) (hg : ∀ x ∉ K, g x = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x ∈ K, ‖g x‖ ≤ c) : ‖u‖ ≤ (μ K ^ (2⁻¹ : ℝ)).toReal * c := by
  have h1 : eLpNorm g 2 μ ≤ μ K ^ (2⁻¹ : ℝ) * ENNReal.ofReal c := by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun x hx => by_contra fun h => hx (hg x h)]
    refine (eLpNorm_le_of_ae_bound (C := c) (ae_of_all _ fun x => ?_)).trans_eq (by simp)
    by_cases hx : x ∈ K
    · exact hc x hx
    · rwa [hg x hx, norm_zero]
  rw [Lp.norm_def, eLpNorm_congr_ae hu, ← ENNReal.toReal_ofReal hc0, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK)
    ENNReal.ofReal_ne_top) h1

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [I.Boundaryless]

/-- The derivative of the covariant derivative in the parameter. -/
private theorem fderiv_gradient (hf : F.IsSmoothFamily univ f) (w p : P) (x : M) :
    _root_.fderiv ℝ (fun q => F.gradient (f q) x) p w =
      F.gradient (fun y => _root_.fderiv ℝ (fun q => f q y) p w) x := by
  have h1 := ((contDiffOn_univ.1 ((hf.gradient isOpen_univ).contDiffOn x)).differentiable
    (by simp) p).hasFDerivAt
  refine PiLp.ext fun i => ?_
  have h2 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i).hasFDerivAt.comp p h1
  exact (congrArg (· w) h2.fderiv).symm.trans (hf.fderiv_deriv isOpen_univ (mem_univ p) w i x)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

omit [FiniteDimensional ℝ V] in
/-- The norm in `L²_1` of a smooth section with support in a compact set. -/
private theorem exists_norm_jet_le (F : MetricBundle T V) (hK : IsCompact K) : ∃ C : ℝ, 0 < C ∧
    ∀ (J : JetSpace T V) (w : M → V), F.IsJet J w → (∀ x ∉ K, w x = 0) → ∀ c, 0 ≤ c →
      (∀ x ∈ K, ‖w x‖ ≤ c) → (∀ x ∈ K, ‖F.gradient w x‖ ≤ c) → ‖J‖ ≤ C * c := by
  set m := (T.volume K ^ (2⁻¹ : ℝ)).toReal
  refine ⟨2 * m + 1, by positivity, fun J w hJ h0 c hc h1 h2 => ?_⟩
  have hs : tsupport w ⊆ K :=
    closure_minimal (fun y hy => by_contra fun hyK => hy (h0 y hyK)) hK.isClosed
  have h3 := norm_le_of_forall_norm_le hK.measure_lt_top.ne hJ.fst_ae_eq h0 hc h1
  have h4 := norm_le_of_forall_norm_le hK.measure_lt_top.ne hJ.snd_ae_eq
    (fun x hx => gradient_eq_zero_of_notMem_tsupport fun h => hx (hs h)) hc h2
  refine (norm_le_norm_fst_add_norm_snd J).trans ((add_le_add h3 h4).trans ?_)
  exact (by ring : m * c + m * c = 2 * m * c).trans_le
    (mul_le_mul_of_nonneg_right (by linarith) hc)

section Jets

variable (hf : F.IsSmoothFamily univ f) (hK : IsCompact K) (h0 : ∀ p, ∀ x ∉ K, f p x = 0)
include hf hK h0

/-- The members of the family are of class `L²_1`. -/
theorem exists_isJet (p : P) : ∃ J : F.jets, F.IsJet J.1 (f p) :=
  (hf.isSmooth (mem_univ p)).exists_isJet (HasCompactSupport.intro hK (h0 p))

variable [FiniteDimensional ℝ P]

/-- **The derivative of a family of sections of class `L²_1`.** -/
private theorem exists_hasFDerivAt {J : P → F.jets} (hJ : ∀ p, F.IsJet (J p).1 (f p)) :
    ∃ J' : P → P →L[ℝ] F.jets, (∀ p w, F.IsJet (J' p w).1
      fun x => _root_.fderiv ℝ (fun q => f q x) p w) ∧ ∀ p, HasFDerivAt J (J' p) p := by
  have h1 (w : P) := (hf.fderiv isOpen_univ w).exists_isJet hK (fderiv_eq_zero h0 w)
  choose L hL using h1
  let J' (p : P) : P →ₗ[ℝ] F.jets :=
    { toFun := fun w => L w p
      map_add' := fun w v => Subtype.ext <| (hL (w + v) p).eq <| by
        simp only [map_add]
        exact (hL w p).add (hL v p)
      map_smul' := fun c w => Subtype.ext <| (hL (c • w) p).eq <| by
        simp only [map_smul]
        exact (hL w p).smul c }
  refine ⟨fun p => (J' p).toContinuousLinearMap, fun p w => hL w p, fun p => ?_⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_jet_le F hK
  refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  filter_upwards [hf.eventually_norm_sub_le hK p (div_pos hc hC),
    (hf.gradient isOpen_univ).eventually_norm_sub_le hK p (div_pos hc hC)] with q h1 h2
  have h3 := ((hJ q).sub (hJ p)).sub (hL (q - p) p)
  refine (hb _ _ h3 (fun x hx => ?_) _ (by positivity) h1 fun x hx => ?_).trans_eq ?_
  · rw [h0 q x hx, h0 p x hx, fderiv_eq_zero h0 _ _ x hx, sub_zero, sub_zero]
  · refine (congrArg norm (PiLp.ext fun i => ?_)).trans_le (h2 x hx)
    rw [hf.fderiv_gradient]
    exact (deriv_sub (((hJ q).sub (hJ p)).isSmooth.isDiffAt x)
      ((hL (q - p) p).isSmooth.isDiffAt x)).trans (congrArg (· - _)
        (deriv_sub ((hJ q).isSmooth.isDiffAt x) ((hJ p).isSmooth.isDiffAt x)))
  · field_simp

/-- **A smooth family of sections** with support in a compact set is a smooth map to the sections of
class `L²_1`. -/
theorem contDiff_jets {J : P → F.jets} (hJ : ∀ p, F.IsJet (J p).1 (f p)) : ContDiff ℝ ∞ J := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing f J with
  | zero =>
    obtain ⟨J', -, h⟩ := hf.exists_hasFDerivAt hK h0 hJ
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => (h p).continuousAt)
  | succ m ih =>
    obtain ⟨J', hJ', h⟩ := hf.exists_hasFDerivAt hK h0 hJ
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨J', contDiff_clm_apply_iff.2 fun w =>
      ih (hf.fderiv isOpen_univ w) (fderiv_eq_zero h0 w) fun p => hJ' p w, h⟩

end Jets

/-- **The derivatives of a family with one parameter.** -/
theorem isJet_iteratedDeriv {f : ℝ → M → V} (hf : F.IsSmoothFamily univ f) (hK : IsCompact K)
    (h0 : ∀ r, ∀ x ∉ K, f r x = 0) {J : ℝ → F.jets} (hJ : ∀ r, F.IsJet (J r).1 (f r)) (m : ℕ)
    (r : ℝ) : F.IsJet (iteratedDeriv m J r).1 fun x => iteratedDeriv m (fun s => f s x) r := by
  induction m generalizing f J with
  | zero => simpa using hJ r
  | succ m ih =>
    obtain ⟨J', hJ', h⟩ := hf.exists_hasFDerivAt hK h0 hJ
    simp only [iteratedDeriv_succ']
    refine ih (hf.fderiv isOpen_univ 1) (fderiv_eq_zero h0 1) fun p => ?_
    rw [← fderiv_apply_one_eq_deriv, (h p).fderiv]
    exact hJ' p 1

end FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily
