import Canon.Lemmas.Hyperbolic.FrameFlow.L2Space
import Canon.Lemmas.Hyperbolic.FrameFlow.Periodisation
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convolution is a compact operator on `L²` of a compact quotient

For `ψ` continuous of compact support on `SL(2, ℂ)` the average `∫ ψ g • ρ (g⁻¹)` of translations
is an integral operator with a continuous kernel on the compact quotient, hence it is compact and
takes values in continuous functions. Consequently a translation-invariant vector of mean zero
vanishes, and almost invariant vectors are nearly in the range of a compact operator.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Hyperbolic.FrameFlow

section Kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The operator sending a vector to its inner products with a continuous family of vectors. -/
def innerFamily (κ : C(X, E)) : E →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun q => ⟪κ q, x⟫, κ.continuous.inner continuous_const⟩
      map_add' := fun x y => ContinuousMap.ext fun q => inner_add_right (κ q) x y
      map_smul' := fun c x => ContinuousMap.ext fun q => inner_smul_right (κ q) x c }
    ‖κ‖ fun x => (ContinuousMap.norm_le _ (by positivity)).2 fun q =>
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (κ.norm_coe_le_norm q) (norm_nonneg _))

@[simp] lemma innerFamily_apply (κ : C(X, E)) (x : E) (q : X) : innerFamily κ x q = ⟪κ q, x⟫ :=
  rfl

/-- Inner products with a continuous family over a compact space form a compact operator. -/
lemma isCompactOperator_innerFamily (κ : C(X, E)) : IsCompactOperator (innerFamily κ) := by
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 one_pos, ?_⟩
  let e := (ContinuousMap.isometryEquivBoundedOfCompact X ℝ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖κ‖)
    (isCompact_closedBall 0 ‖κ‖) _ ?_ ?_
  · rintro f q ⟨-, ⟨x, hx, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact ((innerFamily κ x).norm_coe_le_norm q).trans
      (((innerFamily κ).le_opNorm x).trans
        ((mul_le_mul (LinearMap.mkContinuous_norm_le _ (norm_nonneg κ) _) hx (norm_nonneg _)
          (norm_nonneg _)).trans (mul_one _).le))
  · intro q₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(κ.continuous.tendsto q₀).eventually (Metric.ball_mem_nhds _ hε)] with q hq f
    obtain ⟨f, -, ⟨x, hx, rfl⟩, rfl⟩ := f
    rw [mem_closedBall_zero_iff] at hx
    show dist ⟪κ q₀, x⟫ ⟪κ q, x⟫ < ε
    rw [dist_eq_norm, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans_lt ?_
    calc ‖κ q₀ - κ q‖ * ‖x‖ ≤ ‖κ q₀ - κ q‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ < ε := by rw [mul_one, ← dist_eq_norm, dist_comm]; exact hq

end Kernel

variable {Γ : Subgroup G}

/-- Right translation by an element of `Γ` does not change a periodisation. -/
lemma periodise_mul_right (Φ : G → ℝ) (γ₀ : Γ) :
    periodise Γ (fun g => Φ (g * γ₀)) = periodise Γ Φ := by
  funext q
  induction q using QuotientGroup.induction_on with
  | _ h =>
    rw [periodise_mk, periodise_mk, ← (Equiv.mulRight γ₀).tsum_eq fun γ : Γ => Φ (h * γ)]
    simp [mul_assoc]

/-- The kernel `(p, hΓ) ↦ ∑ γ, ψ (p γ h⁻¹)` of convolution by `ψ`. -/
def convKernel (Γ : Subgroup G) (ψ : G → ℝ) (q p : G ⧸ Γ) : ℝ :=
  Quotient.liftOn' q (fun h => periodise Γ (fun g => ψ (g * h⁻¹)) p) fun a b hab => by
    have hmem : a⁻¹ * b ∈ Γ := QuotientGroup.leftRel_apply.1 hab
    show periodise Γ (fun g => ψ (g * a⁻¹)) p = periodise Γ (fun g => ψ (g * b⁻¹)) p
    rw [← periodise_mul_right (fun g => ψ (g * b⁻¹)) ⟨a⁻¹ * b, hmem⟩]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

lemma convKernel_mk (ψ : G → ℝ) (h : G) (p : G ⧸ Γ) :
    convKernel Γ ψ (h : G ⧸ Γ) p = periodise Γ (fun g => ψ (g * h⁻¹)) p := rfl

variable [DiscreteTopology Γ]

lemma continuous_convKernel {ψ : G → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Continuous fun x : (G ⧸ Γ) × (G ⧸ Γ) => convKernel Γ ψ x.1 x.2 := by
  haveI := locallyCompactSpace_G
  have hπ : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk
  refine (hπ.prodMap hπ).isQuotientMap.continuous_iff.2 (continuous_iff_continuousAt.2 ?_)
  rintro ⟨h₀, u₀⟩
  obtain ⟨C₁, hC₁, hC₁n⟩ := exists_compact_mem_nhds h₀
  obtain ⟨C₂, hC₂, hC₂n⟩ := exists_compact_mem_nhds u₀
  have hK : IsCompact (tsupport ψ * C₁) := IsCompact.mul hs hC₁
  have hfin := finite_setOf_exists_mul_mem Γ hC₂ hK
  have hev : (fun x : G × G => ∑ γ ∈ hfin.toFinset, ψ (x.2 * γ * x.1⁻¹)) =ᶠ[𝓝 (h₀, u₀)]
      ((fun x : (G ⧸ Γ) × (G ⧸ Γ) => convKernel Γ ψ x.1 x.2) ∘
        Prod.map QuotientGroup.mk QuotientGroup.mk) := by
    filter_upwards [prod_mem_nhds hC₁n hC₂n] with x hx
    show _ = periodise Γ (fun g => ψ (g * x.1⁻¹)) (x.2 : G ⧸ Γ)
    rw [periodise_eq_sum (Φ := fun g => ψ (g * x.1⁻¹)) (s := hfin.toFinset)]
    intro γ hγ
    refine hfin.mem_toFinset.2 ⟨x.2, hx.2, ?_⟩
    have h' : x.2 * (γ : G) * x.1⁻¹ ∈ tsupport ψ := subset_tsupport ψ hγ
    simpa only [inv_mul_cancel_right] using Set.mul_mem_mul h' hx.1
  exact ((continuous_finsetSum _ fun γ _ => hψ.comp (by fun_prop)).continuousAt).congr hev

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {F : Set G}
  (ν : Measure (G ⧸ Γ)) [IsFiniteMeasure ν] [SMulInvariantMeasure G (G ⧸ Γ) ν]

/-- The kernel as a continuous family of continuous functions. -/
def convKernelMap {ψ : G → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    C(G ⧸ Γ, Lp ℝ 2 ν) :=
  (⟨contToL2 ν, (contToL2 ν).continuous⟩ : C(C(G ⧸ Γ, ℝ), Lp ℝ 2 ν)).comp
    (ContinuousMap.mk _ (continuous_convKernel hψ hs)).curry

/-- The average of translations weighted by `ψ`. -/
def smear (ψ : G → ℝ) (x : Lp ℝ 2 ν) : Lp ℝ 2 ν := ∫ g, ψ g • translL2 ν g⁻¹ x ∂μ

lemma integrable_smear {ψ : G → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (x : Lp ℝ 2 ν) : Integrable (fun g => ψ g • translL2 ν g⁻¹ x) μ := by
  haveI := secondCountableTopology_G
  exact (hψ.smul ((continuous_translL2 ν x).comp continuous_inv)).integrable_of_hasCompactSupport
    hs.smul_right

/-- Smearing as a continuous linear map. -/
def smearCLM {ψ : G → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := smear μ ν ψ
      map_add' := fun x y => by
        simp only [smear, map_add, smul_add]
        exact integral_add (integrable_smear μ ν hψ hs x) (integrable_smear μ ν hψ hs y)
      map_smul' := fun c x => by
        simp only [smear, map_smul, RingHom.id_apply, smul_comm (_ : ℝ) c, integral_smul] }
    (∫ g, |ψ g| ∂μ) fun x => by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, LinearIsometry.norm_map, integral_mul_const]
      rfl

/-- Smearing of a continuous function is pointwise convolution. -/
lemma inner_convKernelMap_contToL2 (hF : IsFundamentalDomain Γ.op F μ)
    (hν : ν = quotientMeasure μ Γ F) {ψ : G → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (f : C(G ⧸ Γ, ℝ)) (q : G ⧸ Γ) :
    ⟪convKernelMap ν hψ hs q, contToL2 ν f⟫ = ∫ g, ψ g * f (g • q) ∂μ := by
  haveI := locallyCompactSpace_G
  haveI := secondCountableTopology_G
  haveI := isMulRightInvariant_of_isHaarMeasure μ
  induction q using QuotientGroup.induction_on with
  | _ h =>
    have hk : Continuous fun g => ψ (g * h⁻¹) := hψ.comp (continuous_mul_const _)
    have hks : HasCompactSupport fun g => ψ (g * h⁻¹) :=
      hs.comp_homeomorph (Homeomorph.mulRight h⁻¹)
    show ⟪contToL2 ν _, contToL2 ν f⟫ = _
    rw [ContinuousMap.inner_toLp]
    simp only [conj_trivial, ContinuousMap.curry_apply, ContinuousMap.coe_mk, mul_comm (f _)]
    have hc : Continuous fun p : G ⧸ Γ => convKernel Γ ψ (h : G ⧸ Γ) p * f p :=
      ((continuous_convKernel hψ hs).comp (continuous_const.prodMk continuous_id)).mul f.continuous
    rw [hν, quotientMeasure, integral_map measurable_mk.aemeasurable hc.aestronglyMeasurable]
    simp only [convKernel_mk]
    rw [integral_periodise_mul μ hF hk hks f.continuous,
      ← integral_mul_right_eq_self (fun g => ψ (g * h⁻¹) * f (g : G ⧸ Γ)) h]
    simp only [mul_inv_cancel_right]
    rfl

lemma smearCLM_contToL2 (hF : IsFundamentalDomain Γ.op F μ) (hν : ν = quotientMeasure μ Γ F)
    {ψ : G → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) (f : C(G ⧸ Γ, ℝ)) :
    smearCLM μ ν hψ hs (contToL2 ν f) =
      contToL2 ν (innerFamily (convKernelMap ν hψ hs) (contToL2 ν f)) := by
  haveI := secondCountableTopology_G
  let m : G → C(G ⧸ Γ, ℝ) := fun g => f.comp ⟨fun q => g • q, continuous_const_smul g⟩
  have hm : Continuous m := ContinuousMap.continuous_of_continuous_uncurry _
    (by exact f.continuous.comp (continuous_fst.smul continuous_snd))
  have hint : Integrable (fun g => ψ g • m g) μ :=
    (hψ.smul hm).integrable_of_hasCompactSupport hs.smul_right
  have htr : ∀ g, translL2 ν g⁻¹ (contToL2 ν f) = contToL2 ν (m g) := fun g => by
    refine Lp.ext ((coeFn_translL2 ν g⁻¹ _).trans ?_)
    refine ((measurePreserving_smul_inv ν g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν f)).trans ?_
    refine EventuallyEq.trans ?_ (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν (m g)).symm
    exact Eventually.of_forall fun q => by simp [m]
  show smear μ ν ψ (contToL2 ν f) = _
  simp only [smear, htr, ← map_smul]
  rw [ContinuousLinearMap.integral_comp_comm _ hint]
  congr 1
  ext q
  rw [innerFamily_apply, inner_convKernelMap_contToL2 μ ν hF hν hψ hs f q,
    ← ContinuousMap.evalCLM_apply ℝ q, ← ContinuousLinearMap.integral_comp_comm _ hint]
  rfl

/-- Smearing is an integral operator. -/
lemma smearCLM_eq (hF : IsFundamentalDomain Γ.op F μ) (hν : ν = quotientMeasure μ Γ F)
    {ψ : G → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) (x : Lp ℝ 2 ν) :
    smearCLM μ ν hψ hs x = contToL2 ν (innerFamily (convKernelMap ν hψ hs) x) := by
  haveI := metrizableSpace_quotient (Γ := Γ)
  have hd : DenseRange (contToL2 ν : C(G ⧸ Γ, ℝ) →L[ℝ] Lp ℝ 2 ν) :=
    ContinuousMap.toLp_denseRange _ _ _ ENNReal.ofNat_ne_top
  exact hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
    (smearCLM_contToL2 μ ν hF hν hψ hs)

/-- Averages with mass one near the identity barely move almost invariant vectors. -/
lemma norm_smearCLM_sub_le {ψ : G → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (h0 : ∀ g, 0 ≤ ψ g) (h1 : ∫ g, ψ g ∂μ = 1) (x : Lp ℝ 2 ν) {δ : ℝ}
    (hx : ∀ g, ψ g ≠ 0 → ‖translL2 ν g⁻¹ x - x‖ ≤ δ) : ‖smearCLM μ ν hψ hs x - x‖ ≤ δ := by
  haveI := secondCountableTopology_G
  have hi := hψ.integrable_of_hasCompactSupport (μ := μ) hs
  have hxi : ∫ g, ψ g • x ∂μ = x := by rw [integral_smul_const, h1, one_smul]
  show ‖(∫ g, ψ g • translL2 ν g⁻¹ x ∂μ) - x‖ ≤ δ
  rw [show (∫ g, ψ g • translL2 ν g⁻¹ x ∂μ) - x =
    (∫ g, ψ g • translL2 ν g⁻¹ x ∂μ) - ∫ g, ψ g • x ∂μ by rw [hxi]]
  rw [← integral_sub (integrable_smear μ ν hψ hs x) (hi.smul_const x)]
  calc ‖∫ g, (ψ g • translL2 ν g⁻¹ x - ψ g • x) ∂μ‖ ≤ ∫ g, δ * ψ g ∂μ := by
        refine norm_integral_le_of_norm_le (hi.const_mul δ) (Eventually.of_forall fun g => ?_)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (h0 g), mul_comm]
        rcases eq_or_ne (ψ g) 0 with h | h
        · simp [h]
        · exact mul_le_mul_of_nonneg_right (hx g h) (h0 g)
    _ = δ := by rw [integral_const_mul, h1, mul_one]

lemma smearCLM_mem {ψ : G → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) {x : Lp ℝ 2 ν}
    (hx : x ∈ meanZeroL2 ν) : smearCLM μ ν hψ hs x ∈ meanZeroL2 ν := by
  rw [mem_meanZeroL2]
  show ⟪oneL2 ν, ∫ g, ψ g • translL2 ν g⁻¹ x ∂μ⟫ = 0
  rw [← integral_inner (integrable_smear μ ν hψ hs x)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun g => ?_)
  simp [real_inner_smul_right, (mem_meanZeroL2 ν).1 (translL2_mem ν g⁻¹ hx)]

omit [IsFiniteMeasure ν] in
/-- Bumps at the identity of mass one. -/
lemma exists_bump {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ ψ : G → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ g, 0 ≤ ψ g) ∧ ∫ g, ψ g ∂μ = 1 ∧
      ∀ g, ψ g ≠ 0 → g⁻¹ ∈ U := by
  haveI := locallyCompactSpace_G
  have hU' : (U⁻¹ : Set G) ∈ 𝓝 (1 : G) := inv_mem_nhds_one G hU
  obtain ⟨V, hVU, hVo, hV1⟩ := mem_nhds_iff.1 hU'
  obtain ⟨f, hf1, hf0, hfs, hfI⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) hVo.isClosed_compl (by simpa using hV1)
  have hpos : 0 < ∫ g, f g ∂μ := by
    refine f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfs
      (fun g => (hfI g).1) (x := 1) ?_
    rw [hf1 (mem_singleton _)]
    exact one_ne_zero
  refine ⟨fun g => (∫ g, f g ∂μ)⁻¹ * f g, continuous_const.mul f.continuous, hfs.mul_left,
    fun g => mul_nonneg (inv_nonneg.2 hpos.le) (hfI g).1, ?_, fun g hg => ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · by_contra hgU
    exact hg (by simp [hf0 (fun h => hgU (by simpa using hVU h) : g ∈ Vᶜ)])

/-- Almost invariant vectors of mean zero are near the range of a compact operator. -/
theorem exists_isCompactOperator_meanZero (hF : IsFundamentalDomain Γ.op F μ)
    (hν : ν = quotientMeasure μ Γ F) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ A : meanZeroL2 ν →L[ℝ] meanZeroL2 ν, IsCompactOperator A ∧
      ∀ (x : meanZeroL2 ν) (δ : ℝ), (∀ g ∈ U, ‖translMeanZero ν g x - x‖ ≤ δ) → ‖A x - x‖ ≤ δ := by
  obtain ⟨ψ, hψ, hs, h0, h1, hsU⟩ := exists_bump μ hU
  let B := (smearCLM μ ν hψ hs).comp (meanZeroL2 ν).subtypeL
  have hmem : ∀ x, B x ∈ meanZeroL2 ν := fun x => smearCLM_mem μ ν hψ hs x.2
  refine ⟨B.codRestrict (meanZeroL2 ν) hmem, ?_, fun x δ hx => ?_⟩
  · have h1 := ((isCompactOperator_innerFamily (convKernelMap ν hψ hs)).comp_clm
      (meanZeroL2 ν).subtypeL).clm_comp (contToL2 ν)
    have hc : IsCompactOperator B := by
      convert h1 using 1
      case e'_3 => rfl
      funext x
      exact smearCLM_eq μ ν hF hν hψ hs x
    exact hc.codRestrict hmem (Submodule.isClosed_orthogonal _)
  · show ‖smearCLM μ ν hψ hs (x : Lp ℝ 2 ν) - x‖ ≤ δ
    exact norm_smearCLM_sub_le μ ν hψ hs h0 h1 _ fun g hg => hx g⁻¹ (hsU g hg)

/-- Only the zero vector of mean zero is invariant under all translations. -/
theorem eq_zero_of_translMeanZero_eq [ν.IsOpenPosMeasure] (hF : IsFundamentalDomain Γ.op F μ)
    (hν : ν = quotientMeasure μ Γ F) {x : meanZeroL2 ν} (hx : ∀ g, translMeanZero ν g x = x) :
    x = 0 := by
  obtain ⟨ψ, hψ, hs, h0, h1, -⟩ := exists_bump μ (U := Set.univ) univ_mem
  set f := innerFamily (convKernelMap ν hψ hs) (x : Lp ℝ 2 ν) with hf
  have hxg : ∀ g, translL2 ν g (x : Lp ℝ 2 ν) = x := fun g => congrArg Subtype.val (hx g)
  have hxf : (x : Lp ℝ 2 ν) = contToL2 ν f := by
    rw [hf, ← smearCLM_eq μ ν hF hν hψ hs]
    have h := norm_smearCLM_sub_le μ ν hψ hs h0 h1 (x : Lp ℝ 2 ν) (δ := 0)
      fun g _ => by simp [hxg]
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm
  have hconst : ∀ q, f q = f ((1 : G) : G ⧸ Γ) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ h =>
      have h1 : translL2 ν h (contToL2 ν f) = contToL2 ν f := by rw [← hxf, hxg]
      have hae : (fun q : G ⧸ Γ => f (h⁻¹ • q)) =ᵐ[ν] f := by
        refine ((measurePreserving_smul_inv ν h).quasiMeasurePreserving.ae_eq_comp
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν f)).symm.trans ?_
        refine (coeFn_translL2 ν h _).symm.trans ?_
        rw [h1]
        exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν f
      have h2 := congrFun (((f.continuous.comp (continuous_const_smul _)).ae_eq_iff_eq ν
        f.continuous).1 hae) (h : G ⧸ Γ)
      simpa [MulAction.Quotient.smul_coe] using h2.symm
  have hc : contToL2 ν f = f ((1 : G) : G ⧸ Γ) • oneL2 ν := by
    rw [oneL2, ← map_smul]
    exact congrArg _ (ContinuousMap.ext fun q => by simp [hconst q])
  refine Subtype.ext ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  show ⟪(x : Lp ℝ 2 ν), (x : Lp ℝ 2 ν)⟫ = 0
  nth_rw 1 [hxf]
  rw [hc]
  rw [real_inner_smul_left, (mem_meanZeroL2 ν).1 x.2, mul_zero]

end Hyperbolic.FrameFlow
