import Canon.Lemmas.Hyperbolic.FrameFlow.QuotientMeasure
import Canon.Lemmas.Hyperbolic.FrameFlow.UniformDerivative
import Canon.Lemmas.Hyperbolic.FrameFlow.Representation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-!
# The representation on mean-zero square-integrable functions of a compact quotient

For an invariant finite measure `ν` on a compact quotient `G ⧸ Γ`, translations act on the
orthogonal complement of the constants in `L²(ν)`; the smooth functions of mean zero form its core.
-/

noncomputable section

open MeasureTheory Matrix Complex Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.Elementwise ENNReal

namespace Hyperbolic.FrameFlow

variable {Γ : Subgroup G} [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]
  [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] (ν : Measure (G ⧸ Γ)) [IsFiniteMeasure ν]
  [SMulInvariantMeasure G (G ⧸ Γ) ν]

omit [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] in
lemma t2Space_quotient : T2Space (G ⧸ Γ) :=
  haveI : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  inferInstance

omit [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] in
lemma metrizableSpace_quotient : TopologicalSpace.MetrizableSpace (G ⧸ Γ) :=
  haveI := t2Space_quotient (Γ := Γ)
  haveI := secondCountableTopology_G
  haveI : SecondCountableTopology (G ⧸ Γ) :=
    (QuotientGroup.isQuotientMap_mk Γ).secondCountableTopology QuotientGroup.isOpenMap_coe
  inferInstance

omit [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] [IsFiniteMeasure ν] in
lemma measurePreserving_smul_inv (g : G) : MeasurePreserving (fun q : G ⧸ Γ => g⁻¹ • q) ν ν :=
  measurePreserving_smul g⁻¹ ν

/-- Translation by `g` on `L²`. -/
def translL2 (g : G) : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_smul_inv ν g)

lemma coeFn_translL2 (g : G) (f : Lp ℝ 2 ν) : translL2 ν g f =ᵐ[ν] fun q => f (g⁻¹ • q) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_smul_inv ν g)

lemma translL2_mul (g k : G) (f : Lp ℝ 2 ν) :
    translL2 ν (g * k) f = translL2 ν g (translL2 ν k f) := by
  refine Lp.ext ((coeFn_translL2 ν (g * k) f).trans ?_)
  have h2 := (measurePreserving_smul_inv ν g).quasiMeasurePreserving.ae_eq_comp
    (coeFn_translL2 ν k f)
  refine ((coeFn_translL2 ν g _).trans ?_).symm
  refine h2.trans (.of_forall fun q => ?_)
  simp [_root_.mul_inv_rev, mul_smul]

lemma translL2_one (f : Lp ℝ 2 ν) : translL2 ν 1 f = f := by
  refine Lp.ext ((coeFn_translL2 ν 1 f).trans (.of_forall fun q => ?_))
  simp

lemma continuous_translL2 (f : Lp ℝ 2 ν) : Continuous fun g => translL2 ν g f := by
  haveI := metrizableSpace_quotient (Γ := Γ)
  letI := TopologicalSpace.metrizableSpaceMetric (G ⧸ Γ)
  let c : G → C(G ⧸ Γ, G ⧸ Γ) := fun g => ⟨fun q => g⁻¹ • q, continuous_const_smul _⟩
  have hc : Continuous c := ContinuousMap.continuous_of_continuous_uncurry _
    (by exact continuous_fst.inv.smul continuous_snd)
  exact Continuous.compMeasurePreservingLp (g := c) continuous_const hc
    (fun g => measurePreserving_smul_inv ν g) ENNReal.ofNat_ne_top

/-- A continuous function in `L²`. -/
abbrev contToL2 : C(G ⧸ Γ, ℝ) →L[ℝ] Lp ℝ 2 ν := ContinuousMap.toLp 2 ν ℝ

/-- The constant function one in `L²`. -/
def oneL2 : Lp ℝ 2 ν := contToL2 ν 1

lemma translL2_contToL2 (g : G) (φ : smoothFunctions (G ⧸ Γ)) :
    translL2 ν g (contToL2 ν (toContMap φ)) = contToL2 ν (toContMap (translateSmooth g φ)) := by
  refine Lp.ext ((coeFn_translL2 ν g _).trans ?_)
  refine ((measurePreserving_smul_inv ν g).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν (toContMap φ))).trans ?_
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν (toContMap (translateSmooth g φ))).symm

lemma translL2_one_fun (g : G) : translL2 ν g (oneL2 ν) = oneL2 ν :=
  translL2_contToL2 ν g ⟨fun _ => 1, const_mem_smoothFunctions 1⟩

/-- The mean-zero part of `L²`. -/
def meanZeroL2 : Submodule ℝ (Lp ℝ 2 ν) := (Submodule.span ℝ {oneL2 ν})ᗮ

instance : CompleteSpace (meanZeroL2 ν) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

lemma mem_meanZeroL2 {f : Lp ℝ 2 ν} : f ∈ meanZeroL2 ν ↔ ⟪oneL2 ν, f⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

lemma translL2_mem (g : G) {f : Lp ℝ 2 ν} (hf : f ∈ meanZeroL2 ν) :
    translL2 ν g f ∈ meanZeroL2 ν := by
  rw [mem_meanZeroL2] at hf ⊢
  rw [← translL2_one_fun ν g, LinearIsometry.inner_map_map, hf]

/-- Translation on the mean-zero part. -/
def translMeanZero : G →* (meanZeroL2 ν ≃ₗᵢ[ℝ] meanZeroL2 ν) where
  toFun g :=
    { toFun := fun f => ⟨translL2 ν g f, translL2_mem ν g f.2⟩
      invFun := fun f => ⟨translL2 ν g⁻¹ f, translL2_mem ν g⁻¹ f.2⟩
      left_inv := fun f => Subtype.ext <| by
        show translL2 ν g⁻¹ (translL2 ν g f) = f
        rw [← translL2_mul, inv_mul_cancel, translL2_one]
      right_inv := fun f => Subtype.ext <| by
        show translL2 ν g (translL2 ν g⁻¹ f) = f
        rw [← translL2_mul, mul_inv_cancel, translL2_one]
      map_add' := fun f₁ f₂ => Subtype.ext (map_add _ _ _)
      map_smul' := fun c f => Subtype.ext (map_smul _ _ _)
      norm_map' := fun f => (translL2 ν g).norm_map f }
  map_one' := LinearIsometryEquiv.ext fun f => Subtype.ext (translL2_one ν f)
  map_mul' g k := LinearIsometryEquiv.ext fun f => Subtype.ext (translL2_mul ν g k f)

@[simp] lemma coe_translMeanZero (g : G) (f : meanZeroL2 ν) :
    (translMeanZero ν g f : Lp ℝ 2 ν) = translL2 ν g f := rfl

lemma continuous_translMeanZero (f : meanZeroL2 ν) : Continuous fun g => translMeanZero ν g f :=
  (continuous_translL2 ν f).subtype_mk _

/-- The smooth functions of mean zero. -/
def meanZeroSmooth : Submodule ℝ (smoothFunctions (G ⧸ Γ)) :=
  LinearMap.ker ((innerSL ℝ (oneL2 ν) ∘L contToL2 ν).toLinearMap ∘ₗ toContMap)

lemma mem_meanZeroSmooth {φ : smoothFunctions (G ⧸ Γ)} :
    φ ∈ meanZeroSmooth ν ↔ contToL2 ν (toContMap φ) ∈ meanZeroL2 ν := by
  rw [mem_meanZeroL2, meanZeroSmooth, LinearMap.mem_ker]; rfl

/-- The mean of a translate along a curve is constant, so its derivative has mean zero. -/
lemma derivLin_mem_of_curve (φ : smoothFunctions (G ⧸ Γ)) {c : ℝ → G}
    {X₀ : Matrix (Fin 2) (Fin 2) ℂ} (h0 : c 0 = 1)
    (hc : HasDerivAt (fun s => (c s : Matrix (Fin 2) (Fin 2) ℂ)) X₀ 0) :
    derivLin X₀ φ ∈ meanZeroSmooth ν := by
  rw [mem_meanZeroSmooth, mem_meanZeroL2]
  have h := ((innerSL ℝ (oneL2 ν) ∘L contToL2 ν).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_toContMap_translate φ h0 hc))
  have hconst : (fun s => (innerSL ℝ (oneL2 ν) ∘L contToL2 ν)
      (toContMap (translateSmooth (c s) φ))) = fun _ => ⟪oneL2 ν, contToL2 ν (toContMap φ)⟫ := by
    funext s
    show ⟪oneL2 ν, contToL2 ν (toContMap (translateSmooth (c s) φ))⟫ = _
    conv_lhs => rw [← translL2_contToL2, ← translL2_one_fun ν (c s), LinearIsometry.inner_map_map]
  rw [show ((innerSL ℝ (oneL2 ν) ∘L contToL2 ν) ∘ fun s => toContMap (translateSmooth (c s) φ)) =
    fun _ => ⟪oneL2 ν, contToL2 ν (toContMap φ)⟫ from hconst] at h
  exact h.unique (hasDerivAt_const _ _)

lemma det_one_add_hMat (a : ℂ) : (1 + a • hMat).det = 1 - a ^ 2 / 4 := by
  simp [hMat, det_fin_two]; ring

/-- A curve in the group with prescribed velocity. -/
lemma exists_curve (X₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ c : ℝ → G, c 0 = 1 ∧
      ∃ Y₀ : Matrix (Fin 2) (Fin 2) ℂ, X₀ = Y₀ + (X₀.trace / 2) • 1 ∧
        HasDerivAt (fun s => (c s : Matrix (Fin 2) (Fin 2) ℂ)) Y₀ 0 := by
  refine ⟨fun s => nrm (1 + s • X₀), by simp, X₀ - (X₀.trace / 2) • 1, by abel, ?_⟩
  have hA : HasDerivAt (fun s : ℝ => 1 + s • X₀) X₀ 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const X₀).const_add 1).congr_deriv (one_smul ℝ X₀)
  have hdet : HasDerivAt (fun s : ℝ => (1 + s • X₀).det) X₀.trace 0 := by
    have h : ∀ i j, HasDerivAt (fun s : ℝ => (1 + s • X₀) i j) (X₀ i j) 0 := fun i j => by
      exact hasDerivAt_pi.1 (hasDerivAt_pi.1 hA i) j
    have := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
    simp only [det_fin_two, trace_fin_two]
    simpa [one_apply] using! this
  have hs : HasDerivAt (fun s : ℝ => scaleFactor (1 + s • X₀)) (-(X₀.trace) / 2) 0 := by
    have := ((hdet.clog_real (by simp)).neg.div_const 2).cexp
    simpa [scaleFactor] using this
  have hprod := hs.smul hA
  have hev : (fun s => (nrm (1 + s • X₀) : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => scaleFactor (1 + s • X₀) • (1 + s • X₀) := by
    have hne : ∀ᶠ s : ℝ in 𝓝 0, (1 + s • X₀).det ≠ 0 :=
      hdet.continuousAt.eventually_ne (by simp)
    filter_upwards [hne] with s hs using coe_nrm hs
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  simp [scaleFactor]
  rw [neg_div, neg_smul, ← sub_eq_add_neg]

omit [CompactSpace (G ⧸ Γ)] [DiscreteTopology Γ] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] in
lemma derivLin_smul_one (a : ℂ) (φ : smoothFunctions (G ⧸ Γ)) :
    derivLin (a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) φ = 0 := by
  apply Subtype.ext
  funext q
  have h := hasFDerivAt_orbitFun φ.2 q one_mem_posDet
  have hline : HasDerivAt (fun s : ℝ => orbitFun (φ : G ⧸ Γ → ℝ) q
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + s • (a • 1)))
      (fderiv ℝ (orbitFun (φ : G ⧸ Γ → ℝ) q) 1 (a • 1)) 0 := by
    refine h.comp_hasDerivAt_of_eq (0 : ℝ) ?_ (by simp)
    simpa using! ((hasDerivAt_id (0 : ℝ)).smul_const
      (a • (1 : Matrix (Fin 2) (Fin 2) ℂ))).const_add 1
  have hev : (fun s : ℝ => orbitFun (φ : G ⧸ Γ → ℝ) q
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + s • (a • 1))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => (φ : G ⧸ Γ → ℝ) q := by
    have hc : Tendsto (fun s : ℝ => (s : ℂ) * a) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hc.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with s hs
    simp only [dist_zero_right] at hs
    set z := (s : ℂ) * a
    have hre : 0 < (1 + z).re := by
      have := abs_le.1 ((abs_re_le_norm z).trans hs.le)
      simp; linarith [this.1]
    have hne : 1 + z ≠ 0 := fun h0 => by simp [h0] at hre
    have harg : |arg (1 + z)| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hre)
    have hmat : (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • (a • 1) = (1 + z) • 1 := by
      rw [add_smul, one_smul, ← Complex.coe_smul, smul_smul]
    have hnrm : nrm ((1 + z) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      apply Subtype.ext
      have hd : ((1 + z) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = (1 + z) * (1 + z) := by
        simp [sq]
      rw [coe_nrm (hd ▸ mul_ne_zero hne hne), scaleFactor, hd, Complex.log_mul hne hne
        ⟨by linarith [(abs_lt.1 harg).1], by linarith [(abs_lt.1 harg).2]⟩, smul_smul,
        show -(Complex.log (1 + z) + Complex.log (1 + z)) / 2 = -Complex.log (1 + z) by ring,
        Complex.exp_neg, Complex.exp_log hne, inv_mul_cancel₀ hne, one_smul]
      rfl
    rw [orbitFun, hmat, hnrm, inv_one, one_smul]
  exact (hline.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const _ _)

lemma derivLin_mem (X₀ : Matrix (Fin 2) (Fin 2) ℂ) (φ : smoothFunctions (G ⧸ Γ)) :
    derivLin X₀ φ ∈ meanZeroSmooth ν := by
  obtain ⟨c, hc0, Y₀, hY, hc⟩ := exists_curve X₀
  rw [hY, map_add, LinearMap.add_apply, derivLin_smul_one, add_zero]
  exact derivLin_mem_of_curve ν φ hc0 hc

variable [ν.IsOpenPosMeasure]

/-- A mean-zero smooth function as a vector. -/
def smoothToL2 : meanZeroSmooth ν →ₗ[ℝ] meanZeroL2 ν where
  toFun φ := ⟨contToL2 ν (toContMap (φ : smoothFunctions (G ⧸ Γ))), (mem_meanZeroSmooth ν).1 φ.2⟩
  map_add' φ ψ := Subtype.ext (by simp)
  map_smul' r φ := Subtype.ext (by simp)

@[simp] lemma coe_smoothToL2 (φ : meanZeroSmooth ν) :
    (smoothToL2 ν φ : Lp ℝ 2 ν) = contToL2 ν (toContMap (φ : smoothFunctions (G ⧸ Γ))) := rfl

lemma smoothToL2_injective : Function.Injective (smoothToL2 ν) := fun φ ψ h => by
  have h' := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) ν (congrArg Subtype.val h)
  exact Subtype.ext (Subtype.ext (funext fun q => congrArg (fun f : C(G ⧸ Γ, ℝ) => f q) h'))

/-- The mean-zero smooth functions identified with their image. -/
def smoothEquiv : meanZeroSmooth ν ≃ₗ[ℝ] LinearMap.range (smoothToL2 ν) :=
  LinearEquiv.ofInjective (smoothToL2 ν) (smoothToL2_injective ν)

/-- The derived representation on the core. -/
def coreDeriv : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ]
    LinearMap.range (smoothToL2 ν) →ₗ[ℝ] LinearMap.range (smoothToL2 ν) where
  toFun X₀ := (smoothEquiv ν).toLinearMap ∘ₗ
    ((derivLin X₀).comp (meanZeroSmooth ν).subtype).codRestrict _ (fun φ => derivLin_mem ν X₀ φ) ∘ₗ
      (smoothEquiv ν).symm.toLinearMap
  map_add' X₀ Y₀ := LinearMap.ext fun v => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.add_apply,
      ← map_add]
    refine congrArg _ (Subtype.ext ?_)
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
    rfl
  map_smul' r X₀ := LinearMap.ext fun v => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.smul_apply,
      RingHom.id_apply, ← map_smul]
    refine congrArg _ (Subtype.ext ?_)
    simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul]
    rfl

lemma coreDeriv_smoothEquiv (X₀ : Matrix (Fin 2) (Fin 2) ℂ) (φ : meanZeroSmooth ν) :
    coreDeriv ν X₀ (smoothEquiv ν φ) = smoothEquiv ν ⟨derivLin X₀ φ, derivLin_mem ν X₀ φ⟩ := by
  show smoothEquiv ν _ = _
  congr 1
  apply Subtype.ext
  show derivLin X₀ (((smoothEquiv ν).symm (smoothEquiv ν φ) : meanZeroSmooth ν) :
    smoothFunctions (G ⧸ Γ)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma coe_coreDeriv (X₀ : Matrix (Fin 2) (Fin 2) ℂ) (φ : meanZeroSmooth ν) :
    (coreDeriv ν X₀ (smoothEquiv ν φ) : meanZeroL2 ν) =
      smoothToL2 ν ⟨derivLin X₀ φ, derivLin_mem ν X₀ φ⟩ := by
  rw [coreDeriv_smoothEquiv]; rfl

/-- Translation preserves the mean-zero smooth functions. -/
lemma translateSmooth_mem (g : G) (φ : meanZeroSmooth ν) :
    translateSmooth g (φ : smoothFunctions (G ⧸ Γ)) ∈ meanZeroSmooth ν := by
  rw [mem_meanZeroSmooth, ← translL2_contToL2]
  exact translL2_mem ν g ((mem_meanZeroSmooth ν).1 φ.2)

lemma translMeanZero_smoothEquiv (g : G) (φ : meanZeroSmooth ν) :
    translMeanZero ν g (smoothEquiv ν φ : meanZeroL2 ν) =
      (smoothEquiv ν ⟨_, translateSmooth_mem ν g φ⟩ : meanZeroL2 ν) :=
  Subtype.ext (translL2_contToL2 ν g φ)

lemma translMeanZero_mem (g : G) (v : meanZeroL2 ν) (hv : v ∈ LinearMap.range (smoothToL2 ν)) :
    translMeanZero ν g v ∈ LinearMap.range (smoothToL2 ν) := by
  obtain ⟨φ, hφ⟩ := (smoothEquiv ν).surjective ⟨v, hv⟩
  rw [show v = (smoothEquiv ν φ : meanZeroL2 ν) from (congrArg Subtype.val hφ).symm,
    translMeanZero_smoothEquiv]
  exact (smoothEquiv ν ⟨_, translateSmooth_mem ν g φ⟩).2

lemma coreDeriv_transl (g : G) (X₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (v : LinearMap.range (smoothToL2 ν)) :
    (coreDeriv ν X₀ ⟨translMeanZero ν g v, translMeanZero_mem ν g v v.2⟩ : meanZeroL2 ν) =
      translMeanZero ν g (coreDeriv ν (conjMat g⁻¹ X₀) v : meanZeroL2 ν) := by
  obtain ⟨φ, rfl⟩ := (smoothEquiv ν).surjective v
  have he : (⟨translMeanZero ν g (smoothEquiv ν φ : meanZeroL2 ν),
      translMeanZero_mem ν g _ (smoothEquiv ν φ).2⟩ : LinearMap.range (smoothToL2 ν)) =
      smoothEquiv ν ⟨_, translateSmooth_mem ν g φ⟩ :=
    Subtype.ext (translMeanZero_smoothEquiv ν g φ)
  rw [he, coreDeriv_smoothEquiv, coreDeriv_smoothEquiv, translMeanZero_smoothEquiv]
  refine congrArg (fun ψ => (smoothEquiv ν ψ : meanZeroL2 ν)) (Subtype.ext (Subtype.ext ?_))
  exact derivFun_translateFun g X₀ φ.1.2

lemma coreDeriv_bracket (X₀ Y₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (v : LinearMap.range (smoothToL2 ν)) :
    coreDeriv ν X₀ (coreDeriv ν Y₀ v) - coreDeriv ν Y₀ (coreDeriv ν X₀ v) =
      coreDeriv ν (X₀ * Y₀ - Y₀ * X₀) v := by
  obtain ⟨φ, rfl⟩ := (smoothEquiv ν).surjective v
  simp only [coreDeriv_smoothEquiv, ← map_sub]
  exact congrArg _ (Subtype.ext (Subtype.ext (derivFun_bracket X₀ Y₀ φ.1.2)))

lemma hasDerivAt_transl_core {c : ℝ → G} {X₀ : Matrix (Fin 2) (Fin 2) ℂ} (h0 : c 0 = 1)
    (hc : HasDerivAt (fun s => (c s : Matrix (Fin 2) (Fin 2) ℂ)) X₀ 0)
    (v : LinearMap.range (smoothToL2 ν)) :
    HasDerivAt (fun s => translMeanZero ν (c s) (v : meanZeroL2 ν))
      (coreDeriv ν X₀ v : meanZeroL2 ν) 0 := by
  obtain ⟨φ, rfl⟩ := (smoothEquiv ν).surjective v
  rw [coe_coreDeriv]
  have h := (contToL2 ν).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_toContMap_translate (φ : smoothFunctions (G ⧸ Γ)) h0 hc)
  have hsub : ∀ s, ((translMeanZero ν (c s) (smoothEquiv ν φ : meanZeroL2 ν) : meanZeroL2 ν) :
      Lp ℝ 2 ν) = contToL2 ν (toContMap (translateSmooth (c s) (φ : smoothFunctions (G ⧸ Γ)))) :=
    fun s => by
      rw [coe_translMeanZero, ← translL2_contToL2]; rfl
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  refine (Asymptotics.isBigO_of_le _ fun s => le_of_eq ?_).trans_isLittleO h
  rw [Submodule.coe_norm]
  simp only [Submodule.coe_sub, Submodule.coe_smul, hsub, coe_smoothToL2, Function.comp_apply]

/-- The curves of the four families and their velocities. -/
lemma hasDerivAt_curves (z : ℂ) :
    HasDerivAt (fun s => (flow s : Matrix (Fin 2) (Fin 2) ℂ)) hMat 0 ∧
    HasDerivAt (fun s => (rot s : Matrix (Fin 2) (Fin 2) ℂ)) (I • hMat) 0 ∧
    HasDerivAt (fun s : ℝ => (lower (s * z) : Matrix (Fin 2) (Fin 2) ℂ)) (z • fMat) 0 ∧
    HasDerivAt (fun s : ℝ => (upper (s * z) : Matrix (Fin 2) (Fin 2) ℂ)) (z • eMat) 0 := by
  have hexp : ∀ a : ℂ, HasDerivAt (fun s : ℝ => cexp (s * a)) a 0 := fun a => by
    simpa using ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const a).cexp
  have hlin : ∀ a : ℂ, HasDerivAt (fun s : ℝ => (s : ℂ) * a) a 0 := fun a => by
    simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const a
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  · fin_cases i <;> fin_cases j <;> simp [hMat, hasDerivAt_const]
    · simpa [mul_comm, div_eq_mul_inv] using hexp (2⁻¹)
    · simpa [mul_comm, div_eq_mul_inv] using hexp (-2⁻¹)
  · fin_cases i <;> fin_cases j <;> simp [hMat, hasDerivAt_const]
    · simpa [mul_assoc, div_eq_mul_inv] using hexp (I * 2⁻¹)
    · simpa [mul_assoc, div_eq_mul_inv] using hexp (-(I * 2⁻¹))
  · fin_cases i <;> fin_cases j <;> simp [fMat, hasDerivAt_const, hlin z]
  · fin_cases i <;> fin_cases j <;> simp [eMat, hasDerivAt_const, hlin z]

/-- The smooth representation on mean-zero functions, given density of the core. -/
def l2Rep (hdense : Dense (LinearMap.range (smoothToL2 ν) : Set (meanZeroL2 ν))) :
    SmoothRep (meanZeroL2 ν) where
  rep := translMeanZero ν
  continuous_rep := continuous_translMeanZero ν
  dom := LinearMap.range (smoothToL2 ν)
  rep_mem g v hv := translMeanZero_mem ν g v hv
  dense_dom := hdense
  deriv := coreDeriv ν
  deriv_rep g X₀ v := coreDeriv_transl ν g X₀ v
  deriv_lie := coreDeriv_bracket ν
  hasDerivAt_flow v := hasDerivAt_transl_core ν flow_zero (hasDerivAt_curves 0).1 v
  hasDerivAt_rot v := hasDerivAt_transl_core ν rot_zero (hasDerivAt_curves 0).2.1 v
  hasDerivAt_lower z v :=
    hasDerivAt_transl_core ν (c := fun s : ℝ => lower (s * z)) (by simp)
      (hasDerivAt_curves z).2.2.1 v
  hasDerivAt_upper z v :=
    hasDerivAt_transl_core ν (c := fun s : ℝ => upper (s * z)) (by simp)
      (hasDerivAt_curves z).2.2.2 v

end Hyperbolic.FrameFlow
