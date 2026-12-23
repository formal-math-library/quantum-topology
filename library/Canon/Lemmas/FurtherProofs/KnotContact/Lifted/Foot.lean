/-
The distance from the zero section of the cotangent bundle of the sphere along discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.Maximum
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Flow
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricCurve

/-!
# The length of covectors of the sphere along discs

For the lift of the structure of the round sphere the square of the length of the covectors of the
sphere is subharmonic along discs.

## Main result

* `KnotContact.leviForm_norm_sq_foot_nonneg`
-/

open Set Filter Topology FloerAnalysis HolomorphicCurve
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {x : Phase} {v w : Space} (σ τ : ℝ)

theorem fderiv_foot_frameVector (hx : x.2 ≠ 0) (hv : ⟪direction x, v⟫ = 0)
    (hw : ⟪direction x, w⟫ = 0) : fderiv ℝ foot x (frameVector x σ τ v w) =
      v - level x • w - ⟪x.1, w⟫ • direction x := by
  have he := (contDiffAt_of_snd_ne_zero contDiffOn_direction hx).differentiableAt (by simp)
  have hz := (contDiffAt_of_snd_ne_zero contDiffOn_level hx).differentiableAt (by simp)
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub (hz.hasFDerivAt.smul he.hasFDerivAt)
  rw [show foot = Prod.fst - level • direction from rfl, h.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', fderiv_direction_frameVector σ τ hx hw,
    fderiv_level_frameVector σ τ hx hv hw]
  rw [frameVector]
  module

theorem fderiv_norm_sq_foot (hx : x.2 ≠ 0) (X : Phase) :
    fderiv ℝ (fun y => ‖foot y‖ ^ 2) x X = 2 * ⟪foot x, fderiv ℝ foot x X⟫ := by
  rw [((contDiffAt_of_snd_ne_zero contDiffOn_foot hx).differentiableAt
    (by simp)).hasFDerivAt.norm_sq.fderiv]
  simp

/-- The differential of `‖foot‖²` after the structure. -/
theorem fderiv_norm_sq_foot_flowStructure (hx : x.2 ≠ 0) (X : Phase) :
    fderiv ℝ (fun y => ‖foot y‖ ^ 2) x (flowStructure x X) =
      2 * ⟪foot x, fderiv ℝ direction x X⟫ := by
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
  have h1 : ⟪direction x, (1 + level x ^ 2) • w - level x • v⟫ = 0 := by
    simp [inner_sub_right, real_inner_smul_right, hv, hw]
  have h2 : ⟪direction x, level x • w - v⟫ = 0 := by
    simp [inner_sub_right, real_inner_smul_right, hv, hw]
  have h3 : ⟪foot x, direction x⟫ = 0 := (real_inner_comm _ _).trans (inner_direction_foot hx)
  rw [fderiv_norm_sq_foot hx, flowStructure_frameVector hx _ _ hv hw,
    fderiv_foot_frameVector _ _ hx h1 h2, fderiv_direction_frameVector _ _ hx hw, inner_sub_right,
    real_inner_smul_right _ (direction x), h3, mul_zero, sub_zero]
  congr 2
  module

/-- **The length of covectors of the sphere is subharmonic** for the lift of the round structure. -/
theorem leviForm_norm_sq_foot_nonneg {J : Phase → Phase →L[ℝ] Phase} (hx : x.2 ≠ 0)
    (hJ : J =ᶠ[𝓝 x] flowStructure) (X : Phase) : 0 ≤ leviForm J (fun y => ‖foot y‖ ^ 2) x X := by
  have hf := (contDiffAt_of_snd_ne_zero contDiffOn_foot hx).differentiableAt (by simp)
  have he : ContDiffAt ℝ 2 direction x :=
    mod_cast contDiffAt_infty.1 (contDiffAt_of_snd_ne_zero contDiffOn_direction hx) 2
  have hE (X : Phase) : (fun y => fderiv ℝ (fun y => ‖foot y‖ ^ 2) y (J y X)) =ᶠ[𝓝 x]
      fun y => 2 * ⟪foot y, dirDeriv X direction y⟫ := by
    filter_upwards [hJ, (isOpen_ne.preimage continuous_snd).mem_nhds hx] with y hy hy0
    rw [hy, fderiv_norm_sq_foot_flowStructure hy0, dirDeriv]
  have hD (X : Phase) := (hf.hasFDerivAt.inner ℝ ((contDiffAt_dirDeriv (e := X) (m := 1) he
    (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).const_mul 2
  have hs (ξ : Phase) : fderiv ℝ (dirDeriv X direction) x ξ =
      fderiv ℝ (dirDeriv ξ direction) x X := dirDeriv_comm he
  rw [leviForm, (hE _).fderiv_eq, (hE _).fderiv_eq, (hD _).fderiv, (hD _).fderiv, hJ.eq_of_nhds]
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
  have h1 : ⟪direction x, (1 + level x ^ 2) • w - level x • v⟫ = 0 := by
    simp [inner_sub_right, real_inner_smul_right, hv, hw]
  have h2 : ⟪direction x, level x • w - v⟫ = 0 := by
    simp [inner_sub_right, real_inner_smul_right, hv, hw]
  have h3 : 0 ≤ 2 * (‖w‖ ^ 2 + ‖v - level x • w‖ ^ 2) := by positivity
  refine h3.trans_eq ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, dirDeriv, hs, smul_eq_mul]
  rw [flowStructure_frameVector hx _ _ hv hw]
  rw [fderiv_foot_frameVector _ _ hx h1 h2, fderiv_foot_frameVector _ _ hx hv hw,
    fderiv_direction_frameVector _ _ hx hw, fderiv_direction_frameVector _ _ hx h2]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hv, hw, real_inner_comm v w]
  ring

theorem norm_sq_foot_add (hx : x.2 ≠ 0) : ‖foot x‖ ^ 2 + level x ^ 2 = ‖x.1‖ ^ 2 := by
  rw [foot, norm_sub_sq_real, norm_smul, norm_direction hx, inner_smul_right, ← level, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

theorem norm_foot_le (hx : x.2 ≠ 0) : ‖foot x‖ ≤ ‖x.1‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by linarith [norm_sq_foot_add hx, sq_nonneg (level x)])

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- **Discs stay near the zero section of the cotangent bundle of the sphere**, if the structure is
the lift of the round one away from it. -/
theorem LinkDisc.norm_foot_le (D : LinkDisc K p J) {R : ℝ} (hK : ∀ s, ‖K 0 s‖ ≤ R) (hp : ‖p‖ ≤ R)
    (hJ : ∀ z ∈ puncturedHalf D.puncture, R < ‖foot (D.toFun z)‖ →
      J =ᶠ[𝓝 (D.toFun z)] flowStructure) :
    ∀ z ∈ puncturedHalf D.puncture, ‖foot (D.toFun z)‖ ≤ R := by
  obtain ⟨w, hc, hw, hi, hlim⟩ := D.exists_continuousOn_quadricPoint
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  set g : (Fin 3 → ℂ) → ℝ := fun w => ‖imaginaryPart w‖ ^ 2 with hg
  have hgc : Continuous g := by
    refine (Continuous.norm ?_).pow 2
    exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  have hgf (x : Phase) : g (quadricPoint x) = ‖foot x‖ ^ 2 := by
    simp only [hg, imaginaryPart_quadricPoint]
  have hstart (c : LinkChord K p) : g (quadricPoint c.start) ≤ R ^ 2 := by
    rw [hgf]
    refine pow_le_pow_left₀ (norm_nonneg _) ((KnotContact.norm_foot_le ?_).trans ?_) 2
    · exact norm_ne_zero_iff.1 (c.norm_start ▸ one_ne_zero)
    · rcases c.start_mem with ⟨s, hs, -⟩ | ⟨h, -⟩
      exacts [hs.symm ▸ hK s, h.symm ▸ hp]
  have hpos : {z : ℂ | 0 < z.im} ⊆ puncturedHalf D.puncture := fun z hz =>
    ⟨le_of_lt hz, fun i e => by simp [e] at hz⟩
  have hΩ : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hF : ContDiffOn ℝ ∞ (fun y => ‖foot y‖ ^ 2) {x : Phase | x.2 ≠ 0} :=
    contDiffOn_foot.norm_sq ℝ
  have hU : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have hu : MapsTo D.toFun {z | 0 < z.im} {x : Phase | x.2 ≠ 0} := fun z hz =>
    D.fibre_ne_zero z (hpos hz)
  have hG : EqOn (fun z => g (w z)) (fun z => ‖foot (D.toFun z)‖ ^ 2) {z | 0 < z.im} :=
    fun z hz => by simp only [hw z (hpos hz), hgf]
  have hb (s : ℝ) : g (w s) ≤ R ^ 2 := by
    by_cases h : ∃ i, s = D.puncture i
    · obtain ⟨i, rfl⟩ := h
      rw [hi]
      exact hstart _
    · have h1 : (s : ℂ) ∈ puncturedHalf D.puncture :=
        ⟨by simp, fun i e => h ⟨i, by exact_mod_cast e⟩⟩
      rw [hw _ h1, hgf]
      refine pow_le_pow_left₀ (norm_nonneg _) ((KnotContact.norm_foot_le
        (D.fibre_ne_zero _ h1)).trans ?_) 2
      rcases D.boundary s fun i e => h ⟨i, e⟩ with ⟨-, t, ht, -⟩ | ⟨h, -⟩
      exacts [ht.symm ▸ hK t, h.symm ▸ hp]
  have hsub : EmbeddedContact.IsSubharmonicOn (fun z => g (w z))
      ({z | 0 < z.im} ∩ {z | R ^ 2 < g (w z)}) := by
    have h1 : ContDiffOn ℝ ∞ (fun z => g (w z)) {z | 0 < z.im} :=
      (hF.comp D.isHolomorphicOn.1 hu).congr hG
    refine ⟨(contDiffOn_infty.1 h1 2).mono inter_subset_left, fun z hz =>
      ⟨0, 0, continuousAt_const, continuousAt_const, ?_⟩⟩
    have h2 : IsOpen ({z | 0 < z.im} ∩ {z | R ^ 2 < g (w z)}) :=
      h1.continuousOn.isOpen_inter_preimage hΩ isOpen_Ioi
    filter_upwards [h2.mem_nhds hz] with v hv
    have h3 : (fun z => g (w z)) =ᶠ[𝓝 v] fun z => ‖foot (D.toFun z)‖ ^ 2 :=
      hG.eventuallyEq_of_mem (hΩ.mem_nhds hv.1)
    have h4 (e : ℂ) := (dirDeriv_congr (e := e) (dirDeriv_congr (e := e) h3)).eq_of_nhds
    have h5 := D.isHolomorphicOn.complexLaplacian_comp hΩ hU hu D.cylindrical.contDiffOn
      D.cylindrical.apply_apply hF hv.1
    have h6 : R < ‖foot (D.toFun v)‖ := by
      have := hv.2
      rw [mem_ofPred_eq, h3.eq_of_nhds] at this
      exact (pow_lt_pow_iff_left₀ hR (norm_nonneg _) two_ne_zero).1 this
    simp only [Pi.zero_apply, zero_mul, add_zero, EmbeddedContact.complexLaplacian, h4] at h5 ⊢
    rw [h5]
    exact leviForm_norm_sq_foot_nonneg (hu hv.1) (hJ v (hpos hv.1) h6) _
  intro z hz
  have h1 := le_of_isSubharmonicOn (hgc.comp_continuousOn hc) (hstart _)
    (hgc.continuousAt.tendsto.comp hlim) hb hsub hz.1
  simp only [Function.comp_apply] at h1
  rw [hw z hz, hgf] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 h1

end KnotContact

end
