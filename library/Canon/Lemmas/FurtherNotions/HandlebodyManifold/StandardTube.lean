/-
A half tube through a 1-handle is the standard one near a point of its core.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.DumbbellChart
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OneHandleRegion
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TubeGerm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Half tubes through a 1-handle

Let a half tube `T` run through a 1-handle in such a way that its band is the radial one over a
curve `γ` of the sphere around the foot.  After a rotation of the foot the standard half tube
`modelTube` starts at the same point in the same direction, so `T` may be replaced by a half tube
`T'` with the same core and the same direction of the band that agrees with the standard one near a
point of the core.

## Main results

* `FurtherNotions.RelativeHandlebody.IsOneHandleAttachment.exists_standardTube`: the half tube `T'`.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The derivative of a map of the half-space along a curve. -/
theorem hasDerivAt_along_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    [NeZero n] {κ : EuclideanHalfSpace n → V} {c : ℝ → EuclideanHalfSpace n}
    {c' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hκ : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, V) κ (c t))
    (hc : HasDerivAt (fun t => (c t).1) c' t) :
    HasDerivAt (fun t => κ (c t)) (mfderiv (𝓡∂ n) 𝓘(ℝ, V) κ (c t) c') t := by
  have h1 := hκ.hasMFDerivAt.2
  rw [show extChartAt (𝓡∂ n) (c t) (c t) = (c t).1 by simp [chartAt_self_eq]] at h1
  have h2 := h1.comp_hasDerivWithinAt (s := univ) t hc.hasDerivWithinAt
    fun s _ => mem_range_self (c s)
  rw [hasDerivWithinAt_univ] at h2
  refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simpa [writtenInExtChartAt, chartAt_self_eq] using congrArg κ ((𝓡∂ n).left_inv (c s)).symm

/-- An orthonormal pair of vectors of space is the image of the first two basis vectors under an
isometry. -/
theorem exists_linearIsometryEquiv_space {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = (0 : ℝ)) : ∃ A : Space ≃ₗᵢ[ℝ] Space,
      A (EuclideanSpace.single 0 1) = u ∧ A (EuclideanSpace.single 1 1) = v := by
  have h : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![u, v, 0]) := by
    have h0 : ∀ i ∈ ({0, 1} : Set (Fin 3)), i = 0 ∨ i = 1 := fun i hi => hi
    constructor
    · rintro ⟨i, hi⟩
      rcases h0 i hi with h | h <;> simp [h, hu, hv]
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij' : i ≠ j := fun h => hij (Subtype.ext h)
      rcases h0 i hi with h | h <;> rcases h0 j hj with h' | h' <;>
        simp_all [real_inner_comm]
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr.symm, ?_, ?_⟩
  · simpa using hb 0 (by simp)
  · simpa using hb 1 (by simp)

/-! ### The core of the standard half tube in the foot -/

/-- The place of the core of the standard half tube on its ray in the foot, on the scale where the
radius `2 ^ (4 * s)` is at `s`. -/
def coreTime (s : ℝ) : ℝ :=
  Real.logb 16 ((4 * 16 ^ s + 1) / (16 ^ s + 4))

/-- The radius of the core of the standard half tube. -/
theorem two_rpow_coreTime (s : ℝ) :
    (2 : ℝ) ^ (4 * coreTime s) = (4 * 16 ^ s + 1) / (16 ^ s + 4) := by
  have h : (0 : ℝ) < 16 ^ s := by positivity
  rw [coreTime, Real.rpow_mul (by norm_num), show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

/-- The core starts at the half-sphere of radius `1`. -/
theorem coreTime_zero : coreTime 0 = 0 := by norm_num [coreTime]

/-- The core is no faster than the scale of the radii. -/
theorem abs_coreTime_le (s : ℝ) : |coreTime s| ≤ |s| := by
  rw [coreTime]
  have h1 : (0 : ℝ) < 16 ^ s := by positivity
  have h2 : Real.logb 16 (16 ^ s) = s := Real.logb_rpow (by norm_num) (by norm_num)
  rcases le_total 0 s with hs | hs
  · have h3 : (1 : ℝ) ≤ 16 ^ s := Real.one_le_rpow (by norm_num) hs
    rw [abs_of_nonneg hs, abs_of_nonneg (Real.logb_nonneg (by norm_num)
      ((one_le_div (by positivity)).2 (by linarith)))]
    refine (Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_).trans_eq h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have h3 : (16 : ℝ) ^ s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hs
    rw [abs_of_nonpos hs, abs_of_nonpos (Real.logb_nonpos (by norm_num) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith))), neg_le_neg_iff]
    refine h2.symm.le.trans (Real.logb_le_logb_of_le (by norm_num) h1 ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- The core is continuous at the start. -/
theorem tendsto_coreTime : Tendsto coreTime (𝓝 0) (𝓝 0) :=
  squeeze_zero_norm abs_coreTime_le (by simpa using continuous_abs.tendsto (0 : ℝ))

/-- The core runs outwards. -/
theorem deriv_coreTime_pos : 0 < deriv coreTime 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (16 : ℝ) ^ s) (Real.log 16) 0 := by
    simpa using (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 16) 0).hasDerivAt
  have h2 := (((h1.const_mul 4).add_const 1).div (h1.add_const 4) (by norm_num)).log (by norm_num)
  have h3 : HasDerivAt coreTime _ 0 := h2.div_const (Real.log 16)
  have h4 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  rw [h3.deriv]
  refine div_pos ?_ h4
  norm_num
  linarith

/-- The core of the standard half tube runs along a ray of the foot. -/
theorem modelFootDiffeomorph_symm_modelTube_zero (s : ℝ) :
    (modelFootDiffeomorph false).symm (modelTube s ⟨0, le_rfl⟩) =
      behind ((2 : ℝ) ^ (4 * coreTime s) • EuclideanSpace.single 0 1) 0 := by
  refine (modelFootDiffeomorph false).toEquiv.symm_apply_eq.2 ?_
  change _ = modelFoot false _
  rw [two_rpow_coreTime]
  have h : (0 : ℝ) < 16 ^ s := by positivity
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [modelTube, beside, modelFoot, behind, split]
  field_simp
  ring

/-- The coordinates of the first foot. -/
theorem modelFootDiffeomorph_symm_false (x : EuclideanHalfSpace 4) :
    ((modelFootDiffeomorph false).symm x).1 =
      !₂[15 / 8 * x.1 0, 17 / 8 + 15 / 8 * x.1 1, 15 / 8 * x.1 2, 15 / 8 * x.1 3] := by
  change !₂[_, _, _, _] = _
  simp

/-- Beside the core the standard half tube starts in the direction of the band. -/
theorem hasDerivAt_modelFootDiffeomorph_symm_modelTube (s : ℝ) :
    HasDerivAt (fun t : ℝ => ((modelFootDiffeomorph false).symm
        (modelTube s ⟨!₂[0, t, 0], le_rfl⟩)).1)
      (EuclideanSpace.single 2 (30 * 16 ^ s / (16 ^ s + 4) ^ 2 : ℝ)) 0 := by
  set E : ℝ := 16 ^ s / 4 with hE
  have h : 0 < E := by positivity
  have hq : ∀ t : ℝ, (E + 1) ^ 2 + t ^ 2 * (E - 1) ^ 2 ≠ 0 := fun t => by positivity
  have hd : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hD := (hd.mul_const ((E - 1) ^ 2)).const_add ((E + 1) ^ 2)
  have h1 := ((((hd.const_add 1).mul_const (E ^ 2 - 1)).div hD (hq 0)).const_mul (15 / 8)).const_add
    (17 / 8)
  have h2 := ((((hasDerivAt_const (0 : ℝ) (4 * E)).div hD (hq 0)).mul (hasDerivAt_id 0)).const_mul
    (15 / 8))
  refine (((h1.smul_const (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))).add
    (h2.smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))).congr_of_eventuallyEq
    (.of_forall fun t => ?_)).congr_deriv ?_
  · have hn : ‖!₂[0, t, 0]‖ ^ 2 = t ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    ext i
    rw [modelFootDiffeomorph_symm_false]
    fin_cases i <;> simp [modelTube, beside, hn, ← hE]
  · ext i
    fin_cases i <;> simp
    rw [hE]
    field_simp
    ring

/-! ### The change of coordinates -/

section Germ

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace (EuclideanHalfSpace 4) B']
  {β : Bool → EuclideanHalfSpace 4 → B} {g : B → B'}

/-- Two local diffeomorphisms with a common value differ by a local diffeomorphism. -/
theorem exists_coordinateChange {P : EuclideanHalfSpace 4 → B'} {x : EuclideanHalfSpace 4}
    (hP : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ P x) {q : ℝ × EuclideanHalfSpace 3 → B'}
    {o : ℝ × EuclideanHalfSpace 3}
    (hq : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q o) (e : P x = q o) :
    ∃ κ : EuclideanHalfSpace 4 → ℝ × EuclideanHalfSpace 3,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ∞ κ x ∧ κ x = o ∧
      (∀ᶠ v in 𝓝 x, q (κ v) = P v) ∧ ∀ᶠ y in 𝓝 o, ∀ v, P v = q y → κ v = y := by
  have hK : ∀ᶠ y in 𝓝 o, hq.localInverse (q y) = y := hq.localInverse_eventuallyEq_left
  refine ⟨fun v => hq.localInverse (P v), hP.comp _ _ ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact hq.localInverse_isLocalDiffeomorphAt
  · exact (congrArg hq.localInverse e).trans hK.self_of_nhds
  · refine hP.contMDiffAt.continuousAt.eventually (p := fun z => q (hq.localInverse z) = z) ?_
    rw [e]
    exact hq.localInverse_eventuallyEq_right
  · filter_upwards [hK] with y hy v hv
    rw [hv, hy]

namespace IsOneHandleAttachment

variable (h : IsOneHandleAttachment β g)

include h

/-- The half-shell of a foot is mapped to the new manifold by a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_shell {b : Bool} {v : EuclideanHalfSpace 4} (hv : v ∈ halfShell) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun v => g (β b v)) v :=
  (h.foot_isLocalDiffeomorphAt b v hv.2.le).comp _ _
    (h.isLocalDiffeomorphAt _ (h.apply_notMem_footCores b hv))

/-- The half-shell of a foot is embedded in the new manifold. -/
theorem injOn_shell (b : Bool) : InjOn (fun v => g (β b v)) halfShell := fun v hv w hw e => by
  obtain e | ⟨c, u, hu, e, e'⟩ := (h.eq_iff _ (h.apply_notMem_footCores b hv) _
    (h.apply_notMem_footCores b hw)).1 e
  · exact (h.foot_injective b b v w hv.2.le hw.2.le e).2
  · have h1 := (h.foot_injective _ _ _ _ hv.2.le hu.2.le e).1
    have h2 := (h.foot_injective _ _ _ _ hw.2.le (halfInvert_mem_halfShell hu).2.le e').1
    exact absurd (h1.symm.trans h2) (by simp)

end IsOneHandleAttachment

/-- The half tube over the real line. -/
theorem IsHalfTubeFamily.isLocalDiffeomorph_unrolled {T : Circle × EuclideanHalfSpace 3 → B'}
    (hT : IsHalfTubeFamily fun _ : Fin 1 => T) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 4) ∞
      fun q : ℝ × EuclideanHalfSpace 3 => T (Circle.exp (2 * Real.pi * q.1), q.2) := fun q =>
  (((Manifold.isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne').prodMap
    (Diffeomorph.refl (𝓡∂ 3) (EuclideanHalfSpace 3) ∞).isLocalDiffeomorph) q).comp _ _
    (hT.isLocalDiffeomorph 0 _)

/-- The band of a half tube beside a point of the core. -/
theorem contMDiff_band : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ (M' := EuclideanHalfSpace 3)
    fun t => ⟨!₂[0, t, 0], le_rfl⟩ :=
  isSmoothDomain_halfSpace.contMDiff_of_comp (ContDiff.contMDiff
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop))

/-- The points of the half-shell on a ray of the boundary. -/
theorem behind_pow_mem_halfShell {p : Space} (hp : ‖p‖ = 1) {s : ℝ} (hs : |s| < 1 / 4) :
    behind ((2 : ℝ) ^ (4 * s) • p) 0 ∈ halfShell := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have h3 : ‖(behind ((2 : ℝ) ^ (4 * s) • p) 0).1‖ = 2 ^ (4 * s) := by
    rw [norm_behind_zero, norm_smul, hp, mul_one, Real.norm_of_nonneg (by positivity)]
  constructor <;> rw [h3]
  · calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by norm_num [Real.rpow_neg_one]
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  · calc (2 : ℝ) ^ (4 * s) < 2 ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _

/-- If the band of a half tube is radial over a curve `γ` of the sphere around the foot, then after
a rotation of the foot the standard half tube has, in the coordinates of the half tube, a germ that
keeps the core and the direction of the band. -/
theorem IsOneHandleAttachment.exists_germ (h : IsOneHandleAttachment β g)
    {T : Circle × EuclideanHalfSpace 3 → B'} (hT : IsHalfTubeFamily fun _ : Fin 1 => T)
    {γ : ℝ → Space} (hγ : ∀ t, ‖γ t‖ = 1)
    (hrun : ∀ s t, |s| < 1 / 4 → |t| ≤ 1 → g (β false (behind ((2 : ℝ) ^ (4 * s) • γ t) 0)) =
      T (Circle.exp (2 * Real.pi * s), ⟨!₂[0, t, 0], le_rfl⟩)) :
    ∃ (A : Space ≃ₗᵢ[ℝ] Space) (E : ℝ × EuclideanHalfSpace 3 → ℝ × EuclideanHalfSpace 3),
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ∞ E (0, ⟨0, le_rfl⟩) ∧
      (∀ᶠ s in 𝓝 0, E (s, ⟨0, le_rfl⟩) = (coreTime s, ⟨0, le_rfl⟩)) ∧
      (∀ᶠ s in 𝓝 0, ∃ m > 0,
        HasDerivAt (fun t => (E (s, ⟨!₂[0, t, 0], le_rfl⟩)).2.1) !₂[0, m, 0] 0) ∧
      ∀ᶠ q in 𝓝 (0, ⟨0, le_rfl⟩), T (Circle.exp (2 * Real.pi * (E q).1), (E q).2) =
        g (β false (thicken A ((modelFootDiffeomorph false).symm (modelTube q.1 q.2)))) := by
  let b : ℝ → EuclideanHalfSpace 3 := fun t => ⟨!₂[0, t, 0], le_rfl⟩
  have hb0 : b 0 = ⟨0, le_rfl⟩ := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [b])
  have hb : ∀ s : ℝ, Tendsto (fun t => (s, b t)) (𝓝 0) (𝓝 (s, ⟨0, le_rfl⟩)) := fun s => by
    rw [← hb0]
    exact (continuous_const.prodMk contMDiff_band.continuous).tendsto 0
  set x₀ := behind (γ 0) 0 with hx₀'
  have hx₀ : x₀ ∈ halfShell := by
    simpa using behind_pow_mem_halfShell (hγ 0) (s := 0) (by norm_num)
  have hP := h.isLocalDiffeomorphAt_shell (b := false) hx₀
  obtain ⟨κ, hκ, hκ0, hqκ, hκq⟩ := exists_coordinateChange hP
    (hT.isLocalDiffeomorph_unrolled (0, b 0)) (by simpa using hrun 0 0 (by norm_num) (by norm_num))
  rw [hb0] at hκ0 hκq
  -- the curve `γ` is smooth at `0`
  obtain ⟨γ', hγ'⟩ : ∃ γ', HasDerivAt γ γ' 0 := by
    have h1 : ∀ᶠ t in 𝓝 0, behind (γ t) 0 = hκ.localInverse (0, b t) := by
      have h2 := hκ.localInverse_contMDiffAt.continuousAt.eventually
        (p := fun v => v ∈ halfShell ∧ T (Circle.exp (2 * Real.pi * (κ v).1), (κ v).2) =
          g (β false v)) <| by
        rw [hκ.localInverse_left_inv hκ.localInverse_mem_target]
        exact Eventually.and (isOpen_halfShell.mem_nhds hx₀) hqκ
      have h3 := h2.and hκ.localInverse_eventuallyEq_right
      rw [hκ0] at h3
      filter_upwards [(hb 0).eventually h3,
        Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht ht'
      obtain ⟨⟨h4, h5⟩, h6⟩ := ht
      have h7 := hrun 0 t (by norm_num) (abs_le.2 ht')
      have h8 := behind_pow_mem_halfShell (hγ t) (s := 0) (by norm_num)
      simp only [mul_zero, Real.rpow_zero, one_smul] at h7 h8
      refine h.injOn_shell false h8 h4 (h7.trans (Eq.trans ?_ h5))
      rw [show κ (hκ.localInverse (0, b t)) = (0, b t) from h6, mul_zero]
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (fun t => hκ.localInverse (0, b t)) 0 := by
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (0 : ℝ) (g := hκ.localInverse) ?_
        (contMDiffAt_const.prodMk contMDiff_band.contMDiffAt)
      have h3 := hκ.localInverse_contMDiffAt
      rwa [hκ0, ← hb0] at h3
    have h3 : ContDiffAt ℝ ∞ (fun t => (hκ.localInverse (0, b t)).1) 0 :=
      (contMDiff_val_halfSpace.contMDiffAt.comp _ h2).contDiffAt
    refine ⟨_, (DifferentiableAt.congr_of_eventuallyEq
      (split.differentiableAt.comp _ (h3.differentiableAt (by simp))).snd ?_).hasDerivAt⟩
    filter_upwards [h1] with t ht
    change γ t = (split (hκ.localInverse (0, b t)).1).2
    rw [← ht]
    exact (face_behind _ _).symm
  -- the direction of the band, in the coordinates of the tube
  have hκd : ∀ᶠ v in 𝓝 x₀,
      MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun v => (κ v).2.1) v := by
    obtain ⟨Φ, hx, hΦ⟩ := hκ
    filter_upwards [Φ.open_source.mem_nhds hx] with v hv
    exact (contMDiff_val_halfSpace.contMDiffAt.comp v
      (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hv, hΦ⟩).snd).mdifferentiableAt (by simp)
  have hray : Tendsto (fun s : ℝ => behind ((2 : ℝ) ^ (4 * s) • γ 0) 0) (𝓝 0) (𝓝 x₀) := by
    have h1 : Continuous fun s : ℝ => behind ((2 : ℝ) ^ (4 * s) • γ 0) 0 :=
      continuous_induced_rng.2 (split.symm.continuous.comp (continuous_const.prodMk
        (((Real.continuous_const_rpow two_ne_zero).comp (continuous_const.mul continuous_id)).smul
          continuous_const)))
    simpa using h1.tendsto 0
  have hband : ∀ᶠ s in 𝓝 (0 : ℝ), mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun v => (κ v).2.1) (behind ((2 : ℝ) ^ (4 * s) • γ 0) 0)
        (split.symm (0, (2 : ℝ) ^ (4 * s) • γ')) = !₂[0, 1, 0] := by
    have h1 : Tendsto (fun s : ℝ => (s, (⟨0, le_rfl⟩ : EuclideanHalfSpace 3))) (𝓝 0)
        (𝓝 (0, ⟨0, le_rfl⟩)) := (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [h1.eventually hκq.eventually_nhds, hray.eventually hκd,
      Ioo_mem_nhds (by norm_num : (-(1 / 4) : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4)]
      with s h2 h3 h4
    have h5 : HasDerivAt (fun t => (behind ((2 : ℝ) ^ (4 * s) • γ t) 0).1)
        (split.symm (0, (2 : ℝ) ^ (4 * s) • γ')) 0 :=
      split.symm.hasFDerivAt.comp_hasDerivAt 0 (HasDerivAt.prodMk
        (hasDerivAt_const (0 : ℝ) |(0 : ℝ)|) (hγ'.const_smul ((2 : ℝ) ^ (4 * s))))
    refine (hasDerivAt_along_curve (c := fun t => behind ((2 : ℝ) ^ (4 * s) • γ t) 0)
      h3 h5).unique ?_
    have h6 : HasDerivAt (fun t : ℝ => !₂[0, t, 0]) !₂[0, 1, 0] 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).congr_of_eventuallyEq
        (.of_forall fun t => ?_)).congr_deriv ?_ <;> ext i <;> fin_cases i <;> simp
    refine h6.congr_of_eventuallyEq ?_
    filter_upwards [(hb s).eventually h2,
      Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t h7 h8
    change (κ _).2.1 = _
    rw [h7 _ (hrun s t (abs_lt.2 h4) (abs_le.2 h8))]
  have hγ0 : 0 < ‖γ'‖ := norm_pos_iff.2 fun h0 => by
    have h1 := hband.self_of_nhds
    rw [h0, smul_zero, ← Prod.zero_eq_mk, map_zero] at h1
    have h2 : (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 1, 0] :=
      (ContinuousLinearMap.map_zero _).symm.trans h1
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h2
  have hinner : inner ℝ (γ 0) γ' = (0 : ℝ) := by
    have h1 := hγ'.norm_sq.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t => by simp [hγ t]))
    linarith
  obtain ⟨A, hA0, hA1⟩ := exists_linearIsometryEquiv_space (hγ 0) (v := ‖γ'‖⁻¹ • γ')
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hγ0.ne'])
    (by rw [inner_smul_right, hinner, mul_zero])
  -- the standard half tube after the rotation
  let μ : ℝ × EuclideanHalfSpace 3 → EuclideanHalfSpace 4 := fun p =>
    thicken A ((modelFootDiffeomorph false).symm (modelTube p.1 p.2))
  have hμ : ∀ s, μ (s, ⟨0, le_rfl⟩) = behind ((2 : ℝ) ^ (4 * coreTime s) • γ 0) 0 := fun s => by
    refine (congrArg (thicken A)
      (modelFootDiffeomorph_symm_modelTube_zero s)).trans (ext_face ?_ ?_)
    · rw [face_thicken, face_behind, face_behind, map_smul, hA0]
    · simp
  have hμ0 : μ (0, ⟨0, le_rfl⟩) = x₀ := by
    rw [hμ, coreTime_zero]
    simp [x₀]
  have hμl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ μ (0, ⟨0, le_rfl⟩) :=
    ((isLocalDiffeomorph_modelTube _).comp _ _
      ((modelFootDiffeomorph false).symm.isLocalDiffeomorph _)).comp _ _
      (isLocalDiffeomorphAt_thicken (A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _))
  refine ⟨A, fun p => κ (μ p), hμl.comp _ _ (by rw [hμ0]; exact hκ), ?_, ?_, ?_⟩
  · filter_upwards [(tendsto_coreTime.prodMk_nhds tendsto_const_nhds).eventually hκq,
      Ioo_mem_nhds (by norm_num : (-(1 / 4) : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4)] with s h2 h3
    refine h2 _ ?_
    rw [hμ, hrun _ 0 ((abs_coreTime_le s).trans_lt (abs_lt.2 h3)) (by norm_num)]
    exact congrArg (fun w => T (_, w)) hb0
  · filter_upwards [tendsto_coreTime.eventually hband,
      (hray.comp tendsto_coreTime).eventually hκd] with s h2 h3
    let c : ℝ := 30 * 16 ^ s / (16 ^ s + 4) ^ 2
    let m : ℝ := c * ‖γ'‖⁻¹ * ((2 : ℝ) ^ (4 * coreTime s))⁻¹
    refine ⟨m, by positivity, ?_⟩
    let Λ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (split.symm : ℝ × Space →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        (((ContinuousLinearMap.id ℝ ℝ).prodMap (A : Space →L[ℝ] Space)).comp
          (split : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × Space))
    have h4 : HasDerivAt (fun t => (μ (s, b t)).1) (Λ (EuclideanSpace.single 2 c)) 0 :=
      (Λ.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_modelFootDiffeomorph_symm_modelTube s)).congr_of_eventuallyEq
        (.of_forall fun t => val_thicken A _)
    have h5 : Λ (EuclideanSpace.single 2 c) =
        m • split.symm (0, (2 : ℝ) ^ (4 * coreTime s) • γ') := by
      have h6 : split (EuclideanSpace.single 2 c) = (0, c • EuclideanSpace.single 1 1) := by
        refine Prod.ext (by simp [split]) ?_
        ext i
        fin_cases i <;> simp [split]
      have h7 : A (c • EuclideanSpace.single 1 1) = m • (2 : ℝ) ^ (4 * coreTime s) • γ' := by
        have h8 : (0 : ℝ) < 2 ^ (4 * coreTime s) := by positivity
        rw [map_smul, hA1, smul_smul, smul_smul, mul_assoc (c * _), inv_mul_cancel₀ h8.ne', mul_one]
      rw [← map_smul, Prod.smul_mk, smul_zero, ← h7]
      change split.symm ((split (EuclideanSpace.single 2 c)).1,
        A (split (EuclideanSpace.single 2 c)).2) = _
      rw [h6]
    have hμb : μ (s, b 0) = behind ((2 : ℝ) ^ (4 * coreTime s) • γ 0) 0 := by rw [hb0, hμ]
    refine (hasDerivAt_along_curve (κ := fun v => (κ v).2.1) (c := fun t => μ (s, b t)) (t := 0)
      (by rw [hμb]; exact h3) h4).congr_deriv ?_
    rw [hμb, h5]
    have h7 : m • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[0, m, 0] := by
      ext i
      fin_cases i <;> simp
    exact ((mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun v => (κ v).2.1)
      (behind ((2 : ℝ) ^ (4 * coreTime s) • γ 0) 0)).map_smul m _).trans
      ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) => m • v) h2).trans h7)
  · have h1 := hμl.contMDiffAt.continuousAt
    rw [ContinuousAt, hμ0] at h1
    exact h1.eventually hqκ

/-- **A half tube through a 1-handle is the standard one near a point of its core**, up to a half
tube with the same core and the same direction of the band. -/
theorem IsOneHandleAttachment.exists_standardTube (h : IsOneHandleAttachment β g)
    {T : Circle × EuclideanHalfSpace 3 → B'} (hT : IsHalfTubeFamily fun _ : Fin 1 => T)
    {γ : ℝ → Space} (hγ : ∀ t, ‖γ t‖ = 1)
    (hrun : ∀ s t, |s| < 1 / 4 → |t| ≤ 1 → g (β false (behind ((2 : ℝ) ^ (4 * s) • γ t) 0)) =
      T (Circle.exp (2 * Real.pi * s), ⟨!₂[0, t, 0], le_rfl⟩)) :
    ∃ (A : Space ≃ₗᵢ[ℝ] Space) (T' : Circle × EuclideanHalfSpace 3 → B'),
      IsHalfTubeFamily (fun _ : Fin 1 => T') ∧
      (∀ u, ∃ u', T' (u, ⟨0, le_rfl⟩) = T (u', ⟨0, le_rfl⟩)) ∧
      (∀ u, ∃ m > 0, HasDerivAt (fun t => (invFun T (T' (u, ⟨!₂[0, t, 0], le_rfl⟩))).2.1)
        !₂[0, m, 0] 0) ∧
      ∃ δ > 0, ∀ s w v, |s| < δ → ‖w.1‖ < δ → modelFoot false v = modelTube s w →
        g (β false (thicken A v)) = T' (Circle.exp (2 * Real.pi * s), w) := by
  obtain ⟨A, E, hE, hE0, hEd, hET⟩ := h.exists_germ hT hγ hrun
  obtain ⟨F, hF, hFi, hF0, hFd, δ, hδ, hFE⟩ := exists_tube_of_germ hE
    (hE0.mono fun s hs => ⟨hs, abs_coreTime_le s⟩) deriv_coreTime_pos hEd
  have hTi : Injective T := fun p q e => (hT.injective 0 0 p q e).2
  refine ⟨A, fun p => T (F p), ⟨fun _ p => (hF p).comp _ _ (hT.isLocalDiffeomorph 0 _),
    fun i j p q e => ⟨Subsingleton.elim i j, hFi (hTi e)⟩⟩, fun u => ⟨(F (u, ⟨0, le_rfl⟩)).1,
    congrArg T (Prod.ext rfl (hF0 u))⟩, fun u => ?_, ?_⟩
  · simpa only [leftInverse_invFun hTi _] using hFd u
  · have hi : IsInducing fun q : ℝ × EuclideanHalfSpace 3 => (q.1, q.2.1) :=
      IsInducing.id.prodMap IsInducing.subtypeVal
    rw [hi.nhds_eq_comap] at hET
    obtain ⟨ε, hε, hε'⟩ := (Metric.nhds_basis_ball.comap _).eventually_iff.1 hET
    refine ⟨min δ ε, lt_min hδ hε, fun s w v hs hw hv => ?_⟩
    have hv' : (modelFootDiffeomorph false).symm (modelTube s w) = v :=
      (modelFootDiffeomorph false).toEquiv.symm_apply_eq.2 hv.symm
    have h1 := hε' (x := (s, w)) (by
      simpa [Prod.dist_eq] using ⟨hs.trans_le (min_le_right _ _), hw.trans_le (min_le_right _ _)⟩)
    rw [hv'] at h1
    exact h1.symm.trans (congrArg T
      (hFE s w (hs.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))).symm)

end Germ

end FurtherNotions.RelativeHandlebody
