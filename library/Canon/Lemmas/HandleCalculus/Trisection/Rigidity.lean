/-
Two corner charts at one point agree to first order up to a scale.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Blocks
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Rigidity of corner charts

The closing of the straight angle is homogeneous of degree one and injective on the half space.
A linear map which keeps the three sectors is a positive multiple of the identity transversely to
the surface. So the change between two corner charts of a piece at one point is, to first order,
such a multiple in the two opened coordinates: the normal line of the surface in the model does
not depend on the chart.

## Main results

* `HandleCalculus.cornerMap_injOn`, `HandleCalculus.continuousOn_cornerMap`.
* `HandleCalculus.exists_scale_of_cornerCharts`: the first order change of corner charts.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- Closing the angle commutes with non-negative multiples. -/
theorem cornerMap_smul {c : Fin 3} {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 4)) :
    cornerMap c (t • x) = t • cornerMap c x := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [cornerMap_zero]
  have e : (⟨t * x 2, t * x 3⟩ : ℂ) = (t : ℂ) * ⟨x 2, x 3⟩ := Complex.ext (by simp) (by simp)
  ext i
  fin_cases i <;>
    simp [cornerMap, e, Complex.arg_real_mul _ ht', abs_of_pos ht', mul_assoc]

/-- Closing the angle keeps the distance from the origin. -/
theorem norm_cornerMap (c : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) : ‖cornerMap c x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, cornerMap]
  have := Complex.sq_norm (⟨x 2, x 3⟩ : ℂ)
  simp [Complex.normSq_apply] at this ⊢
  linear_combination ‖(⟨x 2, x 3⟩ : ℂ)‖ ^ 2 *
    Real.sin_sq_add_cos_sq (2 * Real.pi * (c : ℝ) / 3 + 2 * Complex.arg ⟨x 2, x 3⟩ / 3) + this

/-- A positive multiple of the two opened coordinates gives that multiple of the plane of the
sectors. -/
theorem cornerMap_scale {c : Fin 3} {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin 4)}
    (h2 : y 2 = t * x 2) (h3 : y 3 = t * x 3) :
    cornerMap c y 2 = t * cornerMap c x 2 ∧ cornerMap c y 3 = t * cornerMap c x 3 := by
  have e : (⟨y 2, y 3⟩ : ℂ) = (t : ℂ) * ⟨x 2, x 3⟩ := Complex.ext (by simp [h2]) (by simp [h3])
  constructor <;> simp [cornerMap, e, Complex.arg_real_mul _ ht, abs_of_pos ht, mul_assoc]

/-- The closing is injective on the half space. -/
theorem cornerMap_injOn (c : Fin 3) : InjOn (cornerMap c) {x | 0 ≤ x 3} := by
  intro x (hx : 0 ≤ x 3) y (hy : 0 ≤ y 3) h
  have hc := fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
  have h0 : x 0 = y 0 := by simpa [cornerMap] using hc 0
  have h1 : x 1 = y 1 := by simpa [cornerMap] using hc 1
  set z : ℂ := ⟨x 2, x 3⟩ with hz
  set w : ℂ := ⟨y 2, y 3⟩ with hw
  set α := 2 * π * (c : ℝ) / 3 + 2 * z.arg / 3 with hα
  set β := 2 * π * (c : ℝ) / 3 + 2 * w.arg / 3 with hβ
  have hC : ‖z‖ * Real.cos α = ‖w‖ * Real.cos β := by simpa [cornerMap] using hc 2
  have hS : ‖z‖ * Real.sin α = ‖w‖ * Real.sin β := by simpa [cornerMap] using hc 3
  have hn : ‖z‖ = ‖w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    linear_combination (‖z‖ * Real.cos α + ‖w‖ * Real.cos β) * hC +
      (‖z‖ * Real.sin α + ‖w‖ * Real.sin β) * hS - ‖z‖ ^ 2 * Real.sin_sq_add_cos_sq α +
      ‖w‖ ^ 2 * Real.sin_sq_add_cos_sq β
  have key : z = w := by
    rcases eq_or_ne z 0 with e | e
    · rw [e, norm_zero] at hn
      rw [e, norm_eq_zero.1 hn.symm]
    · have hpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 e
      rw [← hn] at hC hS
      have ec := mul_left_cancel₀ hpos hC
      have es := mul_left_cancel₀ hpos hS
      have hd : Real.cos (α - β) = 1 := by
        rw [Real.cos_sub, ec, es]; linear_combination Real.sin_sq_add_cos_sq β
      have hzr : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hx
      have hwr : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 hy
      have hz' := Complex.arg_le_pi z
      have hw' := Complex.arg_le_pi w
      have hπ := Real.pi_pos
      have hab : α - β = 0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 hd
      exact Complex.ext_norm_arg hn (by linarith)
  ext i
  fin_cases i
  exacts [h0, h1, congrArg Complex.re key, congrArg Complex.im key]

/-- The closing is continuous on the half space. -/
theorem continuousOn_cornerMap (c : Fin 3) : ContinuousOn (cornerMap c) {x | 0 ≤ x 3} := by
  intro x hx
  have hl : Continuous fun y : EuclideanSpace ℝ (Fin 4) => (⟨y 2, y 3⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((EuclideanSpace.proj (2 : Fin 4)).continuous.prodMk
        (EuclideanSpace.proj (3 : Fin 4)).continuous)
  have hside : ∀ g : ℝ → ℝ, Continuous g → (∀ s, |g s| ≤ 1) → ContinuousWithinAt
      (fun y : EuclideanSpace ℝ (Fin 4) =>
        ‖(⟨y 2, y 3⟩ : ℂ)‖ * g (2 * π * (c : ℝ) / 3 + 2 * Complex.arg ⟨y 2, y 3⟩ / 3))
      {x | 0 ≤ x 3} x := fun g hg hb => by
    rcases eq_or_ne (⟨x 2, x 3⟩ : ℂ) 0 with e | e
    · rw [ContinuousWithinAt, e, norm_zero, zero_mul]
      refine squeeze_zero_norm (fun y => ?_)
        (((hl.norm).tendsto' x 0 (by rw [e, norm_zero])).mono_left nhdsWithin_le_nhds)
      rw [norm_mul, norm_norm, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
    · refine hl.norm.continuousWithinAt.mul (hg.continuousAt.comp_continuousWithinAt ?_)
      refine continuousWithinAt_const.add ((continuousWithinAt_const.mul ?_).div_const 3)
      have ha : ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im} ⟨x 2, x 3⟩ := by
        rcases (show (0 : ℝ) ≤ x 3 from hx).eq_or_lt with h3 | h3
        · rcases lt_trichotomy (x 2) 0 with h2 | h2 | h2
          · exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h2 h3.symm
          · exact absurd (Complex.ext h2 h3.symm) e
          · exact (Complex.continuousAt_arg (.inl h2)).continuousWithinAt
        · exact (Complex.continuousAt_arg (.inr h3.ne')).continuousWithinAt
      exact ContinuousWithinAt.comp (f := fun y : EuclideanSpace ℝ (Fin 4) => (⟨y 2, y 3⟩ : ℂ)) ha
        hl.continuousWithinAt fun y hy => hy
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.2 fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 4)).continuous.continuousWithinAt
  · exact (EuclideanSpace.proj (1 : Fin 4)).continuous.continuousWithinAt
  · exact hside Real.cos Real.continuous_cos Real.abs_cos_le_one
  · exact hside Real.sin Real.continuous_sin Real.abs_sin_le_one

/-- A linear map keeping the three blocks is a multiple of the identity across the surface. -/
theorem exists_scale_of_blocks {A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : ∀ c, MapsTo A (sectorBlock c) (sectorBlock c)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ v, A v 2 = r * v 2 ∧ A v 3 = r * v 3 := by
  set P := fun v => (splitPlane v).2
  have hP : ∀ v, P v = !₂[v 2, v 3] := fun v => rfl
  have hA0 : ∀ v, P v = 0 → P (A v) = 0 := fun v hv =>
    forall_mem_sectorBlock_iff.1 fun c => hA c (forall_mem_sectorBlock_iff.2 hv c)
  let e : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun c =>
    !₂[0, 0, Real.cos (2 * π * (c : ℝ) / 3), Real.sin (2 * π * (c : ℝ) / 3)]
  have heP : ∀ c, P (e c) = rayDir c := fun c => by
    rw [hP]; ext i; fin_cases i <;> simp [e, rayDir, Trisection.polar,
      Trisection.SphereTrisection.startAngle]
  have hr : ∀ c, ∃ r : ℝ, 0 ≤ r ∧ P (A (e c)) = r • rayDir c := fun c => by
    have hray : P (e c) ∈ ray c := heP c ▸ mem_ray.2 ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
    exact mem_ray.1 ⟨hA (c + 2) hray.1, hA c hray.2⟩
  choose r hr0 hr using hr
  have hadd : ∀ v w, P (A (v + w)) = P (A v) + P (A w) := fun v w => by
    simp only [P, map_add, Prod.snd_add]
  -- the three directions sum to zero
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc2 : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs2 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc4 : Real.cos (2 * π * 2 / 3) = -(1 / 2) := by
    rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have hs4 : Real.sin (2 * π * 2 / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have he : e 2 = -(e 0 + e 1) := by
    ext i
    fin_cases i <;> simp [e, hc2, hs2, hc4, hs4]
    all_goals ring
  have hsum : r 2 • rayDir 2 = -(r 0 • rayDir 0 + r 1 • rayDir 1) := by
    rw [← hr 2, ← hr 0, ← hr 1, ← hadd, he]
    simp only [P, map_neg, Prod.snd_neg]
  have q0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hsum
  have q1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hsum
  simp [rayDir, Trisection.polar, Trisection.SphereTrisection.startAngle, hc2, hs2, hc4, hs4]
    at q0 q1
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h12 : r 2 = r 1 := by nlinarith
  have h10 : r 1 = r 0 := by linarith
  refine ⟨r 0, hr0 0, fun v => ?_⟩
  set b := 2 * v 3 / Real.sqrt 3
  set a := v 2 + b / 2
  set v' := v - (a • e 0 + b • e 1)
  have hv' : P v' = 0 := by
    rw [hP]
    ext i
    fin_cases i <;> simp [v', a, b, e, hc2, hs2]
    all_goals field_simp
    all_goals ring
  have hlin : P (A v) = a • P (A (e 0)) + b • P (A (e 1)) := by
    have : P (A v) = P (A v') + (a • P (A (e 0)) + b • P (A (e 1))) := by
      rw [show v = v' + (a • e 0 + b • e 1) from (sub_add_cancel _ _).symm, hadd, hadd]
      simp only [P, map_smul, Prod.smul_snd, v']
    rw [this, hA0 v' hv', zero_add]
  rw [hr, hr, h10, hP] at hlin
  have q2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hlin
  have q3 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hlin
  simp [rayDir, Trisection.polar, Trisection.SphereTrisection.startAngle, hc2, hs2] at q2 q3
  refine ⟨?_, ?_⟩
  · rw [q2]; simp [a]; ring
  · rw [q3]; simp [b]; field_simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- Two corner charts of a piece at one point differ to first order by a positive multiple of the
identity in the two opened coordinates. -/
theorem exists_scale_of_cornerCharts {T : Fin 3 → Set M} {c : Fin 3}
    {K : Set (EuclideanSpace ℝ (Fin 4))} {f : EuclideanSpace ℝ (Fin 4) → M}
    {a a' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {φ φ' : EuclideanSpace ℝ (Fin 4) → M}
    (ha : IsOpenEmbedding a) (hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a)
    (hpre : a ⁻¹' K = {x | 0 ≤ x 3}) (hφ : IsTrisectionChart T φ)
    (heq : ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x))
    (hal' : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a')
    (hpre' : a' ⁻¹' K = {x | 0 ≤ x 3}) (hφ' : IsTrisectionChart T φ')
    (heq' : ∀ x, 0 ≤ x 3 → f (a' x) = φ' (cornerMap c x)) (h0 : a' 0 = a 0) :
    ∃ r : ℝ, 0 < r ∧
      ∀ x, fderiv ℝ (invFun a ∘ a') 0 x 2 = r * x 2 ∧ fderiv ℝ (invFun a ∘ a') 0 x 3 = r * x 3 := by
  obtain ⟨hφe, hφl, hφT⟩ := hφ
  obtain ⟨hφe', hφl', hφT'⟩ := hφ'
  have hai : ∀ v, invFun a (a v) = v := leftInverse_invFun ha.injective
  have hφi : ∀ v, invFun φ (φ v) = v := leftInverse_invFun hφe.injective
  have hφ0 : φ' 0 = φ 0 := by
    have h1 := heq 0 (by simp)
    have h2 := heq' 0 (by simp)
    rw [cornerMap_zero] at h1 h2
    rw [← h1, ← h2, h0]
  set θ := invFun a ∘ a'
  set τ := invFun φ ∘ φ'
  -- both changes are differentiable at the origin
  have hθd : ContMDiffAt (𝓡 4) (𝓡 4) ∞ θ 0 := by
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (invFun a) (a 0) := by
      refine (hal 0).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hal 0).localInverse_eventuallyEq_right] with y hy
      exact ha.injective ((invFun_eq (f := a) (b := y) ⟨_, hy⟩).trans hy.symm)
    exact (h0.symm ▸ h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (invFun a) (a' 0)).comp 0
      hal'.contMDiff.contMDiffAt
  have hτd : ContMDiffAt (𝓡 4) (𝓡 4) ∞ τ 0 := by
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (invFun φ) (φ 0) := by
      refine (hφl 0).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hφl 0).localInverse_eventuallyEq_right] with y hy
      exact hφe.injective ((invFun_eq (f := φ) (b := y) ⟨_, hy⟩).trans hy.symm)
    exact (hφ0.symm ▸ h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (invFun φ) (φ' 0)).comp 0
      hφl'.contMDiff.contMDiffAt
  set L := fderiv ℝ θ 0
  set A := fderiv ℝ τ 0
  have hLd : HasFDerivAt θ L 0 := (hθd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt τ A 0 := (hτd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hθ0 : θ 0 = 0 := by simp [θ, h0, hai]
  have hτ0 : τ 0 = 0 := by simp [τ, hφ0, hφi]
  have hna : ∀ᶠ x in 𝓝 0, a (θ x) = a' x :=
    (hal'.contMDiff.continuous.continuousAt.eventually_mem (ha.isOpen_range.mem_nhds
      ⟨0, h0.symm⟩)).mono fun x hx => invFun_eq hx
  have hnφ : ∀ᶠ w in 𝓝 0, φ (τ w) = φ' w :=
    (hφl'.contMDiff.continuous.continuousAt.eventually_mem (hφe.isOpen_range.mem_nhds
      ⟨0, hφ0.symm⟩)).mono fun x hx => invFun_eq hx
  have hray : ∀ v, Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : EuclideanSpace ℝ (Fin 4))) :=
    fun v => ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)).mono_left
      nhdsWithin_le_nhds
  have hlim : ∀ {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
      {D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}, HasFDerivAt u D 0 → u 0 = 0 →
      ∀ v, Tendsto (fun t : ℝ => t⁻¹ • u (t • v)) (𝓝[>] 0) (𝓝 (D v)) := fun hu h0 v => by
    simpa [h0] using (hu.hasLineDerivAt v).tendsto_slope_zero_right
  -- the blocks are kept
  have hA : ∀ d, MapsTo A (sectorBlock d) (sectorBlock d) := fun d v hv => by
    refine IsClosed.mem_of_tendsto ?_ (hlim hAd hτ0 v) ?_
    · have hs : IsClosed (Trisection.sector d) := by
        rw [show Trisection.sector d = _ from
          Set.ext fun w => Trisection.SphereTrisection.mem_sector_iff d w]
        exact (isClosed_le continuous_const (continuous_side d)).inter
          (isClosed_le (continuous_side (d + 1)) continuous_const)
      exact hs.preimage (continuous_snd.comp splitPlane.continuous)
    filter_upwards [(hray v).eventually hnφ, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have h1 : φ' (t • v) ∈ T d := by
      rw [← mem_preimage, hφT']; exact (smul_mem_sectorBlock_iff ht0).2 hv
    rw [← ht, ← mem_preimage, hφT] at h1
    exact (smul_mem_sectorBlock_iff (inv_pos.2 ht0)).2 h1
  obtain ⟨r, hr, hAr⟩ := exists_scale_of_blocks hA
  -- the changes commute with the closing, also to first order
  have hC : ∀ᶠ x in 𝓝[{x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3}] 0,
      0 ≤ θ x 3 ∧ cornerMap c (θ x) = τ (cornerMap c x) := by
    have hcont : Tendsto (cornerMap c) (𝓝[{x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3}] 0) (𝓝 0) := by
      have := continuousOn_cornerMap c 0 (show (0 : ℝ) ≤ 0 from le_rfl)
      rwa [ContinuousWithinAt, cornerMap_zero] at this
    filter_upwards [mem_nhdsWithin_of_mem_nhds hna, hcont.eventually hnφ, self_mem_nhdsWithin]
      with x hx hxC (hx0 : 0 ≤ x 3)
    have hk : 0 ≤ θ x 3 := by
      have : a' x ∈ K := by rw [← mem_preimage, hpre']; exact hx0
      rw [← hx, ← mem_preimage, hpre] at this
      exact this
    exact ⟨hk, hφe.injective (by rw [hxC, ← heq' x hx0, ← hx, heq _ hk])⟩
  have hL : ∀ x, 0 ≤ x 3 → 0 ≤ L x 3 ∧ cornerMap c (L x) = A (cornerMap c x) := fun x hx => by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < t ∧ 0 ≤ (t⁻¹ • θ (t • x)) 3 ∧
          cornerMap c (t⁻¹ • θ (t • x)) = t⁻¹ • τ (t • cornerMap c x) := by
      have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0)
          (𝓝[{x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3}] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hray x, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
          show 0 ≤ (t • x) 3
          simpa using mul_nonneg ht.le hx⟩
      filter_upwards [ht.eventually hC, self_mem_nhdsWithin] with t ⟨h3, hc⟩ (ht0 : 0 < t)
      refine ⟨ht0, ?_, ?_⟩
      · simpa using mul_nonneg (inv_pos.2 ht0).le h3
      · rw [cornerMap_smul (inv_pos.2 ht0).le, hc, cornerMap_smul ht0.le]
    have hmem : L x ∈ {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} :=
      (isClosed_le continuous_const (EuclideanSpace.proj (3 : Fin 4)).continuous).mem_of_tendsto
        (hlim hLd hθ0 x) (hev.mono fun t ht => ht.2.1)
    refine ⟨hmem, tendsto_nhds_unique_of_eventuallyEq ?_ (hlim hAd hτ0 (cornerMap c x))
      (hev.mono fun t ht => ht.2.2)⟩
    exact (continuousOn_cornerMap c _ hmem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim hLd hθ0 x, hev.mono fun t ht => ht.2.1⟩)
  have hscale : ∀ x, 0 ≤ x 3 → L x 2 = r * x 2 ∧ L x 3 = r * x 3 := fun x hx => by
    obtain ⟨hx', hCx⟩ := hL x hx
    have hmem : (0 : ℝ) ≤ (!₂[L x 0, L x 1, r * x 2, r * x 3] : EuclideanSpace ℝ (Fin 4)) 3 := by
      simpa using mul_nonneg hr hx
    have hC2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hCx
    have hC3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hCx
    have key : L x = !₂[L x 0, L x 1, r * x 2, r * x 3] := by
      refine cornerMap_injOn c hx' hmem ?_
      obtain ⟨e2, e3⟩ : cornerMap c !₂[L x 0, L x 1, r * x 2, r * x 3] 2 = r * cornerMap c x 2 ∧
          cornerMap c !₂[L x 0, L x 1, r * x 2, r * x 3] 3 = r * cornerMap c x 3 := by
        rcases hr.eq_or_lt with h | h
        · subst h; simp [cornerMap, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
        · exact cornerMap_scale h (by simp) (by simp)
      ext i
      fin_cases i
      · simp [cornerMap]
      · simp [cornerMap]
      · exact hC2.trans ((hAr _).1.trans e2.symm)
      · exact hC3.trans ((hAr _).2.trans e3.symm)
    constructor
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) key
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) key
  have hall : ∀ x, L x 2 = r * x 2 ∧ L x 3 = r * x 3 := fun x => by
    rcases le_total 0 (x 3) with hx | hx
    · exact hscale x hx
    · obtain ⟨e2, e3⟩ := hscale (-x) (by simpa using hx)
      simp at e2 e3
      constructor <;> linarith
  refine ⟨r, hr.lt_of_ne fun h0' => ?_, hall⟩
  -- the change of charts is invertible
  have hinv : Injective L := by
    have e : ∀ᶠ x in 𝓝 0, a (θ x) = a' x := hna
    have hd : HasFDerivAt (a ∘ θ) ((fderiv ℝ a (θ 0)).comp L) 0 :=
      ((hal.contMDiff.contDiff.differentiable (by simp)) (θ 0)).hasFDerivAt.comp 0 hLd
    have hd' := (hd.congr_of_eventuallyEq (e.mono fun x hx => hx.symm)).fderiv
    have hbij : Bijective (fderiv ℝ a' 0) := by
      rw [← mfderiv_eq_fderiv,
        ← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hal' 0) (by simp)]
      exact ((hal' 0).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [hd'] at hbij
    exact (show Injective (fderiv ℝ a (θ 0) ∘ L) from hbij.1).of_comp
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinv
    (EuclideanSpace.single 2 1)
  have := (hall x).1
  rw [show L x = EuclideanSpace.single 2 1 from hx, ← h0'] at this
  simp at this

end HandleCalculus

end
