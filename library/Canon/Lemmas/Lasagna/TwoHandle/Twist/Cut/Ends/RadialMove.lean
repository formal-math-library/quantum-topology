/-
Radial moves of the ball with a different profile in each cone over a tube.
-/
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists.Germ
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.Shell
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Steps
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph

/-!
# Radial moves with two profiles

A function of the disc coordinate with compact support gives a weight on `ℝ⁴` that is constant on
rays and is this function on the cone over one solid torus.  Blending two profiles of the radius
by such a weight gives a diffeomorphism that keeps every ray, the last stage of an isotopy of the
closed ball.

## Main definitions and results

* `Lasagna.TwistModel.exists_coneWeight`: the weight.
* `Lasagna.TwistModel.IsBallProfile`: a profile.
* `Lasagna.TwistModel.exists_radialBlend`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The weight of a function of the disc coordinate**: constant on rays, this function on the
cone over the `i`-th solid torus and zero on the others. -/
theorem exists_coneWeight (T : Knot.Tube L) (i : Fin m) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχI : ∀ z, χ z ∈ Icc (0 : ℝ) 1) :
    ∃ w : EuclideanSpace ℝ (Fin 4) → ℝ, (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ w x) ∧
      (∀ (x) (c : ℝ), 0 < c → w (c • x) = w x) ∧ (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧
      ∀ (j : Fin m) (ρ t : ℝ) (z : ℂ), 0 < ρ →
        w (ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4))) = if j = i then χ z else 0 := by
  classical
  set q := radialTube T i
  let φ : ℂ × ℂ → ℝ := fun p => χ p.2 * (rise (1 / 2) (1 / 4) ‖p.1‖ * fall (3 / 2) (1 / 4) ‖p.1‖)
  let C : Set (ℂ × ℂ) := (closedBall (0 : ℂ) (3 / 2) \ ball 0 (1 / 2)) ×ˢ tsupport χ
  have hC : IsCompact C := ((isCompact_closedBall _ _).diff isOpen_ball).prod hχc
  have hCd : C ⊆ radialDomain := fun p hp => by
    have h1 := mem_closedBall_zero_iff.1 hp.1.1
    exact ⟨fun e => hp.1.2 (by simp [e]), show ‖p.1‖ < 2 by linarith⟩
  have hφ0 : ∀ p, p ∉ C → φ p = 0 := fun p hp => by
    by_cases hz : p.2 ∈ tsupport χ
    · have h : ¬(‖p.1‖ ≤ 3 / 2 ∧ 1 / 2 ≤ ‖p.1‖) := fun h =>
        hp ⟨⟨mem_closedBall_zero_iff.2 h.1, fun h' => (mem_ball_zero_iff.1 h').not_ge h.2⟩, hz⟩
      rcases not_and_or.1 h with h | h <;> rw [not_le] at h
      · show χ p.2 * (_ * fall _ _ _) = 0
        rw [fall_eq_zero (by norm_num) h.le, mul_zero, mul_zero]
      · show χ p.2 * (rise _ _ _ * _) = 0
        rw [rise_eq_zero (by norm_num) h.le, zero_mul, mul_zero]
    · simp [φ, image_eq_zero_of_notMem_tsupport hz]
  have hφs : ∀ p ∈ radialDomain, ContDiffAt ℝ ∞ φ p := fun p hp => by
    have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) p :=
      (contDiffAt_norm ℝ hp.1).comp p contDiffAt_fst
    exact (hχ.contDiffAt.comp p contDiffAt_snd).mul
      ((contDiff_rise.contDiffAt.comp p hn).mul (contDiff_fall.contDiffAt.comp p hn))
  have hinj : InjOn q radialDomain := fun p hp p' hp' e =>
    ((radialTube_eq_iff T i hp hp').1 e).2
  have hloc : ∀ p ∈ radialDomain,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ q p := fun p hp =>
    IsHandleMaps.isLocalDiffeomorphAt_radialTube (T := T) i hp
  let η : EuclideanSpace ℝ (Fin 4) → ℝ := fun y =>
    if y ∈ q '' radialDomain then φ (invFunOn q radialDomain y) else 0
  have hηq : ∀ p ∈ radialDomain, η (q p) = φ p := fun p hp => by
    simp only [η, if_pos (mem_image_of_mem q hp), hinj.leftInvOn_invFunOn hp]
  have hηI : ∀ y, η y ∈ Icc (0 : ℝ) 1 := fun y => by
    by_cases hy : y ∈ q '' radialDomain
    · simp only [η, if_pos hy, φ]
      set u := invFunOn q radialDomain y
      have := mul_le_one₀ (rise_mem_Icc (a := 1 / 2) (w := 1 / 4) (u := ‖u.1‖)).2
        (fall_mem_Icc (b := 3 / 2) (w := 1 / 4) (u := ‖u.1‖)).1 fall_mem_Icc.2
      exact ⟨mul_nonneg (hχI _).1 (mul_nonneg rise_mem_Icc.1 fall_mem_Icc.1),
        mul_le_one₀ (hχI _).2 (mul_nonneg rise_mem_Icc.1 fall_mem_Icc.1) this⟩
    · simp only [η, if_neg hy]
      exact ⟨le_rfl, zero_le_one⟩
  have hηs : ContDiff ℝ ∞ η := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ q '' radialDomain
    · obtain ⟨p, hp, rfl⟩ := hy
      have hi : ContDiffAt ℝ ∞ (invFunOn q radialDomain) (q p) :=
        contMDiffAt_iff_contDiffAt.1 (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_radialDomain
          hinj hp (hloc p hp)).contMDiffAt
      have hp' : invFunOn q radialDomain (q p) = p := hinj.leftInvOn_invFunOn hp
      refine ((hp'.symm ▸ hφs p hp : ContDiffAt ℝ ∞ φ (invFunOn q radialDomain (q p))).comp (q p)
        hi).congr_of_eventuallyEq ?_
      filter_upwards [(Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_radialDomain
        hloc).mem_nhds (mem_image_of_mem q hp)] with y hy
      show (if _ then _ else _) = _
      exact if_pos hy
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(Manifold.isClosed_image_of_isLocalDiffeomorphAt hloc hC hCd)
        |>.isOpen_compl.mem_nhds
        fun h => hy (image_mono hCd h)] with y' hy'
      by_cases h : y' ∈ q '' radialDomain
      · obtain ⟨p, hp, rfl⟩ := h
        rw [hηq p hp, hφ0 p fun h => hy' (mem_image_of_mem q h)]
      · exact if_neg h
  refine ⟨fun x => η (‖x‖⁻¹ • x), fun x hx => hηs.contDiffAt.comp x
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id), fun x c hc => ?_,
    fun x => hηI _, fun j ρ t z hρ => ?_⟩
  · show η (‖c • x‖⁻¹ • c • x) = _
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  · show η (‖ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4))‖⁻¹ • ρ • _) = _
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.le,
      inv_smul_smul₀ hρ.ne']
    have hd : (shellArg 1 t, z) ∈ radialDomain :=
      shellArg_mem_radialDomain one_pos one_lt_two t z
    have he : ∀ l : Fin m, radialTube T l (shellArg 1 t, z) =
        (T l (t, z) : EuclideanSpace ℝ (Fin 4)) := fun l => by
      rw [apply_shellArg l one_lt_two, one_smul]
    split_ifs with hj
    · subst hj
      rw [← he j, hηq _ hd]
      show χ z * _ = χ z
      rw [norm_shellArg one_le_two, show (2 : ℝ) - 1 = 1 by norm_num,
        rise_eq_one (by norm_num) (by norm_num), fall_eq_one (by norm_num) (by norm_num),
        mul_one, mul_one]
    · refine if_neg fun ⟨p, hp, e⟩ => hj ?_
      rw [← he j] at e
      exact ((radialTube_eq_iff T i hp hd).1 e).1.symm

/-- A map `y ↦ K y • y` with positive factor, regular along the ray of `x`, is regular at
`x`. -/
private theorem injective_fderiv_smul {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0)
    {K : EuclideanSpace ℝ (Fin 4) → ℝ} (hK : DifferentiableAt ℝ K x) (hpos : 0 < K x) {d : ℝ}
    (hd : d ≠ 0) (hray : HasDerivAt (fun r : ℝ => K (r • x) • r • x) (d • x) 1) :
    Injective (fderiv ℝ (fun y => K y • y) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hF : HasFDerivAt (fun y => K y • y) _ x := hK.hasFDerivAt.smul (hasFDerivAt_id x)
  have hline : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have e : fderiv ℝ (fun y => K y • y) x x = d • x :=
    (hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (1 : ℝ) hline (one_smul ℝ x).symm).unique hray
  -- so `v` is along the ray
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, v = c • x := by
    rw [hF.fderiv] at hv
    simp at hv
    refine ⟨-(fderiv ℝ K x v) / K x, ?_⟩
    rw [div_eq_inv_mul, ← smul_smul, eq_inv_smul_iff₀ hpos.ne', neg_smul]
    exact eq_neg_of_add_eq_zero_left hv
  rw [map_smul, e, smul_smul] at hv
  rw [(mul_eq_zero.1 ((smul_eq_zero.1 hv).resolve_right hx)).resolve_right hd, zero_smul]

/-- A profile of the radius: increasing, half the radius up to `1/2`, fixing `1` and everything
from `2` on. -/
structure IsBallProfile (μ : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ μ
  /-- It increases. -/
  deriv_pos : ∀ ρ, 0 < deriv μ ρ
  /-- It halves the small radii. -/
  eq_half : ∀ ρ ≤ 1 / 2, μ ρ = ρ / 2
  /-- It fixes the unit sphere. -/
  one : μ 1 = 1
  /-- It fixes the large radii. -/
  eq_self : ∀ ρ, 2 ≤ ρ → μ ρ = ρ

/-- The profile at the time `s` on the rays of weight `u`. -/
private def blendProfile (μ₀ μ₁ : ℝ → ℝ) (s u ρ : ℝ) : ℝ :=
  (1 - Real.smoothTransition s) * ρ + Real.smoothTransition s * ((1 - u) * μ₀ ρ + u * μ₁ ρ)

/-- The stage at the time `s`. -/
private def blendMap (μ₀ μ₁ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 4) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (blendProfile μ₀ μ₁ s (w x) ‖x‖ / ‖x‖) • x

section Blend

variable {μ₀ μ₁ : ℝ → ℝ} (h₀ : IsBallProfile μ₀) (h₁ : IsBallProfile μ₁)

include h₀ h₁

private theorem blendProfile_of_le {s u ρ : ℝ} (h : ρ ≤ 1 / 2) :
    blendProfile μ₀ μ₁ s u ρ = (1 - Real.smoothTransition s / 2) * ρ := by
  simp only [blendProfile, h₀.eq_half ρ h, h₁.eq_half ρ h]; ring

private theorem blendProfile_one (s u : ℝ) : blendProfile μ₀ μ₁ s u 1 = 1 := by
  simp only [blendProfile, h₀.one, h₁.one]; ring

private theorem blendProfile_zero (s u : ℝ) : blendProfile μ₀ μ₁ s u 0 = 0 := by
  rw [blendProfile_of_le h₀ h₁ (by norm_num), mul_zero]

private theorem blendProfile_of_ge {s u ρ : ℝ} (h : 2 ≤ ρ) : blendProfile μ₀ μ₁ s u ρ = ρ := by
  simp only [blendProfile, h₀.eq_self ρ h, h₁.eq_self ρ h]; ring

private theorem exists_deriv_blendProfile {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s ρ : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (blendProfile μ₀ μ₁ s u) d ρ := by
  have e₀ := ((h₀.contDiff.differentiable (by simp)) ρ).hasDerivAt
  have e₁ := ((h₁.contDiff.differentiable (by simp)) ρ).hasDerivAt
  refine ⟨(1 - Real.smoothTransition s) * 1 +
    Real.smoothTransition s * ((1 - u) * deriv μ₀ ρ + u * deriv μ₁ ρ), ?_,
    ((hasDerivAt_id ρ).const_mul _).add (((e₀.const_mul _).add (e₁.const_mul _)).const_mul _)⟩
  have hb : 0 < (1 - u) * deriv μ₀ ρ + u * deriv μ₁ ρ := by
    rcases hu.2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (h₀.deriv_pos ρ))
        (mul_nonneg hu.1 (h₁.deriv_pos ρ).le)
    · rw [h]; simpa using h₁.deriv_pos ρ
  rcases (Real.smoothTransition.nonneg s).lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (by linarith [Real.smoothTransition.le_one s]) (mul_pos h hb)
  · rw [← h]; norm_num

variable {w : EuclideanSpace ℝ (Fin 4) → ℝ} (hw : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ w x)
  (hhom : ∀ (x) (c : ℝ), 0 < c → w (c • x) = w x) (hI : ∀ x, w x ∈ Icc (0 : ℝ) 1)

private theorem blendMap_of_le {s : ℝ} {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1 / 2) :
    blendMap μ₀ μ₁ w s x = (1 - Real.smoothTransition s / 2) • x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [blendMap]
  · rw [blendMap, blendProfile_of_le h₀ h₁ hx, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h)]

include hw

private theorem contDiff_blendMap : ContDiff ℝ ∞ (uncurry (blendMap μ₀ μ₁ w)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s, x⟩
  rcases eq_or_ne x 0 with rfl | hx
  · refine (((contDiffAt_const (c := (1 : ℝ))).sub ((Real.smoothTransition.contDiff.contDiffAt.comp
      (s, (0 : EuclideanSpace ℝ (Fin 4))) contDiffAt_fst).div_const 2)).smul
        contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.norm.tendsto (s, (0 : EuclideanSpace ℝ (Fin 4)))).eventually
      (Iio_mem_nhds (show ‖(0 : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2 by norm_num))] with p hp
    exact blendMap_of_le h₀ h₁ hp.le
  · have hn : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ‖p.2‖) (s, x) :=
      (contDiffAt_norm ℝ hx).comp (s, x) contDiffAt_snd
    have hu : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => w p.2) (s, x) :=
      (hw x hx).comp (s, x) contDiffAt_snd
    have hs' : ContDiffAt ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => Real.smoothTransition p.1) (s, x) :=
      Real.smoothTransition.contDiff.contDiffAt.comp (s, x) contDiffAt_fst
    exact (((((contDiffAt_const (c := (1 : ℝ))).sub hs').mul hn).add (hs'.mul
      ((((contDiffAt_const (c := (1 : ℝ))).sub hu).mul (h₀.contDiff.contDiffAt.comp _ hn)).add
        (hu.mul (h₁.contDiff.contDiffAt.comp _ hn))))).div hn (norm_ne_zero_iff.2 hx)).smul
      contDiffAt_snd

omit hw

include hI

private theorem strictMono_blendProfile (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    StrictMono (blendProfile μ₀ μ₁ s (w x)) :=
  strictMono_of_hasDerivAt_pos
    (fun ρ => (exists_deriv_blendProfile h₀ h₁ (hI x) s ρ).choose_spec.2)
    fun ρ => (exists_deriv_blendProfile h₀ h₁ (hI x) s ρ).choose_spec.1

private theorem blendProfile_pos (s : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    0 < blendProfile μ₀ μ₁ s (w x) ‖x‖ := by
  have := strictMono_blendProfile h₀ h₁ hI s x (norm_pos_iff.2 hx)
  rwa [blendProfile_zero h₀ h₁] at this

private theorem norm_blendMap (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖blendMap μ₀ μ₁ w s x‖ = blendProfile μ₀ μ₁ s (w x) ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [blendMap, blendProfile_zero h₀ h₁]
  · rw [blendMap, norm_smul, Real.norm_of_nonneg (div_nonneg (blendProfile_pos h₀ h₁ hI s hx).le
      (norm_nonneg x)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]

include hhom

private theorem bijective_blendMap (s : ℝ) : Bijective (blendMap μ₀ μ₁ w s) := by
  have hpos := fun x hx => blendProfile_pos h₀ h₁ hI s (x := x) hx
  have hnorm := norm_blendMap h₀ h₁ hI s
  have hmono := strictMono_blendProfile h₀ h₁ hI s
  have hzero := blendProfile_zero h₀ h₁ s
  have hlarge := fun u ρ => blendProfile_of_ge h₀ h₁ (s := s) (u := u) (ρ := ρ)
  have hwΨ : ∀ x, x ≠ 0 → w (blendMap μ₀ μ₁ w s x) = w x := fun x hx =>
    hhom x _ (div_pos (hpos x hx) (norm_pos_iff.2 hx))
  refine ⟨fun x y e => ?_, fun y => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · by_contra hy
      have := hpos y (Ne.symm hy)
      rw [← hnorm, ← e, hnorm, norm_zero, hzero] at this
      exact lt_irrefl _ this
    have hy : y ≠ 0 := by
      rintro rfl
      have := hpos x hx
      rw [← hnorm, e, hnorm, norm_zero, hzero] at this
      exact lt_irrefl _ this
    have hu : w x = w y := by rw [← hwΨ x hx, e, hwΨ y hy]
    have hn : ‖x‖ = ‖y‖ := (hmono x).injective (by
      rw [← hnorm, e, hnorm, hu])
    have hc := div_pos (hpos x hx) (norm_pos_iff.2 hx)
    refine smul_right_injective _ hc.ne' (e.trans ?_)
    show (blendProfile μ₀ μ₁ s (w y) ‖y‖ / ‖y‖) • y = _
    rw [← hu, ← hn]
  · rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp [blendMap]⟩
    have hM : ‖y‖ ≤ blendProfile μ₀ μ₁ s (w y) (max 2 ‖y‖) :=
      (le_max_right _ _).trans (hlarge _ _ (le_max_left _ _)).ge
    obtain ⟨ρ, -, hρ⟩ := intermediate_value_Icc (le_trans zero_le_two (le_max_left 2 ‖y‖))
      (continuous_iff_continuousAt.2 fun ρ =>
        (exists_deriv_blendProfile h₀ h₁ (hI y) s ρ).choose_spec.2.continuousAt).continuousOn
      (show ‖y‖ ∈ Icc (blendProfile μ₀ μ₁ s (w y) 0) (blendProfile μ₀ μ₁ s (w y) (max 2 ‖y‖)) from
        ⟨(hzero _).symm ▸ norm_nonneg y, hM⟩)
    have hρ0 : 0 < ρ := by
      by_contra h
      have := (hmono y).monotone (not_lt.1 h)
      rw [hρ, hzero] at this
      exact (norm_pos_iff.2 hy).not_ge this
    refine ⟨(ρ / ‖y‖) • y, ?_⟩
    have hn : ‖(ρ / ‖y‖) • y‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
    show (blendProfile μ₀ μ₁ s (w _) ‖_‖ / ‖_‖) • _ = y
    rw [hn, hhom y _ (by positivity), hρ, smul_smul, div_mul_div_comm, mul_comm ρ,
      div_self (by positivity), one_smul]

include hw

private theorem bijective_fderiv_blendMap (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Bijective (fderiv ℝ (blendMap μ₀ μ₁ w s) x) := by
  suffices h : Injective (fderiv ℝ (blendMap μ₀ μ₁ w s) x) from
    ⟨h, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (blendMap μ₀ μ₁ w s) x :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))).1 h⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have he : blendMap μ₀ μ₁ w s =ᶠ[𝓝 0] fun y => (1 - Real.smoothTransition s / 2) • y := by
      filter_upwards [(continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 4))).eventually
        (Iio_mem_nhds (show ‖(0 : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2 by norm_num))] with y hy
      exact blendMap_of_le h₀ h₁ hy.le
    rw [he.fderiv_eq, show fderiv ℝ
        (fun y : EuclideanSpace ℝ (Fin 4) => (1 - Real.smoothTransition s / 2) • y) 0 =
      (1 - Real.smoothTransition s / 2) • ContinuousLinearMap.id ℝ _ from
        ((hasFDerivAt_id (𝕜 := ℝ) _).const_smul (1 - Real.smoothTransition s / 2)).fderiv] at hv
    exact (smul_eq_zero.1 (show (1 - Real.smoothTransition s / 2) • v = 0 from hv)).resolve_left
      (by linarith [Real.smoothTransition.le_one s])
  set K : EuclideanSpace ℝ (Fin 4) → ℝ := fun y => blendProfile μ₀ μ₁ s (w y) ‖y‖ / ‖y‖
  have hK : DifferentiableAt ℝ K x := by
    have hn : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖) x := contDiffAt_norm ℝ hx
    refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
    exact ((contDiffAt_const.mul hn).add (contDiffAt_const.mul
      (((contDiffAt_const (c := (1 : ℝ))).sub (hw x hx) |>.mul
        (h₀.contDiff.contDiffAt.comp x hn)).add
          ((hw x hx).mul (h₁.contDiff.contDiffAt.comp x hn))))).div hn (norm_ne_zero_iff.2 hx)
  obtain ⟨d, hd, hν⟩ := exists_deriv_blendProfile h₀ h₁ (hI x) s ‖x‖
  have hray : HasDerivAt (fun r : ℝ => blendMap μ₀ μ₁ w s (r • x)) (d • x) 1 := by
    have h1 : HasDerivAt (fun r : ℝ => (blendProfile μ₀ μ₁ s (w x) (r * ‖x‖) / ‖x‖) • x)
        (d • x) 1 := by
      have hin : HasDerivAt (fun r : ℝ => r * ‖x‖) ‖x‖ 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖x‖
      refine (((hν.comp_of_eq (1 : ℝ) hin (one_mul _).symm).div_const ‖x‖).smul_const
        x).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hx)]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
    show (blendProfile μ₀ μ₁ s (w (r • x)) ‖r • x‖ / ‖r • x‖) • r • x = _
    rw [hhom x r hr, norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
    congr 1
    field_simp [ne_of_gt (show (0 : ℝ) < r from hr), norm_ne_zero_iff.2 hx]
  exact (injective_fderiv_smul hx hK (div_pos (blendProfile_pos h₀ h₁ hI s hx)
    (norm_pos_iff.2 hx)) hd.ne' hray)
    (hv.trans (map_zero _).symm)

end Blend

/-- **The radial move with two profiles**, blended by a weight constant on rays. -/
theorem exists_radialBlend {μ₀ μ₁ : ℝ → ℝ} (h₀ : IsBallProfile μ₀) (h₁ : IsBallProfile μ₁)
    {w : EuclideanSpace ℝ (Fin 4) → ℝ} (hw : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ w x)
    (hhom : ∀ (x) (c : ℝ), 0 < c → w (c • x) = w x) (hI : ∀ x, w x ∈ Icc (0 : ℝ) 1) :
    ∃ (Ψ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (F : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)),
      IsBallIsotopy Ψ ∧ Ψ 1 = ⇑F ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) F ∧
      (∀ x, ‖x‖ ≤ 1 / 2 → F x = (1 / 2 : ℝ) • x) ∧ F '' closedBall 0 1 = closedBall 0 1 ∧
      (∀ x, ‖x‖ = 1 → F x = x) ∧
      ∀ x, F x = (((1 - w x) * μ₀ ‖x‖ + w x * μ₁ ‖x‖) / ‖x‖) • x := by
  have hbij := bijective_blendMap h₀ h₁ (w := w) hhom hI
  have hfd := bijective_fderiv_blendMap h₀ h₁ hw hhom hI
  have hsm := contDiff_blendMap h₀ h₁ hw
  set Ψ := blendMap μ₀ μ₁ w with hΨ
  have hsm1 : ContDiff ℝ ∞ (Ψ 1) := by
    exact hsm.comp (f := fun x : EuclideanSpace ℝ (Fin 4) => ((1 : ℝ), x))
      (contDiff_const.prodMk contDiff_id)
  clear_value Ψ
  -- the last stage
  obtain ⟨F, hF⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞)
    (M := EuclideanSpace ℝ (Fin 4)) (N := EuclideanSpace ℝ (Fin 4)) (by simp)
    hsm1.contMDiff (hbij 1)
    fun x => by rw [mfderiv_eq_fderiv]; exact hfd 1 x
  have hball : ∀ s, BijOn (Ψ s) (closedBall 0 1) (closedBall 0 1) := fun s => by
    have hiff : ∀ x, Ψ s x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
        x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hΨ, norm_blendMap h₀ h₁ hI,
        ← blendProfile_one h₀ h₁ s (w x), (strictMono_blendProfile h₀ h₁ hI s x).le_iff_le,
        blendProfile_one h₀ h₁]
    exact ⟨fun x hx => (hiff x).2 hx, (hbij s).1.injOn, fun y hy => by
      obtain ⟨x, rfl⟩ := (hbij s).2 y
      exact ⟨x, (hiff x).1 hy, rfl⟩⟩
  have hfix : ∀ s x, ‖x‖ = 1 → Ψ s x = x := fun s x hx => by
    rw [hΨ]
    show (blendProfile μ₀ μ₁ s (w x) ‖x‖ / ‖x‖) • x = x
    rw [hx, blendProfile_one h₀ h₁, div_one, one_smul]
  refine ⟨Ψ, F, ⟨hsm, fun x => ?_, fun s x hx => hfix s x (mem_sphere_zero_iff_norm.1 hx), hball,
    fun s x _ => hfd s x⟩, hF.symm, ?_, fun x hx => ?_, by rw [hF]; exact (hball 1).image_eq,
    fun x hx => by rw [hF]; exact hfix 1 x hx, fun x => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [hΨ, blendMap]
    · simp [hΨ, blendMap, blendProfile, Real.smoothTransition.zero, norm_ne_zero_iff.2 hx]
  · refine Manifold.Orientation.preserves_diffeomorph_of_eq_off (by simp) _ F
      (D := univ) (C := closedBall 0 2) isPreconnected_univ isClosed_closedBall (subset_univ _)
      (fun x hx => ?_) (x₀ := EuclideanSpace.single (0 : Fin 4) (3 : ℝ)) (mem_univ _)
      (by simp; norm_num)
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [hF]
    rw [hΨ]
    show (blendProfile μ₀ μ₁ 1 (w x) ‖x‖ / ‖x‖) • x = x
    rw [blendProfile_of_ge h₀ h₁ hx.le, div_self (show ‖x‖ ≠ 0 by linarith), one_smul]
  · rw [hF, hΨ, blendMap_of_le h₀ h₁ hx, Real.smoothTransition.one]
    norm_num
  · rw [hF]
    rw [hΨ]
    show (blendProfile μ₀ μ₁ 1 (w x) ‖x‖ / ‖x‖) • x = _
    simp only [blendProfile, Real.smoothTransition.one]
    congr 2
    ring

end Lasagna.TwistModel

end
