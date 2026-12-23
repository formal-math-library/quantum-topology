/-
Paths of forms and spinors on the flat three-torus that are constant in space.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Classes
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SmoothLimits

/-!
# Convergent paths are constant in space

## Main results

* `TorusCube.eq_mean_of_curl_flow`: paths of one-forms.
* `TorusCube.eq_mean_of_dirac_flow`: paths of spinors.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily tendsSmoothly_add tendsSmoothly_clm_apply)

noncomputable section

namespace FurtherTheory.TorusCube

/-- A function which converges late has no other limit of its derivative than zero. -/
theorem eq_zero_of_tendsto_deriv_atTop {f f' : ℝ → ℝ} {A L : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hf : Tendsto f atTop (𝓝 A)) (hf' : Tendsto f' atTop (𝓝 L)) : L = 0 := by
  have h1 (t : ℝ) : ∃ c ∈ Set.Ioo t (t + 1), f' c = f (t + 1) - f t := by
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one t)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x _ => hd x
    exact ⟨c, hc, by simpa using h⟩
  choose c hc h using h1
  have h2 : Tendsto c atTop atTop := tendsto_atTop_mono (fun t => (hc t).1.le) tendsto_id
  have h3 := (hf.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hf
  rw [sub_self] at h3
  exact tendsto_nhds_unique ((hf'.comp h2).congr h) h3

/-- A function which converges at one end has no other limit of its derivative than zero. -/
theorem eq_zero_of_tendsto_deriv {f f' : ℝ → ℝ} {A L : ℝ} {l : Filter ℝ}
    (hl : l = atBot ∨ l = atTop) (hd : ∀ t, HasDerivAt f (f' t) t) (hf : Tendsto f l (𝓝 A))
    (hf' : Tendsto f' l (𝓝 L)) : L = 0 := by
  rcases hl with rfl | rfl
  · refine neg_eq_zero.1 (eq_zero_of_tendsto_deriv_atTop (f := fun t => f (-t))
      (f' := fun t => -f' (-t)) (fun t => ?_) (hf.comp tendsto_neg_atTop_atBot)
        (hf'.comp tendsto_neg_atTop_atBot).neg)
    exact ((hd (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  · exact eq_zero_of_tendsto_deriv_atTop hd hf hf'

section Mean

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {l : Filter ℝ}
  {f : ℝ → FlatTorus 3 → V} {g : FlatTorus 3 → V}

/-- Smooth convergence is kept when the means are taken away. -/
theorem tendsSmoothly_sub_mean (hf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f t))
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) (h : TendsSmoothly (torusFrame (d := 3)) l f g) :
    TendsSmoothly (torusFrame (d := 3)) l (fun t y => f t y - ∫ z, f t z ∂haar 3)
      fun y => g y - ∫ z, g z ∂haar 3 := by
  have h1 := h.tendsto_integral (fun t => (hf t).continuous) hg.continuous
  simp only [sub_eq_add_neg]
  exact tendsSmoothly_add isLocalFrameOn_torus hf (fun _ => contMDiff_const) hg contMDiff_const h
    (tendsSmoothly_const_family (f := fun t _ => -∫ z, f t z ∂haar 3) (.of_forall fun _ => rfl)
      h1.neg)

/-- The family without its means is smooth. -/
theorem isSmoothFunctionFamily_sub_mean (hf : IsSmoothFunctionFamily f) :
    IsSmoothFunctionFamily fun t y => f t y - ∫ z, f t z ∂haar 3 :=
  hf.sub (contMDiff_family_of_contDiff (contDiff_integral_family hf))

end Mean

/-- The mean of a function without its mean. -/
theorem integral_sub_mean_eq_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {g : FlatTorus 3 → V} (hg : Continuous g) :
    ∫ y, g y - ∫ z, g z ∂haar 3 ∂haar 3 = 0 := by
  rw [integral_sub (integrable_of_continuous_torus hg) (integrable_const _)]
  simp

section Form

/-- The curl of a form is a component of its image under the Dirac operator. -/
theorem inner_imQ_flatDirac {b : FlatTorus 3 → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (y : FlatTorus 3) (k : Fin 3) :
    ⟪imQ (Pi.single k 1), flatDirac (fun y => imQ (b y)) y⟫ =
      -starCurvature isLocalFrameOn_torus (torusFrame 0) b y k := by
  rw [flatDirac_imQ hb]
  fin_cases k <;> simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

variable {x : ℝ → FlatTorus 3 → Fin 3 → ℝ} (hx : IsSmoothFunctionFamily x) {c : ℝ → Fin 3 → ℝ}
  (hd : ∀ t y, deriv (fun s => x s y) t =
    -(starCurvature isLocalFrameOn_torus (torusFrame 0) (x t) y + x t y + c t))
include hx hd

/-- **Convergent paths of one-forms** which move by minus the curl, the identity and constants are
constant in space. -/
theorem eq_mean_of_curl_flow {x₀ x₁ : FlatTorus 3 → Fin 3 → ℝ}
    (hx₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x₀) (hx₁ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x₁)
    (h0 : TendsSmoothly (torusFrame (d := 3)) atBot x x₀)
    (h1 : TendsSmoothly (torusFrame (d := 3)) atTop x x₁) (t : ℝ) (y : FlatTorus 3) :
    x t y = ∫ z, x t z ∂haar 3 := by
  set X : ℝ → FlatTorus 3 → Fin 3 → ℝ := fun t y => x t y - ∫ z, x t z ∂haar 3 with hX
  have hXs : IsSmoothFunctionFamily X := isSmoothFunctionFamily_sub_mean hx
  have hX' (t : ℝ) (y : FlatTorus 3) : deriv (fun s => X s y) t =
      -(starCurvature isLocalFrameOn_torus (torusFrame 0) (X t) y + X t y) := by
    have h3 := (hx.differentiableAt y t).hasDerivAt.fun_sub (hasDerivAt_integral_family hx t)
    have i1 := integrable_of_continuous_torus
      (contMDiff_starCurvature_torus (hx.contMDiff t)).continuous
    have i2 := integrable_of_continuous_torus (hx.contMDiff t).continuous
    rw [hX, h3.deriv, starCurvature_torus_sub_const (hx.contMDiff t)]
    simp only [hd]
    rw [integral_neg, integral_add (i1.fun_add i2) (integrable_const _), integral_add i1 i2,
      integral_starCurvature_torus (hx.contMDiff t)]
    simp only [integral_const, probReal_univ, one_smul]
    abel
  have hB (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (X t y) :=
    imQCLM.contMDiff.comp (hXs.contMDiff t)
  -- the limits vanish
  have hlim {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) [l.NeBot] {g : FlatTorus 3 → Fin 3 → ℝ}
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ g) (h : TendsSmoothly (torusFrame (d := 3)) l x g) :
      TendsSmoothly (torusFrame (d := 3)) l (fun t y => imQ (X t y)) fun _ => 0 := by
    set G : FlatTorus 3 → Fin 3 → ℝ := fun y => g y - ∫ z, g z ∂haar 3
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ G := hg.sub contMDiff_const
    have h2 : TendsSmoothly (torusFrame (d := 3)) l X G :=
        tendsSmoothly_sub_mean hx.contMDiff hg h
    have h3 : TendsSmoothly (torusFrame (d := 3)) l (fun t y => imQ (X t y)) fun y => imQ (G y) :=
      tendsSmoothly_clm_apply isLocalFrameOn_torus hXs.contMDiff hG (A := fun _ => imQCLM)
        contMDiff_const h2
    have h4 : starCurvature isLocalFrameOn_torus (torusFrame 0) G = -G := by
      funext y k
      have h5 : Tendsto (fun t => flatDirac (fun y => imQ (X t y)) y) l
          (𝓝 (flatDirac (fun y => imQ (G y)) y)) := Metric.tendsto_nhds.2 fun ε hε =>
        (eventually_norm_flatDirac_sub_lt h3 ε hε).mono fun t ht =>
          (dist_eq_norm _ _).trans_lt (ht y)
      have h6 := (tendsto_const_nhds (x := imQ (Pi.single k 1))).inner h5 (𝕜 := ℝ)
      simp only [inner_imQ_flatDirac (hXs.contMDiff _), inner_imQ_flatDirac hG] at h6
      have h7 : Tendsto (fun t => X t y k) l (𝓝 (G y k)) := tendsto_pi_nhds.1 (h2.tendsto y) k
      have h8 := eq_zero_of_tendsto_deriv hl (fun t =>
        hasDerivAt_pi.1 (hXs.differentiableAt y t).hasDerivAt k) h7 (by
          simp only [hX', Pi.neg_apply, Pi.add_apply, neg_add]
          exact h6.sub h7)
      rw [Pi.neg_apply, Pi.neg_apply]
      linarith
    have h5 := eq_zero_of_starCurvature_eq_neg hG (integral_sub_mean_eq_zero hg.continuous) h4
    rw [h5] at h3
    simp only [Pi.zero_apply, show imQ 0 = 0 from map_zero imQCLM] at h3
    exact h3
  have ht {l : Filter ℝ} [l.IsCountablyGenerated]
      (h : TendsSmoothly (torusFrame (d := 3)) l (fun t y => imQ (X t y)) fun _ => 0) :
      Tendsto (fun t => ∫ y, ‖imQ (X t y)‖ ^ 2 - ⟪imQ (X t y), flatDirac (fun y => imQ (X t y)) y⟫
        ∂haar 3) l (𝓝 0) := by
    have h3 := tendsto_integral_inner (g := fun _ => 0) (g' := fun _ => 0)
      (fun t => (hB t).continuous) (fun t => (hB t).continuous) continuous_const continuous_const
      (h []) (h [])
    have h4 := h3.sub (tendsto_energy h hB contMDiff_const)
    rw [show (∫ _ : FlatTorus 3, ⟪(0 : ℍ[ℝ]), 0⟫ ∂haar 3) -
      ∫ y : FlatTorus 3, ⟪(0 : ℍ[ℝ]), flatDirac (fun _ => 0) y⟫ ∂haar 3 = 0 by
        simp only [inner_zero_left, integral_zero, sub_zero]] at h4
    simp only [real_inner_self_eq_norm_sq] at h4
    refine h4.congr fun t => (integral_sub ?_ ?_).symm
    · exact integrable_of_continuous_torus ((hB t).continuous.norm.pow 2)
    · exact integrable_of_continuous_torus
        ((hB t).continuous.inner (contMDiff_flatDirac (hB t)).continuous)
  exact sub_eq_zero.1 (congrFun (eq_zero_of_curl_flow hXs
    (fun t => integral_sub_mean_eq_zero (hx.contMDiff t).continuous) hX'
      (ht (hlim (.inl rfl) hx₀ h0)) (ht (hlim (.inr rfl) hx₁ h1)) t) y)

end Form

section Spinor

variable {φ : ℝ → FlatTorus 3 → ℍ[ℝ]} (hφ : IsSmoothFunctionFamily φ) {l : ℝ → ℝ} {c : ℝ → ℍ[ℝ]}
  (hl : Continuous l) (hd : ∀ t y, deriv (fun s => φ s y) t =
    -(flatDirac (φ t) y + φ t y * unitI - l t • φ t y + c t))
include hφ hl hd

/-- **Convergent paths of spinors** which move by the Dirac operator, multiplication by `i`, small
numbers and constants are constant in space. -/
theorem eq_mean_of_dirac_flow {g₀ g₁ : FlatTorus 3 → ℍ[ℝ]}
    (hg₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g₀) (hg₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g₁)
    (h0 : TendsSmoothly (torusFrame (d := 3)) atBot φ g₀)
    (h1 : TendsSmoothly (torusFrame (d := 3)) atTop φ g₁) {l₀ l₁ : ℝ} (hl₀ : Tendsto l atBot (𝓝 l₀))
    (hl₁ : Tendsto l atTop (𝓝 l₁)) (hl₀' : l₀ ≤ 1) (hl₁' : -1 ≤ l₁) (t : ℝ) (y : FlatTorus 3) :
    φ t y = ∫ z, φ t z ∂haar 3 := by
  set F : ℝ → FlatTorus 3 → ℍ[ℝ] := fun t y => φ t y - ∫ z, φ t z ∂haar 3 with hF
  have hFs : IsSmoothFunctionFamily F := isSmoothFunctionFamily_sub_mean hφ
  have hF' (t : ℝ) (y : FlatTorus 3) : deriv (fun s => F s y) t =
      -(flatDirac (F t) y + F t y * unitI - l t • F t y) := by
    have h3 := (hφ.differentiableAt y t).hasDerivAt.fun_sub (hasDerivAt_integral_family hφ t)
    have hc := (hφ.contMDiff t).continuous
    have i1 := integrable_of_continuous_torus (contMDiff_flatDirac (hφ.contMDiff t)).continuous
    have i2 : Integrable (fun y => φ t y * unitI) (haar 3) :=
      integrable_of_continuous_torus (by fun_prop)
    have i3 := integrable_of_continuous_torus hc
    have h4 : ∫ y, φ t y * unitI ∂haar 3 = (∫ y, φ t y ∂haar 3) * unitI :=
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip unitI).integral_comp_comm i3
    rw [hF, h3.deriv, flatDirac_sub_const (hφ.contMDiff t)]
    simp only [hd]
    rw [integral_neg, integral_add ((i1.fun_add i2).sub' (i3.fun_smul (l t))) (integrable_const _),
      integral_sub (i1.fun_add i2) (i3.fun_smul (l t)), integral_add i1 i2,
      integral_flatDirac (hφ.contMDiff t), h4, integral_smul, sub_mul]
    simp only [integral_const, probReal_univ, one_smul]
    module
  -- the limits vanish
  have hlim {f : Filter ℝ} (hf : f = atBot ∨ f = atTop) [f.NeBot] [f.IsCountablyGenerated]
      {g : FlatTorus 3 → ℍ[ℝ]} {k : ℝ} (hk : Tendsto l f (𝓝 k))
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (h : TendsSmoothly (torusFrame (d := 3)) f φ g) :
      Tendsto (fun t => ∫ y, ⟪F t y, flatDirac (F t) y⟫ ∂haar 3) f (𝓝 0) := by
    set G : FlatTorus 3 → ℍ[ℝ] := fun y => g y - ∫ z, g z ∂haar 3
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G := hg.sub contMDiff_const
    have h2 : TendsSmoothly (torusFrame (d := 3)) f F G :=
        tendsSmoothly_sub_mean hφ.contMDiff hg h
    have h4 (y : FlatTorus 3) : G y = 0 := by
      refine eq_zero_of_flatDirac_add_mul hG (s := k) (fun y => ?_) y
      set L : ℍ[ℝ] := flatDirac G y + G y * unitI - k • G y
      have h5 : Tendsto (fun t => flatDirac (F t) y) f (𝓝 (flatDirac G y)) :=
        Metric.tendsto_nhds.2 fun ε hε =>
          (eventually_norm_flatDirac_sub_lt h2 ε hε).mono fun t ht =>
            (dist_eq_norm _ _).trans_lt (ht y)
      have h6 : Tendsto (fun t => F t y) f (𝓝 (G y)) := h2.tendsto y
      have h7 : Tendsto (fun t => -⟪L, flatDirac (F t) y + F t y * unitI - l t • F t y⟫) f
          (𝓝 (-⟪L, L⟫)) :=
        (tendsto_const_nhds.inner ((h5.add (h6.mul_const unitI)).sub (hk.smul h6))).neg
      have h8 := eq_zero_of_tendsto_deriv hf (f := fun t => ⟪L, F t y⟫) (fun t => by
        have h9 := (hasDerivAt_const t L).inner ℝ (hFs.differentiableAt y t).hasDerivAt
        rw [hF', inner_neg_right, inner_zero_left, add_zero] at h9
        exact h9) (tendsto_const_nhds.inner h6) h7
      exact inner_self_eq_zero.1 (neg_eq_zero.1 h8)
    have h5 := tendsto_energy h2 hFs.contMDiff hG
    simpa only [h4, inner_zero_left, integral_zero] using h5
  have hpi := Real.pi_gt_three
  refine sub_eq_zero.1 (eq_zero_of_turned_flow hFs
    (fun t => integral_sub_mean_eq_zero (hφ.contMDiff t).continuous) hl hF'
      (hlim (.inl rfl) hl₀ hg₀ h0) (hlim (.inr rfl) hl₁ hg₁ h1) ?_ ?_ t y)
  · filter_upwards [hl₀.eventually_lt_const (u := 2) (by linarith)] with t h
    linarith
  · filter_upwards [hl₁.eventually_const_lt (u := -2) (by linarith)] with t h
    linarith

end Spinor

end FurtherTheory.TorusCube
