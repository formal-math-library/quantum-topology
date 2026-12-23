/-
The Dirac operator of the trivial connection on the flat three-torus: symmetry, its spectral gap and
the energy of a path of spinors.
-/
import Canon.Lemmas.Manifold.TorusTimeFamily
import Canon.Lemmas.MonopoleFloer.FlatTorusLine
import Canon.Lemmas.MonopoleFloer.FlatTorusModel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathSize

/-!
# The Dirac operator of the trivial connection on the flat three-torus

## Main definition

* `TorusCube.flatDirac`: the operator.

## Main results

* `TorusCube.integral_norm_flatDirac_ge`: its spectral gap.
* `TorusCube.eq_zero_of_turned_flow`, `TorusCube.eq_zero_of_curl_flow`: the paths of
  spinors and one-forms of mean zero that decay at both ends.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily deriv_frameDeriv)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The Dirac operator of the trivial connection, `φ ↦ -∑ eᵢ ∂ᵢ φ`. -/
def flatDirac (φ : FlatTorus 3 → ℍ[ℝ]) : FlatTorus 3 → ℍ[ℝ] := fun y =>
  -∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i φ y

variable {φ η : FlatTorus 3 → ℍ[ℝ]}

/-- Left multiplication by an imaginary unit is skew. -/
theorem inner_imQ_mul (v : Fin 3 → ℝ) (x y : ℍ[ℝ]) : ⟪x, imQ v * y⟫ = -⟪imQ v * x, y⟫ := by
  simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The square norm of an imaginary quaternion. -/
theorem norm_imQ_sq (v : Fin 3 → ℝ) : ‖imQ v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The components of an imaginary quaternion are determined by it. -/
theorem eq_zero_of_imQ_eq_zero {v : Fin 3 → ℝ} (h : imQ v = 0) : v = 0 := by
  funext k
  have h1 := congrArg (fun x : ℍ[ℝ] => ![x.imI, x.imJ, x.imK] k) h
  fin_cases k <;> simpa [imQ_imI, imQ_imJ, imQ_imK] using h1

/-- The image of a smooth spinor is smooth. -/
theorem contMDiff_flatDirac (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (flatDirac φ) :=
  (ContMDiff.sum fun i _ => (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))).contMDiff.comp
    (contMDiff_frameDeriv_torusFrame hφ i)).neg

/-- **The operator is symmetric.** -/
theorem integral_inner_flatDirac (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
    ∫ y, ⟪φ y, flatDirac η y⟫ ∂haar 3 = ∫ y, ⟪flatDirac φ y, η y⟫ ∂haar 3 := by
  set f : Fin 3 → FlatTorus 3 → ℝ := fun i y => ⟪φ y, imQ (Pi.single i 1) * η y⟫
  have hi (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (Pi.single i 1) * η y :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))).contMDiff.comp hη
  have hf (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f i) :=
    contMDiff_bilin (innerSL ℝ) hφ (hi i)
  have hd (i : Fin 3) (y : FlatTorus 3) : frameDeriv torusFrame i (f i) y =
      -⟪imQ (Pi.single i 1) * frameDeriv torusFrame i φ y, η y⟫ +
        ⟪φ y, imQ (Pi.single i 1) * frameDeriv torusFrame i η y⟫ := by
    have h1 := frameDeriv_fun_bilin torusFrame i (innerSL ℝ) (hφ.mdifferentiableAt (by simp))
      ((hi i).mdifferentiableAt (x := y) (by simp))
    have h2 : frameDeriv torusFrame i (fun y => imQ (Pi.single i 1) * η y) y =
        imQ (Pi.single i 1) * frameDeriv torusFrame i η y :=
      frameDeriv_clm_apply torusFrame i (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1)))
        (hη.mdifferentiableAt (by simp))
    rw [h2] at h1
    refine h1.trans (congrArg (· + _) ?_)
    exact inner_imQ_mul _ _ _
  have h1 (y : FlatTorus 3) : ⟪φ y, flatDirac η y⟫ =
      ⟪flatDirac φ y, η y⟫ - ∑ i, frameDeriv torusFrame i (f i) y := by
    simp only [flatDirac, inner_neg_left, inner_neg_right, inner_sum, sum_inner, hd,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have h2 (i : Fin 3) : Integrable (frameDeriv torusFrame i (f i)) (haar 3) :=
    integrable_of_continuous_torus (contMDiff_frameDeriv_torusFrame (hf i) i).continuous
  have h3 : Integrable (fun y => ⟪flatDirac φ y, η y⟫) (haar 3) := integrable_of_continuous_torus
    ((contMDiff_flatDirac hφ).continuous.inner hη.continuous)
  simp only [h1]
  rw [integral_sub h3 (integrable_finsetSum _ fun i _ => h2 i),
    integral_finsetSum _ fun i _ => h2 i,
    Finset.sum_eq_zero fun i _ => integral_frameDeriv_eq_zero (hf i) i, sub_zero]

/-- Its values have mean zero. -/
theorem integral_flatDirac (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ∫ y, flatDirac φ y ∂haar 3 = 0 := by
  have h (i : Fin 3) : Continuous (frameDeriv torusFrame i φ) :=
    (contMDiff_frameDeriv_torusFrame hφ i).continuous
  have h1 (i : Fin 3) : Integrable (fun y => imQ (Pi.single i 1) * frameDeriv torusFrame i φ y)
      (haar 3) := integrable_of_continuous_torus (continuous_const.mul (h i))
  unfold flatDirac
  rw [integral_neg, integral_finsetSum _ fun i _ => h1 i, Finset.sum_eq_zero, neg_zero]
  exact fun i _ => ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))).integral_comp_comm
    (integrable_of_continuous_torus (h i))).trans (by
      rw [integral_frameDeriv_eq_zero hφ i, map_zero])

/-- **The spectral gap.** -/
theorem integral_norm_flatDirac_ge (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (h0 : ∫ y, φ y ∂haar 3 = 0) :
    4 * Real.pi ^ 2 * ∫ y, ‖φ y‖ ^ 2 ∂haar 3 ≤ ∫ y, ‖flatDirac φ y‖ ^ 2 ∂haar 3 := by
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ := ContinuousLinearMap.inl ℝ ℍ[ℝ] _ with hL
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ fun q => L (φ q) :=
    L.contMDiff.comp hφ
  have key := integral_tripleNormSq_principal_ge (G := fun q => L (φ q))
    (dG := fun m => frameDeriv torusFrame m fun q => L (φ q))
    (memLp_haar_of_continuous hG.continuous 2)
    (fun m => memLp_haar_of_continuous (contMDiff_frameDeriv_torusFrame hG m).continuous 2)
    (fun m => isWeakFrameDeriv_torusFrame
      ((contDiff_comp_proj_of_contMDiff hG).of_le (by simp)) m)
    (by rw [L.integral_comp_comm (integrable_of_continuous_torus hφ.continuous), h0, map_zero])
  have e (q : FlatTorus 3) : ∑ m, torusPrincipal (Pi.single m 1)
      (frameDeriv torusFrame m (fun q => L (φ q)) q) = L (-flatDirac φ q) := by
    rw [flatDirac, neg_neg, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [frameDeriv_clm_apply torusFrame m L (hφ.mdifferentiableAt (by simp))]
    simp [torusPrincipal, hL, Pi.single_apply]
    rfl
  have e1 (x : ℍ[ℝ]) : tripleNormSq ((x, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) = ‖x‖ ^ 2 :=
    tripleNormSq_spinor x
  simp only [e] at key
  simpa only [hL, ContinuousLinearMap.inl_apply, e1, norm_neg] using key

/-- The operator applied to a smooth path of spinors. -/
theorem isSmoothFunctionFamily_flatDirac {F : ℝ → FlatTorus 3 → ℍ[ℝ]}
    (hF : IsSmoothFunctionFamily F) : IsSmoothFunctionFamily fun t => flatDirac (F t) :=
  (IsSmoothFunctionFamily.sum fun i => (hF.frameDeriv isLocalFrameOn_torus i).clm_comp
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1)))).clm_comp (-.id ℝ ℍ[ℝ])

/-- **The derivative of the energy** of a path of spinors. -/
theorem hasDerivAt_energy {F : ℝ → FlatTorus 3 → ℍ[ℝ]} (hF : IsSmoothFunctionFamily F) (t : ℝ) :
    HasDerivAt (fun t => ∫ y, ⟪F t y, flatDirac (F t) y⟫ ∂haar 3)
      (2 * ∫ y, ⟪deriv (fun s => F s y) t, flatDirac (F t) y⟫ ∂haar 3) t := by
  have hD := isSmoothFunctionFamily_flatDirac hF
  have h1 := hasDerivAt_integral_family (f := fun p : ℝ × FlatTorus 3 =>
    ⟪F p.1 p.2, flatDirac (F p.1) p.2⟫) (contMDiff_bilin (innerSL ℝ) hF hD) t
  refine h1.congr_deriv ?_
  have hF' := hF.deriv.contMDiff t
  have h2 (y : FlatTorus 3) : deriv (fun s => flatDirac (F s) y) t =
      flatDirac (fun y => deriv (fun s => F s y) t) y := by
    have h (i : Fin 3) : HasDerivAt (fun s => frameDeriv torusFrame i (F s) y)
        (frameDeriv torusFrame i (fun y => deriv (fun s => F s y) t) y) t := by
      rw [← deriv_frameDeriv hF i t y]
      exact ((hF.frameDeriv isLocalFrameOn_torus i).differentiableAt y t).hasDerivAt
    exact (HasDerivAt.fun_sum fun i _ => (h i).const_mul (imQ (Pi.single i 1))).fun_neg.deriv
  have h3 (y : FlatTorus 3) : deriv (fun s => ⟪F s y, flatDirac (F s) y⟫) t =
      ⟪F t y, flatDirac (fun y => deriv (fun s => F s y) t) y⟫ +
        ⟪deriv (fun s => F s y) t, flatDirac (F t) y⟫ := by
    rw [← h2]
    exact ((hF.differentiableAt y t).hasDerivAt.inner ℝ (hD.differentiableAt y t).hasDerivAt).deriv
  have i1 : Integrable (fun y => ⟪F t y, flatDirac (fun y => deriv (fun s => F s y) t) y⟫)
      (haar 3) := integrable_of_continuous_torus
    ((hF.contMDiff t).continuous.inner (contMDiff_flatDirac hF').continuous)
  have i2 : Integrable (fun y => ⟪deriv (fun s => F s y) t, flatDirac (F t) y⟫) (haar 3) :=
    integrable_of_continuous_torus
      (hF'.continuous.inner (contMDiff_flatDirac (hF.contMDiff t)).continuous)
  simp only [h3]
  rw [integral_add i1 i2, integral_inner_flatDirac (hF.contMDiff t) hF', two_mul]
  simp only [real_inner_comm]

/-- A function with `h' = 2 λ h - 2 g` and `c |h| ≤ g` that tends to zero at `-∞` is not positive,
if `λ ≤ c` early. -/
private theorem nonpos_of_growth {h g l : ℝ → ℝ} {c : ℝ} (hl : Continuous l)
    (hd : ∀ t, HasDerivAt h (2 * l t * h t - 2 * g t) t) (hg : ∀ t, c * |h t| ≤ g t)
    (h0 : Tendsto h atBot (𝓝 0)) (hc : ∀ᶠ t in atBot, l t ≤ c) (hc0 : 0 ≤ c) (t : ℝ) : h t ≤ 0 := by
  set W : ℝ → ℝ := fun t => Real.exp (2 * c * t - 2 * ∫ s in (0 : ℝ)..t, l s)
  have hW (t : ℝ) : HasDerivAt W ((2 * c - 2 * l t) * W t) t := by
    refine ((((hasDerivAt_id t).const_mul (2 * c)).fun_sub
      ((hl.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul 2)).exp).congr_deriv ?_
    simp only [id_eq, mul_one, W]
    ring
  have hW0 (t : ℝ) : 0 < W t := Real.exp_pos _
  have hK : Antitone fun t => h t * W t := antitone_of_hasDerivAt_nonpos
    (fun t => (hd t).fun_mul (hW t)) fun t => by
      have h1 := (mul_le_mul_of_nonneg_left (le_abs_self (h t)) hc0).trans (hg t)
      have h2 : (2 * l t * h t - 2 * g t) * W t + h t * ((2 * c - 2 * l t) * W t) =
        -(2 * (g t - c * h t) * W t) := by ring
      simp only [Pi.zero_apply]
      rw [h2]
      exact neg_nonpos.2 (mul_nonneg (by linarith) (hW0 t).le)
  obtain ⟨T, hT⟩ := eventually_atBot.1 hc
  have hb (s : ℝ) (hs : s ≤ T) : W s ≤ W T := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic T)
      (fun s _ => (hW s).continuousAt.continuousWithinAt)
      (fun s _ => (hW s).differentiableAt.differentiableWithinAt) (fun s h => ?_) hs self_mem_Iic hs
    rw [(hW s).deriv]
    exact mul_nonneg (by linarith [hT s (interior_subset (s := Iic T) h)]) (hW0 s).le
  have h2 : Tendsto (fun t => h t * W t) atBot (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => |h t| * W T) ?_ (by simpa using h0.abs.mul_const (W T))
    filter_upwards [eventually_le_atBot T] with s hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hW0 s)]
    exact mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg _)
  exact nonpos_of_mul_nonpos_left (hK.ge_of_tendsto h2 t) (hW0 t)

/-- **A function which grows fast or decays fast** and tends to zero at both ends vanishes. -/
theorem eq_zero_of_growth {h g l : ℝ → ℝ} {c : ℝ} (hl : Continuous l)
    (hd : ∀ t, HasDerivAt h (2 * l t * h t - 2 * g t) t) (hg : ∀ t, c * |h t| ≤ g t) (hc : 0 ≤ c)
    (h0 : Tendsto h atBot (𝓝 0)) (h1 : Tendsto h atTop (𝓝 0)) (hl0 : ∀ᶠ t in atBot, l t ≤ c)
    (hl1 : ∀ᶠ t in atTop, -c ≤ l t) (t : ℝ) : h t = 0 ∧ g t = 0 := by
  have hz : h = 0 := by
    funext t
    refine le_antisymm (nonpos_of_growth hl hd hg h0 hl0 hc t) ?_
    have h2 := nonpos_of_growth (h := fun t => -h (-t)) (g := fun t => g (-t))
      (l := fun t => -l (-t)) (hl.comp continuous_neg).neg (fun t => ?_)
      (fun t => by simpa using hg (-t))
      (by simpa using (h1.comp tendsto_neg_atBot_atTop).neg)
      ((tendsto_neg_atBot_atTop.eventually hl1).mono fun t ht => by linarith) hc (-t)
    · simpa using h2
    · refine (((hd (-t)).comp t (hasDerivAt_neg t)).fun_neg).congr_deriv ?_
      ring
  refine ⟨congrFun hz t, ?_⟩
  have h2 := hd t
  rw [hz] at h2
  have h3 := h2.unique (hasDerivAt_const t (0 : ℝ))
  rw [Pi.zero_apply, mul_zero, zero_sub] at h3
  linarith

/-- The energy is bounded by the size of the image. -/
theorem two_pi_mul_abs_energy_le (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (h0 : ∫ y, φ y ∂haar 3 = 0) : 2 * Real.pi * |∫ y, ⟪φ y, flatDirac φ y⟫ ∂haar 3| ≤
      ∫ y, ‖flatDirac φ y‖ ^ 2 ∂haar 3 := by
  have hc := hφ.continuous
  have hd := (contMDiff_flatDirac hφ).continuous
  have i1 : Integrable (fun y => ‖φ y‖ ^ 2) (haar 3) := integrable_of_continuous_torus (by fun_prop)
  have i2 : Integrable (fun y => ‖flatDirac φ y‖ ^ 2) (haar 3) :=
    integrable_of_continuous_torus (by fun_prop)
  have i3 : Integrable (fun y => 4 * Real.pi * |⟪φ y, flatDirac φ y⟫|) (haar 3) :=
    integrable_of_continuous_torus (by fun_prop)
  have h1 : ∫ y, 4 * Real.pi * |⟪φ y, flatDirac φ y⟫| ∂haar 3 ≤
      ∫ y, 4 * Real.pi ^ 2 * ‖φ y‖ ^ 2 + ‖flatDirac φ y‖ ^ 2 ∂haar 3 := by
    refine integral_mono i3 ((i1.const_mul _).add i2) fun y => ?_
    have h2 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (φ y) (flatDirac φ y))
      (by positivity : 0 ≤ 4 * Real.pi)
    dsimp only
    nlinarith [sq_nonneg (2 * Real.pi * ‖φ y‖ - ‖flatDirac φ y‖)]
  rw [integral_add (i1.const_mul _) i2, integral_const_mul, integral_const_mul] at h1
  have h2 := abs_integral_le_integral_abs (μ := haar 3) (f := fun y => ⟪φ y, flatDirac φ y⟫)
  have h3 := integral_norm_flatDirac_ge hφ h0
  nlinarith [Real.pi_pos]

/-- Only zero has a vanishing image of mean zero. -/
theorem eq_zero_of_flatDirac (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (h0 : ∫ y, φ y ∂haar 3 = 0)
    (h : ∫ y, ‖flatDirac φ y‖ ^ 2 ∂haar 3 = 0) (y : FlatTorus 3) : φ y = 0 := by
  have h1 := integral_norm_flatDirac_ge hφ h0
  rw [h] at h1
  have h2 : 0 ≤ ∫ y, ‖φ y‖ ^ 2 ∂haar 3 := integral_nonneg fun y => by positivity
  have h3 : ∫ y, ‖φ y‖ ^ 2 ∂haar 3 = 0 := by nlinarith [pow_pos Real.pi_pos 2]
  simpa using eq_zero_of_integral_eq_zero (hφ.continuous.norm.pow 2) (fun y => sq_nonneg _) h3 y

/-- The operator commutes with right multiplication. -/
theorem flatDirac_mul_const (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (c : ℍ[ℝ]) (y : FlatTorus 3) :
    flatDirac (fun y => φ y * c) y = flatDirac φ y * c := by
  have h (i : Fin 3) : frameDeriv torusFrame i (fun y => φ y * c) y =
      frameDeriv torusFrame i φ y * c :=
    frameDeriv_clm_apply torusFrame i ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip c)
      (hφ.mdifferentiableAt (by simp))
  simp only [flatDirac, h, neg_mul, Finset.sum_mul, mul_assoc]

/-- Right multiplication by `i` is skew. -/
theorem inner_mul_unitI (x y : ℍ[ℝ]) : ⟪x, y * unitI⟫ = -⟪x * unitI, y⟫ := by
  simp [Quaternion.inner_def, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- A spinor times `i` is orthogonal to its image. -/
theorem integral_inner_mul_unitI_flatDirac (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ∫ y, ⟪φ y * unitI, flatDirac φ y⟫ ∂haar 3 = 0 := by
  have h2 := integral_inner_flatDirac
    (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip unitI).contMDiff.comp hφ) hφ
  have h3 (y : FlatTorus 3) : ⟪flatDirac (fun y => φ y * unitI) y, φ y⟫ =
      -⟪φ y * unitI, flatDirac φ y⟫ := by
    rw [flatDirac_mul_const hφ, real_inner_comm, inner_mul_unitI]
  have h4 := h2.trans (integral_congr_ae (.of_forall h3))
  rw [integral_neg] at h4
  exact self_eq_neg.1 h4

/-- **A path of spinors of mean zero** which moves by the turned Dirac flow and whose energy tends
to zero at both ends vanishes. -/
theorem eq_zero_of_turned_flow {F : ℝ → FlatTorus 3 → ℍ[ℝ]} (hF : IsSmoothFunctionFamily F)
    (h0 : ∀ t, ∫ y, F t y ∂haar 3 = 0) {l : ℝ → ℝ} (hl : Continuous l)
    (hd : ∀ t y, deriv (fun s => F s y) t =
      -(flatDirac (F t) y + F t y * unitI - l t • F t y))
    (hb : Tendsto (fun t => ∫ y, ⟪F t y, flatDirac (F t) y⟫ ∂haar 3) atBot (𝓝 0))
    (ht : Tendsto (fun t => ∫ y, ⟪F t y, flatDirac (F t) y⟫ ∂haar 3) atTop (𝓝 0))
    (hl0 : ∀ᶠ t in atBot, l t ≤ 2 * Real.pi) (hl1 : ∀ᶠ t in atTop, -(2 * Real.pi) ≤ l t)
    (t : ℝ) (y : FlatTorus 3) : F t y = 0 := by
  refine eq_zero_of_flatDirac (hF.contMDiff t) (h0 t) (eq_zero_of_growth hl (fun t => ?_) (fun t =>
    two_pi_mul_abs_energy_le (hF.contMDiff t) (h0 t)) Real.two_pi_pos.le hb ht hl0 hl1 t).2 y
  refine (hasDerivAt_energy hF t).congr_deriv ?_
  have hs := hF.contMDiff t
  have hc := hs.continuous
  have hc' := (contMDiff_flatDirac hs).continuous
  have h4 (y : FlatTorus 3) : ⟪deriv (fun s => F s y) t, flatDirac (F t) y⟫ =
      l t * ⟪F t y, flatDirac (F t) y⟫ - ‖flatDirac (F t) y‖ ^ 2 -
        ⟪F t y * unitI, flatDirac (F t) y⟫ := by
    rw [hd, inner_neg_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  have i1 : Integrable (fun y => ⟪F t y, flatDirac (F t) y⟫) (haar 3) :=
    integrable_of_continuous_torus (by fun_prop)
  have i2 : Integrable (fun y => ‖flatDirac (F t) y‖ ^ 2) (haar 3) :=
    integrable_of_continuous_torus (by fun_prop)
  have i3 : Integrable (fun y => ⟪F t y * unitI, flatDirac (F t) y⟫) (haar 3) :=
    integrable_of_continuous_torus (by fun_prop)
  simp only [h4]
  rw [integral_sub ((i1.const_mul _).sub' i2) i3, integral_sub (i1.const_mul _) i2,
    integral_inner_mul_unitI_flatDirac hs, integral_const_mul]
  ring

/-- The square of the operator is minus the sum of the second derivatives. -/
theorem flatDirac_flatDirac (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (y : FlatTorus 3) :
    flatDirac (flatDirac φ) y =
      -∑ i, frameDeriv torusFrame i (frameDeriv torusFrame i φ) y := by
  have hc (i j : Fin 3) := frameDeriv_torusFrame_comm (contDiff_comp_proj_of_contMDiff hφ) i j y
  set L : (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
    -∑ j, ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single j 1)) ∘L ContinuousLinearMap.proj j
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℍ[ℝ]) ∞ fun y j => frameDeriv torusFrame j φ y :=
    contMDiff_pi_space.2 fun j => contMDiff_frameDeriv_torusFrame hφ j
  have hL (x : Fin 3 → ℍ[ℝ]) : L x = -∑ j, imQ (Pi.single j 1) * x j := by simp [L]
  have h1 (i : Fin 3) : frameDeriv torusFrame i (flatDirac φ) y =
      -∑ j, imQ (Pi.single j 1) * frameDeriv torusFrame i (frameDeriv torusFrame j φ) y := by
    have h2 := frameDeriv_clm_apply torusFrame i L (hG.mdifferentiableAt (x := y) (by simp))
    simp only [hL] at h2
    refine h2.trans (congrArg Neg.neg (Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_))
    exact (frameDeriv_clm_apply torusFrame i (ContinuousLinearMap.proj (R := ℝ) j)
      (hG.mdifferentiableAt (x := y) (by simp))).symm
  rw [flatDirac]
  simp only [h1, Fin.sum_univ_three, hc 1 0, hc 2 0, hc 2 1]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The operator on one-forms, as imaginary quaternions: the divergence and minus the curl. -/
theorem flatDirac_imQ {b : FlatTorus 3 → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (y : FlatTorus 3) :
    flatDirac (fun y => imQ (b y)) y = (∑ i, frameDeriv torusFrame i (fun z => b z i) y : ℝ) -
      imQ (starCurvature isLocalFrameOn_torus (torusFrame 0) b y) := by
  have h1 (i : Fin 3) : frameDeriv torusFrame i (fun y => imQ (b y)) y =
      imQ fun k => frameDeriv torusFrame i (fun z => b z k) y := by
    refine (frameDeriv_clm_apply torusFrame i imQCLM (hb.mdifferentiableAt (by simp))).trans
      (congrArg imQ (funext fun k => ?_))
    exact (frameDeriv_clm_apply torusFrame i (ContinuousLinearMap.proj (R := ℝ) k)
      (hb.mdifferentiableAt (x := y) (by simp))).symm
  have e : imQ (starCurvature isLocalFrameOn_torus (torusFrame 0) b y) = imQ fun k =>
      frameDeriv torusFrame (k + 1) (fun y => b y (k + 2)) y -
        frameDeriv torusFrame (k + 2) (fun y => b y (k + 1)) y :=
    congrArg imQ (funext fun k => starCurvature_torus b y k)
  rw [e]
  simp only [flatDirac, h1, Fin.sum_univ_three]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The operator is additive. -/
theorem flatDirac_add (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) (y : FlatTorus 3) :
    flatDirac (fun y => φ y + η y) y = flatDirac φ y + flatDirac η y := by
  have hd (i : Fin 3) : frameDeriv torusFrame i (fun y => φ y + η y) y =
      frameDeriv torusFrame i φ y + frameDeriv torusFrame i η y :=
    frameDeriv_fun_add _ _ (hφ.mdifferentiableAt (by simp)) (hη.mdifferentiableAt (by simp))
  simp only [flatDirac, hd, mul_add, Finset.sum_add_distrib, neg_add]

/-- **No one-form of mean zero is minus its curl.** -/
theorem eq_zero_of_starCurvature_eq_neg {b : FlatTorus 3 → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (h0 : ∫ y, b y ∂haar 3 = 0)
    (h : starCurvature isLocalFrameOn_torus (torusFrame 0) b = -b) : b = 0 := by
  set B : FlatTorus 3 → ℍ[ℝ] := fun y => imQ (b y)
  have hB : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ B := imQCLM.contMDiff.comp hb
  set f : FlatTorus 3 → ℝ := fun y => ∑ i, frameDeriv torusFrame i (fun z => b z i) y
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f :=
    ContMDiff.sum fun i _ => contMDiff_frameDeriv_torusFrame (contMDiff_pi_space.1 hb i) i
  set F : FlatTorus 3 → ℍ[ℝ] := fun y => f y • (1 : ℍ[ℝ])
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F := hf.smul contMDiff_const
  have h1 (y : FlatTorus 3) : flatDirac B y = F y + B y := by
    refine (flatDirac_imQ hb y).trans ?_
    rw [h]
    ext <;> simp [F, B, f, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 (y : FlatTorus 3) : f y = 0 := by
    have h3 := flatDirac_flatDirac hB y
    rw [show flatDirac B = fun y => F y + B y from funext h1, flatDirac_add hF hB, h1] at h3
    have h4 := congrArg (fun x : ℍ[ℝ] => x.re) h3
    have h5 (i : Fin 3) : frameDeriv torusFrame i F y = frameDeriv torusFrame i f y • (1 : ℍ[ℝ]) :=
      frameDeriv_clm_apply torusFrame i ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ]))
        (hf.mdifferentiableAt (by simp))
    have h6 (i : Fin 3) : (frameDeriv torusFrame i (frameDeriv torusFrame i B) y).re = 0 := by
      have h7 : frameDeriv torusFrame i B = fun y => imQ (frameDeriv torusFrame i b y) :=
        funext fun y => frameDeriv_clm_apply torusFrame i imQCLM (hb.mdifferentiableAt (by simp))
      rw [h7]
      exact congrArg (fun x : ℍ[ℝ] => x.re) (frameDeriv_clm_apply torusFrame i imQCLM
        ((contMDiff_frameDeriv_torusFrame hb i).mdifferentiableAt (by simp)))
    simpa [flatDirac, h5, h6, F, B, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] using h4
  have h3 := integral_norm_flatDirac_ge hB (by
    rw [show (0 : ℍ[ℝ]) = imQCLM 0 from (map_zero _).symm, ← h0]
    exact imQCLM.integral_comp_comm (integrable_of_continuous_torus hb.continuous))
  simp only [h1, h2, F, zero_smul, zero_add] at h3
  have h4 : 0 ≤ ∫ y, ‖B y‖ ^ 2 ∂haar 3 := integral_nonneg fun y => sq_nonneg _
  have hp : 1 < 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h5 : ∫ y, ‖B y‖ ^ 2 ∂haar 3 = 0 := by nlinarith
  refine funext fun y => eq_zero_of_imQ_eq_zero ?_
  simpa using eq_zero_of_integral_eq_zero (hB.continuous.norm.pow 2) (fun y => sq_nonneg _) h5 y

/-- **A path of one-forms of mean zero** which moves by minus the curl and the identity, and whose
limits are zero, vanishes. -/
theorem eq_zero_of_curl_flow {x : ℝ → FlatTorus 3 → Fin 3 → ℝ} (hx : IsSmoothFunctionFamily x)
    (h0 : ∀ t, ∫ y, x t y ∂haar 3 = 0)
    (hd : ∀ t y, deriv (fun s => x s y) t =
      -(starCurvature isLocalFrameOn_torus (torusFrame 0) (x t) y + x t y))
    (hb : Tendsto (fun t => ∫ y, ‖imQ (x t y)‖ ^ 2 -
      ⟪imQ (x t y), flatDirac (fun y => imQ (x t y)) y⟫ ∂haar 3) atBot (𝓝 0))
    (ht : Tendsto (fun t => ∫ y, ‖imQ (x t y)‖ ^ 2 -
      ⟪imQ (x t y), flatDirac (fun y => imQ (x t y)) y⟫ ∂haar 3) atTop (𝓝 0)) (t : ℝ) :
    x t = 0 := by
  set B : ℝ → FlatTorus 3 → ℍ[ℝ] := fun t y => imQ (x t y)
  have hB : IsSmoothFunctionFamily B := hx.clm_comp imQCLM
  have hB' (t : ℝ) (y : FlatTorus 3) : deriv (fun s => B s y) t = imQ (deriv (fun s => x s y) t) :=
    (imQCLM.hasFDerivAt.comp_hasDerivAt t (hx.differentiableAt y t).hasDerivAt).deriv
  have hBc (t : ℝ) := (hB.contMDiff t).continuous
  have hDc (t : ℝ) := (contMDiff_flatDirac (hB.contMDiff t)).continuous
  have hBc' (t : ℝ) := (hB.deriv.contMDiff t).continuous
  have h1 (t : ℝ) (y : FlatTorus 3) : ⟪deriv (fun s => B s y) t, B t y - flatDirac (B t) y⟫ =
      -‖deriv (fun s => B s y) t‖ ^ 2 := by
    rw [hB', hd, show flatDirac (B t) y = _ from flatDirac_imQ (hx.contMDiff t) y, norm_imQ_sq]
    simp [Quaternion.inner_def, B, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have h2 (t : ℝ) : HasDerivAt (fun t => ∫ y, ‖B t y‖ ^ 2 - ⟪B t y, flatDirac (B t) y⟫ ∂haar 3)
      (2 * 0 * (∫ y, ‖B t y‖ ^ 2 - ⟪B t y, flatDirac (B t) y⟫ ∂haar 3) -
        2 * ∫ y, ‖deriv (fun s => B s y) t‖ ^ 2 ∂haar 3) t := by
    have i1 (t : ℝ) : Integrable (fun y => ‖B t y‖ ^ 2) (haar 3) :=
      integrable_of_continuous_torus ((hBc t).norm.pow 2)
    have i2 (t : ℝ) : Integrable (fun y => ⟪B t y, flatDirac (B t) y⟫) (haar 3) :=
      integrable_of_continuous_torus ((hBc t).inner (hDc t))
    have h3 := hasDerivAt_integral_family (f := fun p : ℝ × FlatTorus 3 => ‖B p.1 p.2‖ ^ 2)
      ((contMDiff_bilin (innerSL ℝ) hB hB).congr fun p => (real_inner_self_eq_norm_sq _).symm) t
    have h4 := h3.fun_sub (hasDerivAt_energy hB t)
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun t => integral_sub (i1 t) (i2 t))
    have h5 (y : FlatTorus 3) : deriv (fun s => ‖B s y‖ ^ 2) t =
        2 * ⟪deriv (fun s => B s y) t, B t y⟫ := by
      rw [(hB.differentiableAt y t).hasDerivAt.norm_sq.deriv, real_inner_comm]
    have i3 : Integrable (fun y => ⟪deriv (fun s => B s y) t, B t y⟫) (haar 3) :=
      integrable_of_continuous_torus ((hBc' t).inner (hBc t))
    have i4 : Integrable (fun y => ⟪deriv (fun s => B s y) t, flatDirac (B t) y⟫) (haar 3) :=
      integrable_of_continuous_torus ((hBc' t).inner (hDc t))
    simp only [h5]
    rw [integral_const_mul, ← mul_sub, ← integral_sub i3 i4]
    simp only [← inner_sub_right, h1, integral_neg]
    ring
  have h3 := (eq_zero_of_growth (l := fun _ => 0) (c := 0) continuous_const h2 (fun t => by
    rw [zero_mul]
    exact integral_nonneg fun y => sq_nonneg _) le_rfl hb ht (.of_forall fun _ => le_rfl)
      (.of_forall fun _ => neg_zero.le) t).2
  refine eq_zero_of_starCurvature_eq_neg (hx.contMDiff t) (h0 t) (funext fun y => ?_)
  have h4 : deriv (fun s => B s y) t = 0 := by
    simpa using eq_zero_of_integral_eq_zero ((hBc' t).norm.pow 2) (fun y => sq_nonneg _) h3 y
  rw [hB', hd] at h4
  exact eq_neg_of_add_eq_zero_left (neg_eq_zero.1 (eq_zero_of_imQ_eq_zero h4))

end FurtherTheory.TorusCube
