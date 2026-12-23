/-
The Maslov class of the Lagrangians of a knot.
-/
import Canon.Lemmas.Geometry.Conifold.EndMaslov
import Canon.Lemmas.Geometry.Conifold.KnotTorus
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalEnd
import Canon.Lemmas.FurtherProofs.SkeinCount.SegmentLagrangian

/-!
# The Maslov class of the Lagrangians of a knot

Along a deformation of the shifted conormal of a knot the holomorphic volume form does not vanish on
the tangent frames, and on the core of the conormal itself it is real.

## Main result

* `Supplements.IsTorusDeformation.hasZeroMaslovClass`: the Maslov class vanishes.
-/

open ConifoldTransition Real Set
open scoped ContDiff

noncomputable section

namespace SkeinCount

/-- Periodic arguments are carried along homotopies of nowhere vanishing functions. -/
theorem exists_periodic_angle_of_homotopy {A : ℝ × ℝ × ℂ → ℂ} (hc : Continuous A)
    (hne : ∀ p, A p ≠ 0) (hp : ∀ u t v, A (u, t + 2 * π, v) = A (u, t, v)) {w : ℂ}
    (hw : ∀ t, 0 < (A (0, t, 0) * starRingEnd ℂ w).re) (u : ℝ) :
    ∃ θ : ℝ × ℂ → ℝ, Continuous θ ∧ (∀ t v, θ (t + 2 * π, v) = θ (t, v)) ∧
      ∀ x, A (u, x) = (‖A (u, x)‖ : ℂ) * Complex.exp (θ x * Complex.I) := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_periodic_angle (Ω := fun x => A (x.2.re, x.1, 0))
    (hc.comp ((Complex.continuous_re.comp continuous_snd).prodMk
      (continuous_fst.prodMk continuous_const))) (fun x => hne _) (fun t v => hp _ t 0)
    (w := w) (by simpa using hw)
  have hθ (t : ℝ) : A (u, t, 0) * Complex.exp (-θ (t, u) * Complex.I) = ‖A (u, t, 0)‖ := by
    have h := h3 (t, u)
    simp only [Complex.ofReal_re] at h
    conv_lhs => rw [h]
    rw [mul_assoc, ← Complex.exp_add]
    simp
  obtain ⟨φ, g1, g2, g3⟩ := exists_periodic_angle
    (Ω := fun x => A (u, x) * Complex.exp (-θ (x.1, u) * Complex.I))
    ((hc.comp (continuous_const.prodMk continuous_id)).mul (by fun_prop))
    (fun x => mul_ne_zero (hne _) (Complex.exp_ne_zero _)) (fun t v => by simp only [hp, h2])
    (w := 1) (fun t => by
      rw [map_one, mul_one, hθ, Complex.ofReal_re]
      exact norm_pos_iff.2 (hne _))
  refine ⟨fun x => φ x + θ (x.1, u), by fun_prop, fun t v => by simp only [g2, h2], fun x => ?_⟩
  have h := g3 x
  have h1 : ‖Complex.exp (-θ (x.1, u) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h1, mul_one] at h
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, ← h, mul_assoc, ← Complex.exp_add]
  simp

/-- The tangent frame of `S¹ × ℝ²`. -/
def torusFrame : Fin 3 → ℝ × ℂ := ![(1, 0), (0, 1), (0, Complex.I)]

/-- The tangent frame of `S¹ × ℝ²` is linearly independent. -/
theorem linearIndependent_torusFrame : LinearIndependent ℝ torusFrame :=
  Fintype.linearIndependent_iff.2 fun g hg k => by
    simp [Fin.sum_univ_three, torusFrame, Prod.ext_iff, Complex.ext_iff] at hg
    fin_cases k <;> simp [hg]

/-- The value of `Ω` on the frame of the transition of the torus `G`. -/
def frameVolume (G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (x : ℝ × ℂ) : ℂ :=
  holomorphicVolume (conifoldMap (G x)) fun k =>
    fderiv ℝ conifoldMap (G x) (fderiv ℝ G x (torusFrame k))

/-- The differential of the transition along the Liouville flow. -/
theorem fderiv_conifoldMap_liouvilleFlow (τ : ℝ)
    {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a ∈ cotangentSphere)
    (hp : a.2 ≠ 0) (v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ conifoldMap (liouvilleFlow τ a) (liouvilleFlow τ v) =
      conifoldFlow τ (fderiv ℝ conifoldMap a v) := by
  let L : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (exp τ • ContinuousLinearMap.snd ℝ _ _)
  let M : ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (exp (τ / 2) • ContinuousLinearMap.snd ℝ _ _)
  have hL : liouvilleFlow τ a ∈ cotangentSphere ∧ (liouvilleFlow τ a).2 ≠ 0 :=
    ⟨⟨ha.1, by simp [liouvilleFlow, real_inner_smul_right, ha.2]⟩, smul_ne_zero (exp_pos τ).ne' hp⟩
  have h1 : HasFDerivAt (conifoldMap ∘ L) ((fderiv ℝ conifoldMap (L a)).comp L) a :=
    ((contDiffAt_conifoldMap hL.1 hL.2).differentiableAt (by simp)).hasFDerivAt.comp a L.hasFDerivAt
  have h2 : HasFDerivAt (M ∘ conifoldMap) (M.comp (fderiv ℝ conifoldMap a)) a :=
    M.hasFDerivAt.comp a ((contDiffAt_conifoldMap ha hp).differentiableAt (by simp)).hasFDerivAt
  have h3 : conifoldMap ∘ L = M ∘ conifoldMap := funext (conifoldMap_liouvilleFlow τ)
  exact DFunLike.congr_fun (h1.unique (h3 ▸ h2)) v

/-- On the core of a positive shifted conormal `Ω` is positive. -/
theorem frameVolume_displacedTorus {γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hF : IsKnotFrame γ T N N')
    (hd : ∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T t, N t, N' t]) {c : ℝ}
    (hc : 0 < c) (t : ℝ) : ∃ r : ℝ, 0 < r ∧ frameVolume (displacedTorus γ T N N' c) (t, 0) = r := by
  obtain ⟨hγ, hT, -, -, hγT, -⟩ := hF.inner_table t
  have hT0 : T t ≠ 0 := fun h => by simp [h] at hT
  have hm : (γ t, T t) ∈ cotangentSphere := ⟨hγ, hγT⟩
  have hτ : exp (log c) = c := exp_log hc
  have hb : inner ℝ (T t) (deriv T t) = 0 := by
    have hd := (hF.contDiff_tangent.differentiable (by simp) t).hasDerivAt
    have h := hd.inner ℝ hd
    rw [show (fun s => inner ℝ (T s) (T s)) = fun _ => (1 : ℝ) from funext fun s => by
      rw [real_inner_self_eq_norm_sq, (hF.inner_table s).2.1, one_pow]] at h
    have h2 := h.unique (hasDerivAt_const t 1)
    rw [real_inner_comm (T t) (deriv T t)] at h2
    linarith
  have hdT := hF.contDiff_displacedTorus
  have hu : (‖deriv γ t‖ • T t, deriv T t) ∈ cotangentSphereTangent (γ t, T t) := by
    have h := fderiv_mem_cotangentSphereTangent ((hdT 1).differentiable (by simp) (t, 0))
      (Filter.Eventually.of_forall fun y => ⟨(hF.inner_table y.1).1,
        (hF.inner_combination y.1 1 y.2.re y.2.im).1⟩) ((1 : ℝ), (0 : ℂ))
    simpa [hF.fderiv_displacedTorus, displacedTorus, ← hF.deriv_eq] using h
  have h := (holomorphicVolume_conifoldMap_frame (hF.orthonormal t) hu hb).1
  have hdet : 0 < Matrix.det (Matrix.of ![⇑(γ t), ⇑(T t), ⇑(N t), ⇑(N' t)]) := by
    have h1 := hd t
    rw [Module.Basis.det_apply, ← Matrix.det_transpose] at h1
    convert h1 using 2
    ext i j
    fin_cases i <;> simp [Module.Basis.toMatrix_apply]
  refine ⟨exp (log c / 2) ^ 2 * (c⁻¹ ^ 2 * (2 * ‖deriv γ t‖ *
    Matrix.det (Matrix.of ![⇑(γ t), ⇑(T t), ⇑(N t), ⇑(N' t)]))), ?_, ?_⟩
  · have := norm_pos_iff.2 (hF.deriv_ne_zero t)
    positivity
  have hpt : displacedTorus γ T N N' c (t, 0) = liouvilleFlow (log c) (γ t, T t) := by
    simp [displacedTorus, liouvilleFlow, hτ]
  have hv (k) : fderiv ℝ (displacedTorus γ T N N' c) (t, 0) (torusFrame k) = liouvilleFlow (log c)
      (![(‖deriv γ t‖ • T t, deriv T t), c⁻¹ • (0, N t), c⁻¹ • (0, N' t)] k) := by
    rw [hF.fderiv_displacedTorus]
    fin_cases k <;> simp [torusFrame, liouvilleFlow, hτ, ← hF.deriv_eq, smul_smul, hc.ne']
  have hw (k) : fderiv ℝ conifoldMap (γ t, T t)
      (![(‖deriv γ t‖ • T t, deriv T t), c⁻¹ • (0, N t), c⁻¹ • (0, N' t)] k) =
        ![fderiv ℝ conifoldMap (γ t, T t) (‖deriv γ t‖ • T t, deriv T t),
          c⁻¹ • fderiv ℝ conifoldMap (γ t, T t) (0, N t),
          c⁻¹ • fderiv ℝ conifoldMap (γ t, T t) (0, N' t)] k := by
    fin_cases k <;> simp only [← map_smul] <;> rfl
  simp only [frameVolume, hpt, hv, fderiv_conifoldMap_liouvilleFlow _ hm hT0, hw,
    conifoldMap_liouvilleFlow]
  refine (holomorphicVolume_scale _ _ _).trans ?_
  have h1 : ![fderiv ℝ conifoldMap (γ t, T t) (‖deriv γ t‖ • T t, deriv T t),
      fderiv ℝ conifoldMap (γ t, T t) (0, N t), fderiv ℝ conifoldMap (γ t, T t) (0, N' t)] =
      fderiv ℝ conifoldMap (γ t, T t) ∘ ![(‖deriv γ t‖ • T t, deriv T t), (0, N t), (0, N' t)] :=
    funext fun k => by fin_cases k <;> rfl
  rw [holomorphicVolume_smul_smul, h1, h]
  push_cast
  ring

end SkeinCount

open SkeinCount

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ w T N N' : ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ}
  {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {u : ℝ}

namespace Supplements.IsTorusDeformation

variable (h : IsTorusDeformation η γ δ C F)

include h

/-- The value of `Ω` on the frame is continuous along the deformation. -/
theorem continuous_frameVolume :
    Continuous fun p : ℝ × ℝ × ℂ => frameVolume (F (projIcc (0 : ℝ) 1 zero_le_one p.1)) p.2 := by
  have hm (p : ℝ × ℝ × ℂ) := h.mem_cotangentSphere _ (projIcc (0 : ℝ) 1 zero_le_one p.1).2 p.2
  have hq : Continuous fun p : ℝ × ℝ × ℂ => ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ), p.2) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hF : Continuous fun p : ℝ × ℝ × ℂ => F (projIcc (0 : ℝ) 1 zero_le_one p.1) p.2 :=
    h.contDiff.continuous.comp hq
  have hd (u : ℝ) (x : ℝ × ℂ) : fderiv ℝ (F u) x =
      (fderiv ℝ (fun p : ℝ × ℝ × ℂ => F p.1 p.2) (u, x)).comp (.inr ℝ ℝ (ℝ × ℂ)) :=
    (HasFDerivAt.comp (g := fun p : ℝ × ℝ × ℂ => F p.1 p.2) (f := fun x => (u, x)) x
      (h.contDiff.differentiable (by simp) _).hasFDerivAt (hasFDerivAt_prodMk_right u x)).fderiv
  refine continuous_holomorphicVolume_of (continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (g := conifoldMap) (contDiffAt_conifoldMap (hm p).1 (hm p).2).continuousAt
      hF.continuousAt) (continuous_pi fun k => ?_)
  simp only [hd]
  refine Continuous.clm_apply (continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (g := fderiv ℝ conifoldMap)
      ((contDiffAt_conifoldMap (hm p).1 (hm p).2).fderiv_right (m := ∞) (by simp)).continuousAt
      hF.continuousAt) ?_
  exact (((h.contDiff.continuous_fderiv (by simp)).comp hq).clm_comp continuous_const).clm_apply
    continuous_const

/-- On Lagrangian tangent spaces `Ω` does not vanish. -/
theorem frameVolume_ne_zero (hη : IsKahlerForm η) (hu : u ∈ Ioc (0 : ℝ) 1) (x : ℝ × ℂ) :
    frameVolume (F u) x ≠ 0 := by
  have hu' := Ioc_subset_Icc_self hu
  have hm := h.mem_cotangentSphere u hu'
  have hi := h.isLagrangianImmersion u hu'
  have hT (v) : fderiv ℝ (F u) x v ∈ cotangentSphereTangent (F u x) :=
    fderiv_mem_tangent hi.1 hm x v
  refine holomorphicVolume_ne_zero (isKahlerForm_coneForm_add hη (sub_nonneg.2 hu.2) hu.1)
    (conifoldMap_mem (hm x).1 (hm x).2)
    (fun k => fderiv_conifoldMap_mem (hm x).1 (hm x).2 (hT _)) ?_ fun j k => ?_
  · have h1 := linearIndependent_torusFrame.map'
      (fderiv ℝ (fun x => conifoldMap (F u x)) x).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_fderiv_conifoldMap_comp hi.1 hm (hi.2 x).1))
    rw [fderiv_conifoldMap_comp hi.1 hm] at h1
    exact h1
  · have h1 := hi.isotropic x (torusFrame j) (torusFrame k)
    rw [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, conifoldDiscrepancy_tangent η (hm x).1 (hm x).2 (hT _)
        (hT _)] at h1
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, ResolvedConifoldTest.coneForm_conifoldMap _ _ _ (hm x).1
        (hm x).2 (hT _) (hT _), ← h1]
    simp only [smul_eq_mul]
    ring

/-- **The Maslov class** of the deformed conormal vanishes. -/
theorem hasZeroMaslovClass (hη : IsKahlerForm η) :
    HasZeroMaslovClass fun x => conifoldMap (F 1 x) := by
  obtain ⟨T, N, N', c, hc, hF, hd, h0⟩ := h.exists_isKnotFrame
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp (u t v) (hu : u ∈ Icc (0 : ℝ) 1) : frameVolume (F u) (t + 2 * π, v) =
      frameVolume (F u) (t, v) := by
    have hp := (h.isProperSolidTorus u hu).2.1
    have h2 := ThinTube.fderiv_add_int_mul hp t 1 v
    rw [Int.cast_one, one_mul] at h2
    simp only [frameVolume, h2, hp]
  have hA := h.continuous_frameVolume
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ × ℝ × ℂ → ℂ, A = fun p =>
    frameVolume (F (projIcc (0 : ℝ) 1 zero_le_one p.1)) p.2 := ⟨_, rfl⟩
  rw [← hAdef] at hA
  have hA0 (t : ℝ) : 0 < (A (0, t, 0)).re := by
    obtain ⟨r, hr, h2⟩ := frameVolume_displacedTorus hF hd hc t
    have h3 : A (0, t, 0) = r := by
      rw [← h2, ← h0, hAdef]
      simp only [projIcc_left]
    rwa [h3, Complex.ofReal_re]
  have hAp (u t v) : A (u, t + 2 * π, v) = A (u, t, v) := by
    rw [hAdef]
    exact hp _ t v (projIcc (0 : ℝ) 1 _ u).2
  obtain ⟨ε, hε, hpos⟩ := ThinTube.exists_pos_forall_mem (Φ := fun q : ℝ × ℝ => A (q.2, q.1, 0))
    (hA.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))
    (fun t u => hAp u t 0) (U := {z | 0 < z.re})
    (isOpen_lt continuous_const Complex.continuous_re) hA0
  obtain ⟨u₀, hu, hu1, huε⟩ : ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧ u₀ < ε :=
    ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _,
      (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  have hu2 (u : ℝ) : (projIcc (0 : ℝ) 1 zero_le_one (max u₀ (u₀ + u)) : ℝ) ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨?_, (projIcc (0 : ℝ) 1 zero_le_one _).2.2⟩
    rw [coe_projIcc]
    exact lt_max_of_lt_right (lt_min one_pos (lt_max_of_lt_left hu))
  obtain ⟨θ, g1, g2, g3⟩ := exists_periodic_angle_of_homotopy
    (A := fun p => A (max u₀ (u₀ + p.1), p.2))
    (hA.comp ((continuous_const.max (continuous_const.add continuous_fst)).prodMk continuous_snd))
    (fun p => by
      rw [hAdef]
      exact h.frameVolume_ne_zero hη (hu2 _) _)
    (fun u t v => hAp _ t v) (w := 1) (fun t => by
      have h2 : 0 < (A (u₀, t, 0)).re := hpos t u₀ (by rwa [norm_of_nonneg hu.le])
      simpa using h2) 1
  have hm := h.mem_cotangentSphere 1 h1
  have hi := (h.isProperSolidTorus 1 h1).1
  refine ⟨contDiff_conifoldMap_comp hi hm, fun x => (conifoldMap_mem (hm x).1 (hm x).2).1,
    fun t v => congrArg _ ((h.isProperSolidTorus 1 h1).2.1 t v), θ, g1, g2, fun x => ?_⟩
  have he : (projIcc (0 : ℝ) 1 zero_le_one (max u₀ (u₀ + 1)) : ℝ) = 1 := by
    rw [coe_projIcc, min_eq_left (le_max_of_le_right (by linarith)), max_eq_right zero_le_one]
  have hv : holomorphicVolume (conifoldMap (F 1 x))
      ![fderiv ℝ (fun x => conifoldMap (F 1 x)) x (1, 0),
      fderiv ℝ (fun x => conifoldMap (F 1 x)) x (0, 1),
      fderiv ℝ (fun x => conifoldMap (F 1 x)) x (0, Complex.I)] = frameVolume (F 1) x := by
    rw [fderiv_conifoldMap_comp hi hm]
    exact congrArg _ (funext fun k => by fin_cases k <;> rfl)
  have h3 := g3 x
  simp only [hAdef, he] at h3
  rw [hv]
  exact ⟨h.frameVolume_ne_zero hη ⟨one_pos, le_rfl⟩ x, h3⟩

end Supplements.IsTorusDeformation
