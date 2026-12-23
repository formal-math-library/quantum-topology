/-
The kernel of the formal adjoint of the deformation operator over Kähler manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.AdjointKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CoulombPart
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Unique

/-!
# The cokernel of the deformation operator over Kähler manifolds

The formal adjoint of the deformation operator takes a function `f` and a self-dual two-form to the
one-form `-d_A f` plus the codifferential of the two-form.  If the self-dual curvature of `A`
vanishes, these two are orthogonal.  So if the adjoint vanishes on the pair, then the Laplacian of
`f` is zero.  If moreover the covariant derivative bounds twisted functions in `L²`, then `f` decays
or grows exponentially; so it is zero if it grows slowly.

Over a Kähler manifold the deformation operator is complex linear, and so is its formal adjoint.
The complex structure exchanges the function and the component of the two-form along the Kähler
form, so this component vanishes as well.

## Main results

* `FurtherProofs.PropertyP.integral_inner_deformationAdjointAt`: the formula of Green.
* `FurtherProofs.PropertyP.HasGap.apply_zero_eq_zero`: the function vanishes.
* `FurtherProofs.PropertyP.deformationAdjointAt_formLeft`: the adjoint is complex linear.
* `FurtherProofs.PropertyP.HasGap.formLeft_apply_zero_eq_zero`: the component along the Kähler
  form vanishes.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Left multiplication of the form part by an imaginary quaternion is skew. -/
theorem inner_formLeft_left {s : ℍ[ℝ]} (hs : s.re = 0) (a b : FormSpace) :
    ⟪formLeft s a, b⟫ = -⟪a, formLeft s b⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four]
  simp [formLeft, hs, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- A quaternion with square `-1` is imaginary. -/
theorem re_eq_zero_of_mul_self {s : ℍ[ℝ]} (hs : s * s = -1) : s.re = 0 := by
  have h1 : ‖s‖ ^ 2 = 1 := by
    rw [sq, ← norm_mul, hs, norm_neg, norm_one]
  have h2 := congrArg (fun v : ℍ[ℝ] => v.re) hs
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def'] at h1
  simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one] at h2
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {A : Fin 4 → M → ℍ[ℝ]} {u w : M → FormSpace} {x : M}

/-- **The formal adjoint on functions** is the negative covariant derivative. -/
theorem deformationAdjointAt_cons (hA : ∀ i x, (A i x).re = 0) {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (x : M) :
    deformationAdjointAt he A (fun y => (WithLp.toLp 2 (Fin.cons (f y) 0) : FormSpace)) x =
      -covForm e A f x := by
  let L : ℍ[ℝ] →L[ℝ] FormSpace := LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (Fin.cons v 0)
      map_add' := fun a b => by
        ext i : 1
        refine Fin.cases rfl (fun i => ?_) i
        simp
      map_smul' := fun c a => by
        ext i : 1
        refine Fin.cases rfl (fun i => ?_) i
        simp }
  have hL : ∀ (v : ℍ[ℝ]) (p : FormSpace), ⟪p, L v⟫ = ⟪p 0, v⟫ := fun v p => by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [L]
  have hd : ∀ k, frameDeriv e k (fun y => L (f y)) x = L (frameDeriv e k f x) := fun k =>
    frameDeriv_clm_apply e k L (hf.mdifferentiableAt (by simp))
  show deformationAdjointAt he A (fun y => L (f y)) x = _
  refine ext_inner_left ℝ fun p => ?_
  have h1 : ⟪p, -covForm e A f x⟫ = -∑ k, (⟪p k, frameDeriv e k f x⟫ + ⟪p k, ⁅A k x, f x⁆⟫) := by
    rw [inner_neg_right, PiLp.inner_apply]
    simp only [covForm_apply, inner_add_right]
  simp only [h1, deformationAdjointAt, inner_add_right, inner_sum, inner_neg_right, sub_apply,
    inner_sub_right, ContinuousLinearMap.adjoint_inner_right, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, real_inner_smul_right, hd, hL, deformationSymbol_apply_zero,
    deformationPotential_apply_zero, sum_inner, inner_add_left, real_inner_smul_left,
    inner_lie_left (hA _ x), Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- The deformation operator is complex linear if its commutator with the complex structure is
zero. -/
theorem deformationAt_formLeft {s : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (h0 : leftCommutator he s x = 0) (hu : MDifferentiableAt I 𝓘(ℝ, FormSpace) u x) :
    deformationAt he A (fun y => formLeft (s y) (u y)) x =
      formLeft (s x) (deformationAt he A u x) := by
  have h1 : ∀ k, frameDeriv e k (fun y => formLeft (s y) (u y)) x =
      formLeft (frameDeriv e k s x) (u x) + formLeft (s x) (frameDeriv e k u x) := fun k =>
    frameDeriv_fun_bilin e k isBoundedLinearMap_formLeft.toContinuousLinearMap
      (hs.mdifferentiableAt (by simp)) hu
  have h2 := DFunLike.congr_fun h0 (u x)
  simp only [leftCommutator, add_apply, FunLike.coe_sum, Finset.sum_apply, sub_apply,
    ContinuousLinearMap.comp_apply, zero_apply, deformationSymbol_formLeft] at h2
  simp only [deformationAt, h1, map_add, map_sum, deformationSymbol_formLeft,
    Finset.sum_add_distrib, deformationPotential_eq he A, add_apply, formBracket_formLeft]
  rw [← sub_eq_zero, ← h2]
  abel

/-- **The formal adjoint is complex linear** if the deformation operator is. -/
theorem deformationAdjointAt_formLeft {s : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs2 : ∀ x, s x * s x = -1) (h0 : ∀ x, leftCommutator he s x = 0)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (x : M) :
    deformationAdjointAt he A (fun y => formLeft (s y) (w y)) x =
      formLeft (s x) (deformationAdjointAt he A w x) := by
  have hre := fun y => re_eq_zero_of_mul_self (hs2 y)
  have hL : ∀ {v : M → FormSpace}, ContMDiff I 𝓘(ℝ, FormSpace) ∞ v →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun y => formLeft (s y) (v y) := fun hv =>
    (isBoundedLinearMap_formLeft.contDiff.comp_contMDiff hs).clm_apply hv
  refine ext_inner_left ℝ fun p => ?_
  have hp : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun _ : M => p := contMDiff_const
  have h1 := inner_deformationAdjointAt (he := he) (A := A)
    (hp.mdifferentiableAt (x := x) (by simp)) ((hL hw).mdifferentiableAt (by simp))
  have h2 := inner_deformationAdjointAt (he := he) (A := A)
    ((hL hp).mdifferentiableAt (x := x) (by simp)) (hw.mdifferentiableAt (by simp))
  have h3 : ∀ (l : Fin 4) y, ⟪deformationSymbol l p, formLeft (s y) (w y)⟫ =
      -⟪deformationSymbol l (formLeft (s y) p), w y⟫ := fun l y => by
    rw [deformationSymbol_formLeft, inner_formLeft_left (hre y), neg_neg]
  have h4 : ∀ l, frameDeriv e l (fun y => -⟪deformationSymbol l (formLeft (s y) p), w y⟫) x =
      -frameDeriv e l (fun y => ⟪deformationSymbol l (formLeft (s y) p), w y⟫) x := fun l =>
    DFunLike.congr_fun (mfderiv_neg (I := I)
      (f := fun y => ⟪deformationSymbol l (formLeft (s y) p), w y⟫) (x := x)) (e l x)
  rw [deformationAt_formLeft hs (h0 x) (hp.mdifferentiableAt (by simp)),
    inner_formLeft_left (hre x), inner_formLeft_left (hre x)] at h2
  simp only [h3, h4, mul_neg, ← neg_add, Finset.sum_neg_distrib] at h1
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The formula of Green** for the deformation operator. -/
theorem integral_inner_deformationAdjointAt (hA : ∀ i, Continuous (A i))
    (hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u) (hc : HasCompactSupport u)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    ∫ x, ⟪u x, deformationAdjointAt he A w x⟫ ∂frameVolume e =
      ∫ x, ⟪deformationAt he A u x, w x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hX : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun x => ⟪deformationSymbol l (u x), w x⟫ := fun l =>
    (contDiff_inner (𝕜 := ℝ)).comp_contMDiff
      (((deformationSymbol l).contMDiff.comp hu).prodMk_space hw)
  have hXc : ∀ l, HasCompactSupport fun x => ⟪deformationSymbol l (u x), w x⟫ := fun l =>
    hc.mono fun x hx h0 => hx (by simp only [h0, map_zero, inner_zero_left])
  have h1 : ∀ x, ⟪deformationAt he A u x, w x⟫ = ⟪u x, deformationAdjointAt he A w x⟫ +
      ∑ l, (frameDeriv e l (fun x => ⟪deformationSymbol l (u x), w x⟫) x +
        frameDivergence he l x • ⟪deformationSymbol l (u x), w x⟫) := fun x => by
    rw [inner_deformationAdjointAt (hu.mdifferentiableAt (by simp))
      (hw.mdifferentiableAt (by simp))]
    exact (sub_add_cancel _ _).symm
  simp only [h1]
  have h2 : Integrable (fun x => ⟪u x, deformationAdjointAt he A w x⟫) (frameVolume e) :=
    (hu.continuous.inner (continuous_deformationAt hA hw).2).integrable_of_hasCompactSupport
      (hc.mono fun x hx h0 => hx (by simp only [h0, inner_zero_left]))
  have h3 := fun l => integrable_frameDeriv_add_frameDivergence_smul he l
    ((hX l).of_le (by simp)) (hXc l)
  rw [integral_add h2 (integrable_finsetSum _ fun l _ => h3 l),
    integral_finsetSum _ fun l _ => h3 l,
    Finset.sum_eq_zero fun l _ => integral_frameDeriv_add_frameDivergence_smul he l
      ((hX l).of_le (by simp)) (hXc l), add_zero]

/-- The covariant derivative of the function in the cokernel is orthogonal to all covariant
derivatives with compact support. -/
theorem integral_inner_covForm_eq_zero (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hF : ∀ i x, selfDualCurvature he A i x = 0)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (h : ∀ x, deformationAdjointAt he A w x = 0)
    {g : M → ℍ[ℝ]} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hgc : HasCompactSupport g) :
    ∫ x, ⟪covForm e A g x, covForm e A (fun y => w y 0) x⟫ ∂frameVolume e = 0 := by
  have hw0 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => w y 0 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hw
  have hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (covForm e A g) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ
      fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.comp (contMDiff_pi_space.2 fun i => ?_)
    rw [covDeriv_eq_homDeriv]
    exact contMDiff_homDeriv he hA hA hg i
  have hf : ContMDiff I 𝓘(ℝ, FormSpace) ∞
      fun y => (WithLp.toLp 2 (Fin.cons (w y 0) 0) : FormSpace) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.2 fun i => ?_)
    exact Fin.cases hw0 (fun i => contMDiff_const) i
  have hD : ∀ x (i : Fin 3), deformationAt he A (covForm e A g) x i.succ = 0 := fun x i => by
    rw [deformationAt_eq (hu.mdifferentiableAt (by simp))]
    have h1 := hF i x
    simp only [selfDualCurvature, selfDual] at h1
    show selfDual (fun j k => covExtDeriv he A (covDeriv e A g) j k x) i = 0
    simp only [selfDual, covExtDeriv_covDeriv he hA hg, Ring.lie_def]
    rw [sub_add_sub_comm, ← add_mul, ← mul_add, h1, zero_mul, mul_zero, sub_zero]
  have h1 := integral_inner_deformationAdjointAt (he := he) (fun i => (hA i).continuous) hu
    (hasCompactSupport_covForm A hgc) hw
  have h2 := integral_inner_deformationAdjointAt (he := he) (fun i => (hA i).continuous) hu
    (hasCompactSupport_covForm A hgc) hf
  have h3 : ∀ x, ⟪deformationAt he A (covForm e A g) x, w x⟫ =
      ⟪deformationAt he A (covForm e A g) x,
        (WithLp.toLp 2 (Fin.cons (w x 0) 0) : FormSpace)⟫ := fun x => by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ (n := 3)]
    simp [hD]
  simp only [deformationAdjointAt_cons hA0 hw0, inner_neg_right, integral_neg, ← h3] at h2
  simp only [h, inner_zero_right, integral_zero] at h1
  rw [← h1] at h2
  exact neg_eq_zero.1 h2

/-- The covariant derivative of the product of the function in the cokernel with a cut-off. -/
theorem eLpNorm_covForm_smul_apply_zero (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hF : ∀ i x, selfDualCurvature he A i x = 0)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (h : ∀ x, deformationAdjointAt he A w x = 0)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) ∞ η) (hηc : HasCompactSupport η) :
    eLpNorm (covForm e A fun x => η x • w x 0) 2 (frameVolume e) =
      eLpNorm (fun x => (WithLp.toLp 2 fun i => frameDeriv e i η x • w x 0 : FormSpace)) 2
        (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set f : M → ℍ[ℝ] := fun x => w x 0
  have hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hw
  have ha := continuous_covForm he (fun i => (hA i).continuous) hf
  have hηf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => η y • f y := hη.smul hf
  have hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => η y • η y • f y := hη.smul hηf
  have hgc : HasCompactSupport fun y => η y • η y • f y := hηc.smul_right
  set b : M → FormSpace := fun x => WithLp.toLp 2 fun i => frameDeriv e i η x • f x
  have hb : Continuous b := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hη).continuous.smul
      hf.continuous)
  have hbc : HasCompactSupport b := hηc.mono' fun x hx => by_contra fun h0 => hx (by
    ext i : 1
    simp [b, frameDeriv_eq_zero_of_notMem_tsupport e i h0])
  have h1 : ∀ x, ‖covForm e A (fun y => η y • f y) x‖ ^ 2 =
      ⟪covForm e A (fun y => η y • η y • f y) x, covForm e A f x⟫ + ‖b x‖ ^ 2 := fun x => by
    have h2 : covForm e A (fun y => η y • f y) x = η x • covForm e A f x + b x :=
      covForm_fun_smul (hη.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) A
    have h3 : covForm e A (fun y => η y • η y • f y) x =
        η x • (η x • covForm e A f x + b x) + η x • b x := by
      rw [covForm_fun_smul (hη.mdifferentiableAt (by simp)) (hηf.mdifferentiableAt (by simp)), h2]
      congr 1
      ext i : 1
      exact smul_comm _ _ _
    have h4 : ∀ p b a : FormSpace, ∀ t : ℝ, p = t • a →
        ‖p + b‖ ^ 2 = ⟪t • (p + b) + t • b, a⟫ + ‖b‖ ^ 2 := fun p b a t hp => by
      rw [← smul_add, real_inner_smul_left, ← real_inner_smul_right, ← hp, norm_add_sq_real,
        inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm b p]
      ring
    rw [h2, h3]
    exact h4 _ _ _ _ rfl
  have m1 := memLp_covForm he (fun i => (hA i).continuous) hηf hηc.smul_right 2
  have m2 : MemLp b 2 (frameVolume e) := hb.memLp_of_hasCompactSupport hbc
  have h2 := integral_congr_ae (ae_of_all (frameVolume e) h1)
  rw [integral_add (Continuous.integrable_of_hasCompactSupport
    ((continuous_covForm he (fun i => (hA i).continuous) hg).inner ha)
      ((hasCompactSupport_covForm (e := e) A hgc).mono fun x hx h0 =>
        hx (by simp only [h0, inner_zero_left]))) (m2.integrable_norm_pow two_ne_zero),
    integral_inner_covForm_eq_zero hA hA0 hF hw h hg hgc, zero_add, integral_sq_norm_eq m1,
    integral_sq_norm_eq m2, pow_left_inj₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg two_ne_zero,
    ENNReal.toReal_eq_toReal_iff' m1.2.ne m2.2.ne] at h2
  exact h2

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {χ : ℕ → M → ℝ} {τ : M → ℝ}
  {C₀ B δ C : ℝ≥0} (hC₀ : HasGap (I := I) e q A C₀) (hχ : IsSlowCutoff e G χ)
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x)
  (hB : ∀ x i, |frameDeriv e i τ x| ≤ B) (hδ : C₀ * (4 * B * δ) < 1) (hA : IsConnection I q A)
  (hF : ∀ i x, selfDualCurvature he A i x = 0) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
  (hq : IsCarried (twistForm q) imaginaryForms w) (h : ∀ x, deformationAdjointAt he A w x = 0)
include hC₀ hχ hτ hτG hB hδ hA hF hw hq h

/-- **Functions in the cokernel vanish** if they grow slowly and the self-dual curvature is zero. -/
theorem HasGap.apply_zero_eq_zero (hC : ∀ x, ‖w x 0‖ ≤ C * Real.exp (δ * τ x)) (x : M) :
    w x 0 = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  set f : M → ℍ[ℝ] := fun x => w x 0
  have hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hw
  have hft : IsTwisted q f := fun g x => by simp only [f, hq.smul, twistForm_apply]
  have hψ : ContDiff ℝ ∞ fun t => Real.exp (-(δ * t)) := by fun_prop
  set σ : M → ℝ := fun x => Real.exp (-(δ * τ x))
  have hσ : ContMDiff I 𝓘(ℝ) ∞ σ := hψ.comp_contMDiff hτ.contMDiff
  have hσ0 : ∀ x, 0 < σ x := fun x => Real.exp_pos _
  have hσf : ∀ x, σ x * ‖f x‖ ≤ C := fun x => by
    rw [show σ x = (Real.exp (δ * τ x))⁻¹ from Real.exp_neg _, inv_mul_le_iff₀ (Real.exp_pos _),
      mul_comm]
    exact hC x
  have hσd : ∀ x i, |frameDeriv e i σ x| ≤ δ * B * σ x := fun x i => by
    have h1 : HasDerivAt (fun t => Real.exp (-(δ * t))) (Real.exp (-(δ * τ x)) * -(δ * 1)) (τ x) :=
      ((hasDerivAt_id _).const_mul _).neg.exp
    rw [hτ.frameDeriv_comp (hψ.differentiable (by simp)), h1.deriv, mul_one, abs_mul, abs_mul,
      abs_neg, NNReal.abs_eq, abs_of_pos (Real.exp_pos _), mul_assoc, mul_comm]
    gcongr
    exact hB x i
  have hη : ∀ n, ContMDiff I 𝓘(ℝ) ∞ fun x => χ n x * σ x := fun n => (hχ.contMDiff n).mul hσ
  have hηc : ∀ n, HasCompactSupport fun x => χ n x * σ x := fun n =>
    (hχ.hasCompactSupport n).mul_right
  have hdc : ∀ n i, Continuous (frameDeriv e i (χ n)) := fun n i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
      (hχ.contMDiff n) (by simp)
  set a : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun x => (χ n x * σ x) • f x) 2 (frameVolume e)
  have h1 : ∀ n, a n ≤ C₀ * (C * ∑ i, eLpNorm (frameDeriv e i (χ n)) 2 (frameVolume e) +
      (4 * B * δ : ℝ≥0) * a n) := fun n => by
    have h2 : IsTwistedTest I q fun x => (χ n x * σ x) • f x :=
      ⟨(hη n).smul hf, (hηc n).smul_right, fun x => by
        rw [Quaternion.re_smul, show (f x).re = 0 from hq.mem x 0, smul_zero],
        hft.smul fun g x => by simp only [σ, hτG, hχ.smul]⟩
    refine (hC₀ _ h2).trans (mul_le_mul_right ?_ _)
    rw [eLpNorm_covForm_smul_apply_zero (fun i => (hA i).1) (fun i => (hA i).2.1) hF hw h (hη n)
      (hηc n)]
    have h3 : ∀ x, ‖(WithLp.toLp 2 fun i => frameDeriv e i (fun x => χ n x * σ x) x • f x :
        FormSpace)‖ ≤ C * ∑ i, ‖frameDeriv e i (χ n) x‖ +
          (4 * B * δ : ℝ≥0) * ‖(χ n x * σ x) • f x‖ := fun x => by
      have h4 : ∀ i, ‖frameDeriv e i (fun x => χ n x * σ x) x • f x‖ ≤
          C * ‖frameDeriv e i (χ n) x‖ + B * δ * ‖(χ n x * σ x) • f x‖ := fun i => by
        rw [frameDeriv_fun_mul e i ((hχ.contMDiff n).mdifferentiableAt (by simp))
          (hσ.mdifferentiableAt (by simp)), norm_smul, norm_smul (χ n x * σ x), norm_mul,
          Real.norm_of_nonneg (hσ0 x).le]
        have h5 := norm_add_le_of_le ((norm_mul (χ n x) (frameDeriv e i σ x)).trans_le
          (mul_le_mul_of_nonneg_left (hσd x i) (norm_nonneg _)))
          (norm_mul (frameDeriv e i (χ n) x) (σ x)).le
        rw [Real.norm_of_nonneg (hσ0 x).le] at h5
        linarith [mul_le_mul_of_nonneg_right h5 (norm_nonneg (f x)),
          mul_le_mul_of_nonneg_left (hσf x) (norm_nonneg (frameDeriv e i (χ n) x))]
      refine (norm_le_sum_norm _).trans ((Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring
    refine (eLpNorm_mono_real h3).trans ((eLpNorm_add_le (continuous_const.mul
      (continuous_finsetSum _ fun i _ => (hdc n i).norm)).aestronglyMeasurable (continuous_const.mul
        ((hη n).smul hf).continuous.norm).aestronglyMeasurable one_le_two).trans (add_le_add
          ((eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := C)
            (g := ∑ i, fun x => ‖frameDeriv e i (χ n) x‖) (ae_of_all _ fun x => ?_) 2).trans
              (mul_le_mul_right ((eLpNorm_sum_le (fun i _ => (hdc n i).norm.aestronglyMeasurable)
                one_le_two).trans_eq (by simp only [eLpNorm_norm])) _))
          (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2)))
    · rw [Pi.mul_apply, nnnorm_mul, Finset.sum_apply, NNReal.nnnorm_eq]
    · rw [Pi.mul_apply, nnnorm_mul, nnnorm_norm, NNReal.nnnorm_eq]
      rfl
  have hD := tendsto_finsetSum Finset.univ fun i _ => hχ.tendsto_deriv i
  have h2 : Tendsto a atTop (𝓝 0) := by
    have h3 : ∀ n, a n ≠ ⊤ := fun n =>
      (((hη n).smul hf).continuous.memLp_of_hasCompactSupport (hηc n).smul_right).eLpNorm_ne_top
    have hδ' : (C₀ * (4 * B * δ) : ℝ) < 1 := by exact_mod_cast hδ
    have h4 : ∀ n, (a n).toReal ≤ (1 - C₀ * (4 * B * δ) : ℝ)⁻¹ * (C₀ * (C *
        (∑ i, eLpNorm (frameDeriv e i (χ n)) 2 (frameVolume e)).toReal)) := fun n => by
      have h5 : ∑ i, eLpNorm (frameDeriv e i (χ n)) 2 (frameVolume e) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun i _ => ((hdc n i).memLp_of_hasCompactSupport
          (hasCompactSupport_frameDeriv e i (hχ.hasCompactSupport n))).eLpNorm_ne_top
      have h6 := ENNReal.toReal_mono (by finiteness [h3 n, h5]) (h1 n)
      rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness [h5]) (by finiteness [h3 n]),
        ENNReal.toReal_mul, ENNReal.toReal_mul] at h6
      rw [le_inv_mul_iff₀ (sub_pos.2 hδ')]
      simp only [ENNReal.coe_toReal] at h6
      push_cast at h6
      linarith
    have h5 := ((((ENNReal.tendsto_toReal (by simp)).comp hD).const_mul (C : ℝ)).const_mul
      (C₀ : ℝ)).const_mul (1 - C₀ * (4 * B * δ) : ℝ)⁻¹
    simp only [Finset.sum_const_zero, ENNReal.toReal_zero, mul_zero] at h5
    exact (ENNReal.tendsto_toReal_iff h3 ENNReal.zero_ne_top).1
      (squeeze_zero (fun n => ENNReal.toReal_nonneg) h4 h5)
  have h3 : eLpNorm (fun x => σ x • f x) 2 (frameVolume e) = 0 := by
    refine le_antisymm ((Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => ((hη n).smul
      hf).continuous.aestronglyMeasurable) _ (ae_of_all _ fun x => ?_)).trans
        h2.liminf_eq.le) zero_le
    simpa using ((hχ.tendsto x).mul_const (σ x)).smul_const (f x)
  have h4 := congrFun ((Continuous.ae_eq_iff_eq (frameVolume e) (hσ.smul hf).continuous
    continuous_const).1 ((eLpNorm_eq_zero_iff (hσ.smul hf).continuous.aestronglyMeasurable
      two_ne_zero).1 h3)) x
  exact (smul_eq_zero.1 h4).resolve_left (hσ0 x).ne'

/-- **The component along the Kähler form vanishes** as well, since the complex structure exchanges
it with the function. -/
theorem HasGap.formLeft_apply_zero_eq_zero {s : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs2 : ∀ x, s x * s x = -1) (hsG : ∀ (g : G) x, s (g • x) = s x)
    (h0 : ∀ x, leftCommutator he s x = 0) (hC : ∀ x, ‖w x‖ ≤ C * Real.exp (δ * τ x)) (x : M) :
    formLeft (s x) (w x) 0 = 0 := by
  refine hC₀.apply_zero_eq_zero hχ hτ hτG hB hδ hA hF (w := fun x => formLeft (s x) (w x)) (C := C)
    ((isBoundedLinearMap_formLeft.contDiff.comp_contMDiff hs).clm_apply hw)
    ⟨fun x => formLeft_mem_imaginaryForms (s x) (hq.mem x), fun g x => ?_⟩ (fun x => ?_)
    (fun x => (PiLp.norm_apply_le _ 0).trans ?_) x
  · simp only [hq.smul, hsG, twistForm, ← mapForm_formLeft]
  · rw [deformationAdjointAt_formLeft hs hs2 h0 hw, h, map_zero]
  · have h1 := congrArg norm (hs2 x)
    rw [norm_mul, norm_neg, norm_one] at h1
    rw [norm_formLeft, (mul_self_eq_one_iff.1 h1).resolve_right fun h1 => by
      linarith [norm_nonneg (s x)], one_mul]
    exact hC x

end FurtherProofs.PropertyP
