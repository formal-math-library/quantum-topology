/-
The ends of connections on the lines of the covering of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverSection
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Jets

/-!
# Uniform ends

A connection on the product of the plane and the covering of the curve of genus two is flat at both
ends.  After a gauge transformation its components along the lines are exponentially small at both
ends, uniformly on the lines over a neighbourhood of every point.

## Main results

* `FurtherProofs.PropertyP.fderiv_eq_frameDeriv`: the derivatives along the lines.
* `FurtherProofs.PropertyP.IsCoverField.exists_forall_hasEnds`: all components.
* `FurtherProofs.PropertyP.IsCoverField.exists_hasEnds`: the components along the lines.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- **The derivatives along the lines**, in the frame of the covering. -/
theorem fderiv_eq_frameDeriv (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {v : ℂ × curveRoots.Cover → V} {z : ℂ} {p : curveRoots.Cover}
    (hv : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) v (z, p)) :
    fderiv ℝ (fun z => v (z, p)) z 1 = frameDeriv (coverFrame n u) 0 v (z, p) ∧
      fderiv ℝ (fun z => v (z, p)) z I =
        ∑ k, n k (curveRoots.proj p) • frameDeriv (coverFrame n u) k.succ v (z, p) := by
  have h1 := hv.hasMFDerivAt.comp z ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) z).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) p z))
  have h2 : ∀ w, fderiv ℝ (fun z => v (z, p)) z w =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) v (z, p) ((w, 0) : ℂ × ℂ) := fun w =>
    congrArg (fun L : ℂ →L[ℝ] V => L w) (mfderiv_eq_fderiv.symm.trans h1.mfderiv)
  refine ⟨h2 1, (h2 I).trans ?_⟩
  let T : ℂ × ℂ →L[ℝ] V := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) v (z, p)
  have h3 : ∀ (c : Fin 3 → ℝ) (w : Fin 3 → ℂ), ∑ k, c k * c k = 1 → ∑ k, c k • w k = 0 →
      T (I, 0) = ∑ k, c k • T (c k • I, w k) := fun c w hc hw => by
    simp only [← map_smul, ← map_sum, Prod.smul_mk, smul_smul]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, ← Finset.sum_smul, hc, one_smul]
    · simp only [Prod.snd_sum, hw]
  exact h3 _ _ (hn.sum_mul_self _) ((hn.liftFrame curveRoots).sum_smul p)

/-- Periodic functions which are exponentially small far out are so **uniformly near each
parameter**. -/
theorem exists_eventually_hasEnds {X W : Type*} [TopologicalSpace X] [NormedAddCommGroup W]
    {f : ℂ × X → W} {U : Set X} (hU : IsOpen U) (hf : ContinuousOn f (univ ×ˢ U))
    (hp : ∀ p ∈ U, ∀ z, f (z + 2 * I, p) = f (z, p)) {K δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p ∈ U, ∀ z : ℂ, z.re < 1 ∨ 2 < z.re → ‖f (z, p)‖ ≤ K * Real.exp (-(δ * |z.re|)))
    {p₀ : X} (hp₀ : p₀ ∈ U) : ∃ C, ∀ᶠ p in 𝓝 p₀, HasEnds C δ (fun z => f (z, p)) 0 0 := by
  have hQ : IsCompact (Icc (1 : ℝ) 2 ×ℂ Icc (0 : ℝ) 2) := isCompact_Icc.reProdIm isCompact_Icc
  have h1 : ∀ z, ∀ p ∈ U, ContinuousAt f (z, p) := fun z p hp =>
    hf.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp⟩)
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (f := fun z => f (z, p₀)) fun z _ =>
    ((h1 z p₀ hp₀).comp (f := fun z => (z, p₀)) (by fun_prop)).continuousWithinAt
  have h2 : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ Icc (1 : ℝ) 2 ×ℂ Icc (0 : ℝ) 2, ‖f (z, p)‖ < M + 1 :=
    hQ.eventually_forall_of_forall_eventually fun z hz =>
      ((h1 z p₀ hp₀).comp (f := fun q : X × ℂ => (q.2, q.1)) (x := (p₀, z))
        (by fun_prop)).norm.eventually_lt_const ((hM z hz).trans_lt (lt_add_one M))
  refine ⟨max K ((M + 1) * Real.exp (2 * δ)), ?_⟩
  filter_upwards [h2, hU.mem_nhds hp₀] with p h3 hpU z
  rw [ite_self, sub_zero]
  by_cases hz : z.re < 1 ∨ 2 < z.re
  · exact (h p hpU z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  push Not at hz
  have h4 : f (z - ⌊z.im / 2⌋ • (2 * I), p) = f (z, p) :=
    (show Function.Periodic (fun z => f (z, p)) (2 * I) from fun z => hp p hpU z).sub_zsmul_eq _
  have h5 := h3 (z - ⌊z.im / 2⌋ • (2 * I)) ⟨by simpa using hz, by
    have h6 := Int.floor_le (z.im / 2)
    have h7 := Int.lt_floor_add_one (z.im / 2)
    constructor <;> simp <;> linarith⟩
  rw [h4] at h5
  refine h5.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.exp_pos _).le))
  rw [mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_right ((norm_nonneg _).trans h5.le) (Real.one_le_exp ?_)
  rw [abs_of_nonneg (by linarith)]
  nlinarith

variable {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} {a : Fin 2 → ℤˣ}
  {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]} {w : ℂ × curveRoots.Cover → FormSpace}

/-- **The ends of the transformed connection** are uniform near every point, for all combinations of
its components with bounded coefficients. -/
theorem IsCoverField.exists_forall_hasEnds (h : IsCoverField hn a A w) {K δ : ℝ}
    (hA : HasFlatEnds n u a K δ A) (hδ : 0 < δ) {k : ℍ[ℝ]} {g : ℂ × curveRoots.Cover → ℍ[ℝ]}
    {U : Set curveRoots.Cover} (hg : IsLineGauge a k g U) {p₀ : curveRoots.Cover} (hp₀ : p₀ ∈ U)
    (B : ℝ) : ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ c : Fin 4 → ℝ, (∀ i, |c i| ≤ B) → HasEnds C δ
      (fun z => (∑ i, c i • (g (z, p) * A i (z, p) -
        frameDeriv (coverFrame n u) i g (z, p))) * (g (z, p))⁻¹) 0 0 := by
  have hO : IsOpen ((univ : Set ℂ) ×ˢ U) := isOpen_univ.prod hg.isOpen
  set T : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ] := fun i q =>
    g q * A i q - frameDeriv (coverFrame n u) i g q with hT
  have hTc : ∀ i, ContinuousOn (T i) (univ ×ˢ U) := fun i =>
    (hg.contMDiffOn.continuousOn.mul (h.contMDiff_connection i).continuous.continuousOn).sub
      (continuousOn_frameDeriv (isLocalFrameOn_coverFrame hn) hO hg.contMDiffOn i)
  have hcongr : ∀ {v v' : ℂ × curveRoots.Cover → ℍ[ℝ]} {q : ℂ × curveRoots.Cover},
      v =ᶠ[𝓝 q] v' → ∀ i, frameDeriv (coverFrame n u) i v q = frameDeriv (coverFrame n u) i v' q :=
    fun hv i => by
      unfold frameDeriv
      rw [hv.mfderiv_eq]
      rfl
  have hTb : ∀ i, ∀ p ∈ U, ∀ z : ℂ, z.re < 1 ∨ 2 < z.re →
      ‖T i (z, p)‖ ≤ K * Real.exp (-(δ * |z.re|)) := fun i p hp z hz => by
    have h0 := hO.mem_nhds (x := (z, p)) ⟨mem_univ _, hp⟩
    rcases hz with hz | hz
    · have h1 : g =ᶠ[𝓝 (z, p)] fun _ => 1 := by
        filter_upwards [h0, (Complex.continuous_re.comp continuous_fst).continuousAt.eventually_lt
          continuousAt_const hz] with q hq hq' using hg.eq_one hq.2 hq'.le
      have h2 : frameDeriv (coverFrame n u) i g (z, p) = 0 :=
        (hcongr h1 i).trans (frameDeriv_fun_const (coverFrame n u) i (1 : ℍ[ℝ]) _)
      simp only [hT, h2, h1.eq_of_nhds, one_mul, sub_zero]
      exact hA.left i (z := (z, p)) (by dsimp only; linarith)
    · have h1 : g =ᶠ[𝓝 (z, p)] fun q => k * rightGauge a q.1.im q.2 := by
        filter_upwards [h0, continuousAt_const.eventually_lt
          (Complex.continuous_re.comp continuous_fst).continuousAt hz] with q hq hq'
          using hg.eq_mul hq.2 hq'.le
      have h2 : frameDeriv (coverFrame n u) i g (z, p) =
          k * frameDeriv (coverFrame n u) i (fun q => rightGauge a q.1.im q.2) (z, p) :=
        (hcongr h1 i).trans (frameDeriv_clm_apply (coverFrame n u) i
          (ContinuousLinearMap.mul ℝ ℍ[ℝ] k) ((contMDiff_rightGauge a _).mdifferentiableAt
            (by simp)))
      simp only [hT, h2, h1.eq_of_nhds, mul_assoc, ← mul_sub]
      rw [norm_mul, hg.norm_const, one_mul]
      exact hA.right i (z := (z, p)) hz.le
  have hgi : ContinuousOn (fun q => (g q)⁻¹) (univ ×ˢ U) :=
    hg.contMDiffOn.continuousOn.inv₀ fun q hq => hg.ne_zero hq.2 q.1
  have hA2 : ∀ i z p, A i (z + 2 * I, p) = A i (z, p) := fun i z p => by
    have h3 := h.connection_add_I i (z + I) (a • p)
    rwa [smul_smul, show a * a = 1 from funext fun i => Int.units_mul_self (a i), one_smul,
      h.connection_add_I, add_assoc, ← two_mul] at h3
  have hT2 : ∀ i, ∀ p ∈ U, ∀ z, T i (z + 2 * I, p) = T i (z, p) := fun i p hp z => by
    have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
        (fun q : ℂ × curveRoots.Cover => q.1 + 2 * I) (z, p) (ContinuousLinearMap.fst ℝ ℂ ℂ) :=
      (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (2 * I))).comp (z, p)
        (hasMFDerivAt_fst (z, p))
    have h2 := ((hg.contMDiffOn.contMDiffAt (hO.mem_nhds (x := (z + 2 * I, p))
      ⟨mem_univ _, hp⟩)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (z, p)
        (h1.prodMk (hasMFDerivAt_snd (z, p)))
    have h3 : g =ᶠ[𝓝 (z, p)] fun q => g (q.1 + 2 * I, q.2) := by
      filter_upwards [hO.mem_nhds (x := (z, p)) ⟨mem_univ _, hp⟩] with q hq
        using (hg.add hq.2 q.1).symm
    simp only [hT, hA2, hg.add hp]
    refine congrArg _ ((hcongr h3 i).trans ?_).symm
    refine (congrArg (fun B : ℂ × ℂ →L[ℝ] ℍ[ℝ] => B (coverFrame n u i (z, p))) h2.mfderiv).trans ?_
    have h4 : (coverFrame n u i (z, p) : ℂ × ℂ) = coverFrame n u i (z + 2 * I, p) :=
      Fin.cases rfl (fun i => rfl) i
    exact congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) g (z + 2 * I, p)) h4
  obtain ⟨C, hC⟩ := exists_eventually_hasEnds (K := K) (δ := δ) hg.isOpen
    (f := fun q i => T i q * (g q)⁻¹) (continuousOn_pi.2 fun i => (hTc i).mul hgi)
    (fun p hp z => funext fun i => by simp only [hT2 i p hp, hg.add hp]) hδ
    (fun p hp z hz => (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hTb 0 p hp z hz))).2
      fun i => by
        rw [norm_mul, norm_inv, hg.norm_eq hp, inv_one, mul_one]
        exact hTb i p hp z hz) hp₀
  refine ⟨4 * (B * C), hC.mono fun p hp c hc z => ?_⟩
  have h3 := hp z
  rw [ite_self, sub_zero] at h3 ⊢
  dsimp only
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (Finset.sum_const (B * (C * Real.exp (-(δ * |z.re|)))))) |>.trans_eq (by simp; ring)
  rw [smul_mul_assoc, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hc i) ((norm_le_pi_norm _ i).trans h3) (norm_nonneg _)
    ((abs_nonneg _).trans (hc i))

/-- **The ends of the connection on the lines** are uniform near every point. -/
theorem IsCoverField.exists_hasEnds (h : IsCoverField hn a A w) {K δ : ℝ}
    (hA : HasFlatEnds n u a K δ A) (hδ : 0 < δ) {k : ℍ[ℝ]} {g : ℂ × curveRoots.Cover → ℍ[ℝ]}
    {U : Set curveRoots.Cover} (hg : IsLineGauge a k g U) {p₀ : curveRoots.Cover} (hp₀ : p₀ ∈ U) :
    ∃ C, ∀ᶠ p in 𝓝 p₀, HasEnds C δ (gaugedPart (fun z => g (z, p)) (fun z => A 0 (z, p)) 1) 0 0 ∧
      HasEnds C δ (gaugedPart (fun z => g (z, p)) (fun z => lineConnection n A (z, p)) I) 0 0 := by
  obtain ⟨C, hC⟩ := h.exists_forall_hasEnds hA hδ hg hp₀ 1
  refine ⟨C, ?_⟩
  filter_upwards [hC, hg.isOpen.mem_nhds hp₀] with p h1 hp
  have hgd : ∀ z, MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) g (z, p) := fun z =>
    (hg.contMDiffOn.contMDiffAt ((isOpen_univ.prod hg.isOpen).mem_nhds
      ⟨mem_univ _, hp⟩)).mdifferentiableAt (by simp)
  have h2 : ∀ i, |n i (curveRoots.proj p)| ≤ 1 := fun i => by
    have h3 := hn.sum_mul_self (curveRoots.proj p)
    refine abs_le_one_iff_mul_self_le_one.2 (h3 ▸ ?_)
    exact Finset.single_le_sum (f := fun i => n i (curveRoots.proj p) * n i (curveRoots.proj p))
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  constructor
  · convert h1 (Pi.single 0 1) (fun i => by by_cases hi : i = 0 <;> simp [hi]) using 2 with z
    rw [gaugedPart, (fderiv_eq_frameDeriv hn (hgd z)).1]
    simp
  · convert h1 (Fin.cons 0 fun i => n i (curveRoots.proj p))
      (fun i => by refine Fin.cases (by simp) (fun i => ?_) i; simpa using h2 i) using 2 with z
    rw [gaugedPart, (fderiv_eq_frameDeriv hn (hgd z)).2, lineConnection]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, zero_smul, sub_self, zero_add, smul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_smul_comm]

end FurtherProofs.PropertyP
