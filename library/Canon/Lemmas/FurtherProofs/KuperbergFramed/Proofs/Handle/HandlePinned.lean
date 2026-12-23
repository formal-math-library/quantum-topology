/-
The zeros of the combing on the surface of a handlebody with a new handle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckAway
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckDisc

/-!
# The combing on the surface of a new handle

A frame which is constant in the chart of a neck is normal to the wall of the neck at two points,
and at one of them it points into the neck. This one is the base point of the boundary circle of the
middle disc, and there is no other new zero of this kind.

## Main results

* `exists_pos_mfderiv_chart`: the differential of a function at a zero, in a chart.
* `IsSidePinned.attach`: the zeros of the combing after a handle is attached.
-/

open Set Filter Kuperberg Metric Manifold3.KKT Manifold
open scoped ContDiff Topology Manifold Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h h' : M → ℝ} {φ : OpenPartialHomeomorph M VecThree} {s d δ : ℝ}
  {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The differential of a function at a regular zero, in a chart**, is a positive multiple of that
of a function with the same signs. -/
theorem exists_pos_mfderiv_chart (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {q : VecThree}
    (hq : q ∈ φ.target) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (φ.symm q) ≠ 0) {w : VecThree → ℝ} (hw : DifferentiableAt ℝ w q)
    (hw' : fderiv ℝ w q ≠ 0)
    (hs : ∀ᶠ q' in 𝓝 q, SignType.sign (h (φ.symm q')) = SignType.sign (w q')) (h0 : w q = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : VecThree, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (φ.symm q)
      (mfderiv (𝓡 3) (𝓡 3) φ.symm q u) = c * fderiv ℝ w q u := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (φ.symm q) := hh.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm q :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hq)).mdifferentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun q => h (φ.symm q)) q := (h1.comp q h2).differentiableAt
  obtain ⟨c, hc, he⟩ := exists_pos_smul_mfderiv (E := VecThree) (M := VecThree) (p := q)
    hw.mdifferentiableAt h3.mdifferentiableAt hs h0 (by rwa [mfderiv_eq_fderiv])
      (by
        rw [mfderiv_eq_fderiv]
        exact fun h => hreg (mfderiv_eq_zero_of_chart hφ hq h1 h))
  refine ⟨c, hc, fun u => (fderiv_comp_chart_symm hφ hq h1 u).symm.trans ?_⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at he
  exact congrArg (fun L : VecThree →L[ℝ] ℝ => L u) he

/-- The differential of the function of the new surface on the wall of the neck. -/
theorem IsNeckChart.exists_frameGradient (hφ : IsNeckChart h h' φ)
    (hG : IsChartFrame φ (neckCore s) G) (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h')
    (hreg' : ∀ p, h' p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' p ≠ 0) {q : VecThree} (hq : q ∈ neckCore s)
    (h0 : neck q = 0) : ∃ c : ℝ, 0 < c ∧ frameGradient G h' (φ.symm q) 0 = c * (2 * q 1) ∧
      frameGradient G h' (φ.symm q) 1 = c * (-2 * q 2) ∧
        frameGradient G h' (φ.symm q) 2 = c * (2 * q 0) := by
  have hqb := neckCore_subset s hq
  have h1 : fderiv ℝ neck q ≠ 0 := fun h => by
    have h2 := congrArg (fun L : VecThree →L[ℝ] ℝ => L !₂[q 0, q 1, 0]) h
    simp only [fderiv_neck, zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero] at h2
    rw [neck] at h0
    nlinarith [sq_nonneg (q 2)]
  have h2 : h' (φ.symm q) = 0 := by
    rw [← sign_eq_zero_iff, hφ.sign_neck q hqb, h0, sign_zero]
  obtain ⟨c, hc, he⟩ := exists_pos_mfderiv_chart hφ.mem_maximalAtlas (hφ.subset_target hqb) hh'
    (hreg' _ h2) (contDiff_neck.differentiable (by simp) q) h1 (by
      filter_upwards [neckBox_mem_nhds hq] with q' hq' using hφ.sign_neck q' hq') h0
  have h3 : ∀ i, frameGradient G h' (φ.symm q) i = c * fderiv ℝ neck q
      !₂[(EuclideanSpace.single i (1 : ℝ) : VecThree) 2, (EuclideanSpace.single i (1 : ℝ) :
        VecThree) 0, (EuclideanSpace.single i (1 : ℝ) : VecThree) 1] := fun i => by
    rw [frameGradient, hG q hq]
    exact he _
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · rw [h3, fderiv_neck]
    simp
  · rw [h3, fderiv_neck]
    simp
  · rw [h3, fderiv_neck]
    simp

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of the new circle. -/
theorem IsNeckChart.frameVelocity_circle (hφ : IsNeckChart h h' φ) (hs : 0 < s)
    (hG : IsChartFrame φ (neckCore s) G) (hd : d = 1 ∨ d = -1) (τ : ℝ) :
    frameVelocity G (fun z : Circle => φ.symm !₂[d * (z : ℂ).im, -(z : ℂ).re, 0]) τ =
      !₂[Real.sin τ, 0, d * Real.cos τ] := by
  have hc : ∀ t : ℝ, (!₂[d * ((Circle.exp t : Circle) : ℂ).im, -((Circle.exp t : Circle) : ℂ).re,
      0] : VecThree) = !₂[d * Real.sin t, -Real.cos t, 0] := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hmem : (!₂[d * Real.sin τ, -Real.cos τ, 0] : VecThree) ∈ neckCore s := by
    rw [← hc]
    refine disc_subset_neckCore hs ⟨?_, rfl⟩
    rw [neck_disc hd, Circle.norm_coe]
    norm_num
  have h1 : HasDerivAt (fun t : ℝ => (!₂[d * Real.sin t, -Real.cos t, 0] : VecThree))
      !₂[d * Real.cos τ, Real.sin τ, 0] τ := by
    have h2 : HasDerivAt (fun t : ℝ => ![d * Real.sin t, -Real.cos t, 0])
        ![d * Real.cos τ, Real.sin τ, 0] τ := hasDerivAt_pi.2 fun i => by
      fin_cases i
      · exact (Real.hasDerivAt_sin τ).const_mul d
      · exact (Real.hasDerivAt_cos τ).neg.congr_deriv (neg_neg _)
      · exact hasDerivAt_const τ (0 : ℝ)
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt τ h2
  have h2 := ((((contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas).contMDiffAt
    (φ.open_target.mem_nhds (hφ.subset_target (neckCore_subset s hmem)))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp τ h1.hasFDerivAt.hasMFDerivAt).mfderiv
  have h3 : (fun t : ℝ => φ.symm (!₂[d * ((Circle.exp t : Circle) : ℂ).im,
      -((Circle.exp t : Circle) : ℂ).re, 0] : VecThree)) =
        φ.symm ∘ fun t : ℝ => (!₂[d * Real.sin t, -Real.cos t, 0] : VecThree) :=
    funext fun t => congrArg φ.symm (hc t)
  have key : ∀ p p', p = p' → ∀ u : VecThree, ((G p).symm u : VecThree) = (G p').symm u := by
    rintro p _ rfl u
    rfl
  rw [frameVelocity, h3, h2]
  refine (key _ _ (congrArg φ.symm (hc τ)) _).trans ?_
  have h4 := hG.symm_apply hmem !₂[d * Real.cos τ, Real.sin τ, 0]
  have h5 : ∀ L : VecThree →L[ℝ] VecThree, L.comp (ContinuousLinearMap.toSpanSingleton ℝ
      !₂[d * Real.cos τ, Real.sin τ, 0]) 1 = L !₂[d * Real.cos τ, Real.sin τ, 0] := fun L => by simp
  exact (congrArg (G _).symm (h5 _)).trans h4

/-- **The zeros of the combing after a handle is attached.** -/
theorem IsSidePinned.attach [T2Space M] (hp : IsSidePinned h (-1) γ χ δ G)
    (hφ : IsNeckChart h h' φ) (hs : 0 < s) (hG : IsChartFrame φ (neckCore s) G)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h')
    (hreg' : ∀ p, h' p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' p ≠ 0)
    (hγ : ∀ j, γ j 1 ∉ φ.symm '' neckCore s) (hγ0 : ∀ j, h (γ j 1) = 0) (hd : d = 1 ∨ d = -1) :
    IsSidePinned h' (-1) (Fin.cons (fun z : Circle => φ.symm !₂[d * (z : ℂ).im, -(z : ℂ).re, 0]) γ)
      χ (min δ π) G := by
  have hbase : φ.symm !₂[d * ((1 : Circle) : ℂ).im, -((1 : Circle) : ℂ).re, 0] =
      φ.symm !₂[0, -1, 0] := by simp
  have hcore : (!₂[0, -1, 0] : VecThree) ∈ neckCore s :=
    disc_subset_neckCore hs ⟨by simp [neck], rfl⟩
  have hout : ∀ p ∉ φ.symm '' neckCore s, h p = 0 → ∃ r : ℝ, 0 < r ∧
      ∀ i, frameGradient G h' p i = r * frameGradient G h p i := fun p hpc h0 => by
    have h1 := hφ.eventually_sign_eq hs hpc
    have h2 : h' p = 0 := by rw [← sign_eq_zero_iff, h1.self_of_nhds.2, h0, sign_zero]
    obtain ⟨r, hr, he⟩ := exists_pos_smul_mfderiv (E := VecThree) (hh.mdifferentiableAt (by simp))
      (hh'.mdifferentiableAt (by simp)) (h1.mono fun _ => And.right) h0 (hreg p h0) (hreg' p h2)
    exact ⟨r, hr, fun i => congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] ℝ =>
      L (G p (EuclideanSpace.single i 1))) he⟩
  have hzero : IsCombingZero G h' (φ.symm !₂[0, -1, 0]) ∧
      0 < -1 * frameGradient G h' (φ.symm !₂[0, -1, 0]) 0 := by
    obtain ⟨c, hc, h0, h1, h2⟩ := hφ.exists_frameGradient hG hh' hreg' hcore (by simp [neck])
    refine ⟨⟨h1.trans (by simp), h2.trans (by simp)⟩, ?_⟩
    rw [h0]
    simpa using hc
  have hold : ∀ j, IsCombingZero G h' (γ j 1) ∧ 0 < -1 * frameGradient G h' (γ j 1) 0 := fun j => by
    obtain ⟨r, hr, he⟩ := hout _ (hγ j) (hγ0 j)
    rw [IsCombingZero, he, he, he, mul_left_comm, (hp.zero j).1.1, (hp.zero j).1.2, mul_zero]
    exact ⟨⟨rfl, rfl⟩, mul_pos hr (hp.zero j).2⟩
  have hvel : ∀ τ, frameVelocity G (fun z : Circle => φ.symm !₂[d * (z : ℂ).im, -(z : ℂ).re, 0]) τ
      0 = Real.sin τ := fun τ =>
    congrArg (fun v : VecThree => v 0) (hφ.frameVelocity_circle hs hG hd τ)
  have hleaves : ∀ τ ∈ Ioo 0 (min δ π),
      0 < frameVelocity G (fun z : Circle => φ.symm !₂[d * (z : ℂ).im, -(z : ℂ).re, 0]) τ 0 ∧
        frameVelocity G (fun z : Circle => φ.symm !₂[d * (z : ℂ).im, -(z : ℂ).re, 0]) (-τ) 0 < 0 :=
    fun τ hτ => by
      have h1 := Real.sin_pos_of_pos_of_lt_pi hτ.1 (hτ.2.trans_le (min_le_right _ _))
      rw [hvel, hvel, Real.sin_neg]
      exact ⟨h1, neg_neg_of_pos h1⟩
  rw [← hbase] at hzero
  refine ⟨Fin.cases hzero hold, Fin.cases hleaves fun j τ hτ =>
    hp.leaves j τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩, hp.model, hp.vertical,
    fun p hp0 hpz hpos => ?_⟩
  by_cases hpc : p ∈ φ.symm '' neckCore s
  · obtain ⟨q, hq, rfl⟩ := hpc
    have hq0 : neck q = 0 := by
      rw [← sign_eq_zero_iff, ← hφ.sign_neck q (neckCore_subset s hq), hp0, sign_zero]
    obtain ⟨c, hc, h0, h1, h2⟩ := hφ.exists_frameGradient hG hh' hreg' hq hq0
    rw [hpz.1, eq_comm] at h1
    rw [hpz.2, eq_comm] at h2
    rw [h0] at hpos
    have h3 : q 2 = 0 := by
      have := (mul_eq_zero.1 h1).resolve_left hc.ne'
      linarith
    have h4 : q 0 = 0 := by
      have := (mul_eq_zero.1 h2).resolve_left hc.ne'
      linarith
    have h5 : q 1 < 0 := by
      by_contra h6
      push Not at h6
      have := mul_nonneg hc.le h6
      linarith
    rw [neck, h3, h4] at hq0
    have h6 : q = !₂[0, -1, 0] := by
      ext i
      fin_cases i
      · exact h4
      · show q 1 = -1
        nlinarith
      · exact h3
    exact .inl ⟨0, hbase.trans (congrArg φ.symm h6.symm)⟩
  · have h0 : h p = 0 := by rw [← sign_eq_zero_iff, ← hφ.sign_eq hs hpc, hp0, sign_zero]
    obtain ⟨r, hr, he⟩ := hout p hpc h0
    rw [IsCombingZero, he, he] at hpz
    rw [he, mul_left_comm] at hpos
    refine (hp.mem p h0 ⟨(mul_eq_zero.1 hpz.1).resolve_left hr.ne',
      (mul_eq_zero.1 hpz.2).resolve_left hr.ne'⟩ ((mul_pos_iff_of_pos_left hr).1 hpos)).imp ?_ id
    rintro ⟨j, hj⟩
    exact ⟨j.succ, hj⟩

end FurtherProofs.KuperbergFramed

end
