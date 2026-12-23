/-
The frame of an immersed surface times a line, and its parallel field.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.DualFrame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ParallelUnit

/-!
# A frame with a parallel field, from a map to space

Let `X` be a map from a three-manifold to space, `m` a field of unit vectors of space orthogonal to
the image of the differential of `X`, and `η` a map to the circle whose angular form is not zero on
the kernel of this differential: for instance the projection of the product of a surface in space
and a circle, and the normals of the surface.  The forms `dX k + m k η` are a coframe.  In the dual
frame the angular form of `η` has the components `m`, and the field with the components `-m` is
parallel.

## Main results

* `FurtherProofs.MonopoleKnot.isParallelUnit_of_frameDeriv`: the field is parallel.
* `FurtherProofs.MonopoleKnot.exists_isParallelUnit_of_normal`: the frame.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- **The frame of an immersed surface.** -/
theorem exists_frame_of_normal [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3) {η : M → ℂ}
    (hη : ContMDiff I 𝓘(ℝ, ℂ) ∞ η) {X m : M → Fin 3 → ℝ}
    (hX : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ X) (hm : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ x, m x ⬝ᵥ m x = 1)
    (horth : ∀ x v, m x ⬝ᵥ (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) X x v : Fin 3 → ℝ) = 0)
    (hinj : ∀ x v, mfderiv I 𝓘(ℝ, Fin 3 → ℝ) X x v = 0 →
      angularForm I η x (fun _ => v) = 0 → v = 0) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace I x) (he : IsLocalFrameOn I E ∞ e univ),
      ∀ x v k, he.coeff k x v =
        (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) X x v : Fin 3 → ℝ) k +
          angularForm I η x (fun _ => v) * m x k := by
  -- the coframe
  let C : M → ℂ →L[ℝ] ℝ := fun x => (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ
    ((2 * Real.pi)⁻¹ • Complex.imCLM)) (ContinuousLinearMap.mul ℝ ℂ (Complex.conjCLE (η x)))
  have hC : ContMDiff I 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ C :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ ((2 * Real.pi)⁻¹ • Complex.imCLM)).comp
      ((ContinuousLinearMap.mul ℝ ℂ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ))).contMDiff.comp hη
  let T : M → ℝ →L[ℝ] Fin 3 → ℝ := fun x =>
    ContinuousLinearMap.smulRightL ℝ ℝ (Fin 3 → ℝ) (ContinuousLinearMap.id ℝ ℝ) (m x)
  have hT : ContMDiff I 𝓘(ℝ, ℝ →L[ℝ] Fin 3 → ℝ) ∞ T :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (Fin 3 → ℝ)
      (ContinuousLinearMap.id ℝ ℝ)).contMDiff.comp hm
  let Λ : M → E →L[ℝ] ℝ := fun x => (C x).comp (show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) η x)
  let Φ : M → E →L[ℝ] Fin 3 → ℝ := fun x =>
    (show E →L[ℝ] Fin 3 → ℝ from mfderiv I 𝓘(ℝ, Fin 3 → ℝ) X x) + (T x).comp (Λ x)
  have hΦ : ∀ x, IsSmoothCoframeAt I Φ x := fun x =>
    ContMDiffAt.add (isSmoothCoframeAt_mfderiv (hX x))
      (ContMDiffAt.clm_comp (hT x) (ContMDiffAt.clm_comp (hC x) (isSmoothCoframeAt_mfderiv (hη x))))
  have hΦv : ∀ x (v : TangentSpace I x), Φ x v =
      (show Fin 3 → ℝ from mfderiv I 𝓘(ℝ, Fin 3 → ℝ) X x v) +
        angularForm I η x (fun _ => v) • m x := fun x v => rfl
  have hi : ∀ x, Function.Injective (Φ x) := fun x =>
    (injective_iff_map_eq_zero (Φ x)).2 fun v hv => by
      have h0 := (hΦv x v).symm.trans hv
      have h1 : angularForm I η x (fun _ => (show TangentSpace I x from v)) = 0 := by
        have h := congrArg (m x ⬝ᵥ ·) h0
        rw [dotProduct_add, dotProduct_smul, hm1, dotProduct_zero, smul_eq_mul, mul_one] at h
        exact (zero_add _).symm.trans ((congrArg (· + _) (horth x v)).symm.trans h)
      refine hinj x v ?_ h1
      rwa [h1, zero_smul, add_zero] at h0
  have hinv : ∀ x, (Φ x).IsInvertible := fun x =>
    ⟨(LinearMap.linearEquivOfInjective (Φ x : E →ₗ[ℝ] Fin 3 → ℝ) (hi x)
      (by simp [hE])).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  have := FiniteDimensional.complete ℝ E
  let e : Fin 3 → (x : M) → TangentSpace I x := fun k x => (Φ x).inverse (Pi.single k 1)
  have he : IsLocalFrameOn I E ∞ e univ := isLocalFrameOn_inverse hΦ hinv (Pi.basisFun ℝ (Fin 3))
    fun i x => congrArg (Φ x).inverse (Pi.basisFun_apply ℝ (Fin 3) i).symm
  refine ⟨e, he, fun x v k => ?_⟩
  have h1 : ∀ i, Φ x (e i x) = Pi.single i 1 := fun i => by
    obtain ⟨A, hA⟩ := hinv x
    simp only [e]
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    exact A.apply_symm_apply _
  have h2 : Φ x v = ∑ i, he.coeff i x v • (Pi.single i 1 : Fin 3 → ℝ) := by
    have h := congrArg (Φ x) (he.coeff_sum_eq (fun _ => v) (mem_univ x))
    refine h.trans ((map_sum (Φ x) _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    exact (map_smul (Φ x) _ _).trans (congrArg _ (h1 i))
  refine Eq.trans ?_ (congrFun (h2.symm.trans (hΦv x v)) k)
  simp [Finset.sum_apply, Pi.single_apply]

/-- The form of a map to the circle is closed, on any two fields of the frame. -/
theorem frameDeriv_sub_eq_sum (he : IsLocalFrameOn I E ∞ e univ) {η : M → ℂ}
    (hη : ContMDiff I 𝓘(ℝ, ℂ) ∞ η) (hη1 : ∀ x, ‖η x‖ = 1) {m : Fin 3 → M → ℝ}
    (hηm : ∀ k x, angularForm I η x (fun _ => e k x) = m k x) (i j : Fin 3) (x : M) :
    frameDeriv e i (m j) x - frameDeriv e j (m i) x =
      ∑ l, structureFunction he i j l x * m l x := by
  have hcl : ∀ k, frameDeriv e (k + 1) (m (k + 2)) x - frameDeriv e (k + 2) (m (k + 1)) x =
      ∑ l, structureFunction he (k + 1) (k + 2) l x * m l x := fun k => by
    have h := frameCurl_angularForm he hη hη1 k x
    simp only [hηm] at h
    exact sub_eq_zero.1 h
  have hs := fun i j k => Manifold.structureFunction_swap he i j k x
  have hz : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hs i i k]
  have h0 := hcl 0
  have h1 := hcl 1
  have h2 := hcl 2
  simp only [Fin.sum_univ_three, Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1 h2 ⊢
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · simp [hz]
  · exact h2
  · rw [hs 0 2, hs 0 2, hs 0 2]
    linarith
  · rw [hs 1 0, hs 1 0, hs 1 0]
    linarith
  · simp [hz]
  · exact h0
  · exact h1
  · rw [hs 2 1, hs 2 1, hs 2 1]
    linarith
  · simp [hz]

/-- **The structure functions.** -/
theorem structureFunction_eq_of_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {η : M → ℂ}
    (hη : ContMDiff I 𝓘(ℝ, ℂ) ∞ η) (hη1 : ∀ x, ‖η x‖ = 1) {X m : Fin 3 → M → ℝ}
    (hX : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (X l)) (hm : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (m l))
    (hXm : ∀ k l x, frameDeriv e k (X l) x = (if k = l then 1 else 0) - m k x * m l x)
    (hηm : ∀ k x, angularForm I η x (fun _ => e k x) = m k x) (i j l : Fin 3) (x : M) :
    structureFunction he i j l x =
      m i x * frameDeriv e j (m l) x - m j x * frameDeriv e i (m l) x := by
  have hmd : ∀ l, MDifferentiableAt I 𝓘(ℝ) (m l) x := fun l => (hm l x).mdifferentiableAt (by simp)
  have hd : ∀ i j l, frameDeriv e i (frameDeriv e j (X l)) x =
      -(m j x * frameDeriv e i (m l) x + frameDeriv e i (m j) x * m l x) := fun i j l => by
    have h : frameDeriv e j (X l) =
        fun y => (if j = l then (1 : ℝ) else 0) + (-1 : ℝ) * (m j y * m l y) := by
      funext y
      rw [hXm]
      ring
    have h1 : ContMDiff I 𝓘(ℝ) ∞ fun y => m j y * m l y := (hm j).mul (hm l)
    have h2 : ContMDiff I 𝓘(ℝ) ∞ fun y => (-1 : ℝ) * (m j y * m l y) := contMDiff_const.mul h1
    rw [h, frameDeriv_fun_add e i mdifferentiableAt_const ((h2 x).mdifferentiableAt (by simp)),
      frameDeriv_fun_const,
      frameDeriv_fun_mul e i mdifferentiableAt_const ((h1 x).mdifferentiableAt (by simp)),
      frameDeriv_fun_const, frameDeriv_fun_mul e i (hmd j) (hmd l)]
    ring
  have h := frameDeriv_frameDeriv_sub he i j (hX l) x
  rw [hd, hd] at h
  simp only [hXm, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have h' : ∑ k, structureFunction he i j k x * (m k x * m l x) =
      (frameDeriv e i (m j) x - frameDeriv e j (m i) x) * m l x := by
    rw [frameDeriv_sub_eq_sum he hη hη1 hηm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h'] at h
  linarith

/-- **The unit field is parallel.** -/
theorem isParallelUnit_of_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {η : M → ℂ}
    (hη : ContMDiff I 𝓘(ℝ, ℂ) ∞ η) (hη1 : ∀ x, ‖η x‖ = 1) {X m : Fin 3 → M → ℝ}
    (hX : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (X l)) (hm : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (m l))
    (hm1 : ∀ x, m 0 x * m 0 x + m 1 x * m 1 x + m 2 x * m 2 x = 1)
    (hXm : ∀ k l x, frameDeriv e k (X l) x = (if k = l then 1 else 0) - m k x * m l x)
    (hηm : ∀ k x, angularForm I η x (fun _ => e k x) = m k x) :
    IsParallelUnit he fun x => imQ fun l => -m l x := by
  have hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x l => -m l x :=
    contMDiff_pi_space.2 fun l => (hm l).neg
  refine ⟨imQCLM.contMDiff.comp hN, fun x => ?_, fun i x => ?_⟩
  · have := hm1 x
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith
  have hmd : ∀ l, MDifferentiableAt I 𝓘(ℝ) (m l) x := fun l => (hm l x).mdifferentiableAt (by simp)
  have h0 : ∀ i, m 0 x * frameDeriv e i (m 0) x + m 1 x * frameDeriv e i (m 1) x +
      m 2 x * frameDeriv e i (m 2) x = 0 := fun i => by
    have h : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => m l y * m l y := fun l => (hm l).mul (hm l)
    have h01 : ContMDiff I 𝓘(ℝ) ∞ fun y => m 0 y * m 0 y + m 1 y * m 1 y := (h 0).add (h 1)
    have h1 := congrFun (congrArg (frameDeriv e i) (funext hm1)) x
    rw [frameDeriv_fun_const, frameDeriv_fun_add e i
      ((h01 x).mdifferentiableAt (by simp)) ((h 2 x).mdifferentiableAt (by simp)),
      frameDeriv_fun_add e i ((h 0 x).mdifferentiableAt (by simp))
        ((h 1 x).mdifferentiableAt (by simp)), frameDeriv_fun_mul e i (hmd 0) (hmd 0),
      frameDeriv_fun_mul e i (hmd 1) (hmd 1), frameDeriv_fun_mul e i (hmd 2) (hmd 2)] at h1
    linarith
  have h1 : frameDeriv e i (fun x => imQ fun l => -m l x) x =
      imQ fun l => -frameDeriv e i (m l) x := by
    have h := frameDeriv_clm_apply e i imQCLM ((hN x).mdifferentiableAt (by simp))
    refine h.trans (congrArg imQ (funext fun l => ?_))
    have h' := frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l)
      ((hN x).mdifferentiableAt (by simp))
    refine h'.symm.trans ?_
    have h2 := frameDeriv_clm_apply e i (-ContinuousLinearMap.id ℝ ℝ) (hmd l)
    exact h2
  have hc := fun i j l => structureFunction_eq_of_frameDeriv he hη hη1 hX hm hXm hηm i j l x
  have hsym : ∀ i j, frameDeriv e i (m j) x = frameDeriv e j (m i) x := fun i j => by
    have h := frameDeriv_sub_eq_sum he hη hη1 hηm i j x
    simp only [hc, Fin.sum_univ_three] at h
    linear_combination h + m i x * h0 j - m j x * h0 i
  have hS : spinCoeff he i x = imQ ![
      m 2 x * frameDeriv e i (m 1) x - m 1 x * frameDeriv e i (m 2) x,
      m 0 x * frameDeriv e i (m 2) x - m 2 x * frameDeriv e i (m 0) x,
      m 1 x * frameDeriv e i (m 0) x - m 0 x * frameDeriv e i (m 1) x] := by
    ext <;> simp only [spinCoeff, frameLeviCivitaCoeff, hc, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
      Matrix.cons_val]
    · linear_combination m i x / 2 * hsym 1 2 + m 1 x / 2 * hsym i 2 - m 2 x / 2 * hsym i 1
    · linear_combination m i x / 2 * hsym 2 0 + m 2 x / 2 * hsym i 0 - m 0 x / 2 * hsym i 2
    · linear_combination m i x / 2 * hsym 0 1 + m 0 x / 2 * hsym i 1 - m 1 x / 2 * hsym i 0
  rw [h1, hS]
  have hm1' := hm1 x
  have h0' := h0 i
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · ring
  · linear_combination frameDeriv e i (m 0) x * hm1' - m 0 x * h0'
  · linear_combination frameDeriv e i (m 1) x * hm1' - m 1 x * h0'
  · linear_combination frameDeriv e i (m 2) x * hm1' - m 2 x * h0'

/-- **The parallel frame of an immersed surface.** -/
theorem exists_isParallelUnit_of_normal (hE : Module.finrank ℝ E = 3) {η : M → ℂ}
    (hη : ContMDiff I 𝓘(ℝ, ℂ) ∞ η) (hη1 : ∀ x, ‖η x‖ = 1) {X m : M → Fin 3 → ℝ}
    (hX : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ X) (hm : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ x, m x ⬝ᵥ m x = 1)
    (horth : ∀ x v, m x ⬝ᵥ (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) X x v : Fin 3 → ℝ) = 0)
    (hinj : ∀ x v, mfderiv I 𝓘(ℝ, Fin 3 → ℝ) X x v = 0 →
      angularForm I η x (fun _ => v) = 0 → v = 0) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace I x) (he : IsLocalFrameOn I E ∞ e univ),
      IsParallelUnit he (fun x => imQ (-m x)) ∧
      (∀ x k, angularForm I η x (fun _ => e k x) = m x k) ∧
      ∀ x v k, he.coeff k x v =
        (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) X x v : Fin 3 → ℝ) k +
          angularForm I η x (fun _ => v) * m x k := by
  obtain ⟨e, he, h⟩ := exists_frame_of_normal hE hη hX hm hm1 horth hinj
  have hX' : ∀ k x l, (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) X x (e k x) : Fin 3 → ℝ) l =
      (if k = l then 1 else 0) - angularForm I η x (fun _ => e k x) * m x l := fun k x l => by
    rw [← he.coeff_self (mem_univ x) l k, h]
    ring
  have hang : ∀ x k, angularForm I η x (fun _ => e k x) = m x k := fun x k => by
    have key : ∀ (D : Fin 3 → ℝ) (a : ℝ), (∀ l, D l = (if k = l then 1 else 0) - a * m x l) →
        m x ⬝ᵥ D = 0 → a = m x k := fun D a hD h0 => by
      have h1 : D = Pi.single k 1 - a • m x := funext fun l => by
        simp [hD, Pi.single_apply, eq_comm]
      rw [h1, dotProduct_sub, dotProduct_single, mul_one, dotProduct_smul, hm1, smul_eq_mul,
        mul_one] at h0
      exact (sub_eq_zero.1 h0).symm
    exact key _ _ (hX' k x) (horth x (e k x))
  refine ⟨e, he, isParallelUnit_of_frameDeriv he hη hη1 (X := fun l y => X y l)
    (m := fun l y => m y l) (contMDiff_pi_space.1 hX) (contMDiff_pi_space.1 hm)
    (fun x => by simpa [dotProduct, Fin.sum_univ_three] using hm1 x) (fun k l x => ?_)
    fun k x => hang x k, hang, h⟩
  have h2 := frameDeriv_clm_apply e k (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l)
    ((hX x).mdifferentiableAt (by simp))
  refine Eq.trans h2 ((hX' k x l).trans ?_)
  rw [hang]

end FurtherProofs.MonopoleKnot
