/-
The divergence of singular forms, read on a manifold over the sphere.
-/
import Canon.Lemmas.Manifold.Divergence.Determinant
import Canon.Lemmas.FurtherProofs.SingularForms.Curvature

/-!
# The divergence over the complement of a link

The divergence of a one-form on the complement of a link is the exterior derivative of its
Hodge star in the left-invariant frame.  On the manifold over the sphere it is the covariant
divergence.

## Main result

* `FurtherProofs.InstantonKnot.IsReading.divergence_readForm`: the divergence.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivative of the inverse of the determinant. -/
private theorem hasFDerivAt_inv_det {M₀ : Fin 3 → Fin 3 → ℝ} (h0 : (Matrix.of M₀).det ≠ 0) :
    HasFDerivAt (fun M : Fin 3 → Fin 3 → ℝ => (Matrix.of M).det⁻¹)
      (-((Matrix.of M₀).det⁻¹ • ∑ i, ∑ c, (Matrix.of M₀)⁻¹ c i •
        ((ContinuousLinearMap.proj c : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘L
          (ContinuousLinearMap.proj i : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)))) M₀ := by
  set Q := (Matrix.of M₀)⁻¹
  have h1 : Matrix.of M₀ * Q = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0)
  have h2 : (Matrix.of M₀).det * Q.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  have h3 := hasFDerivAt_det_of_eq_one (A := fun M : Fin 3 → Fin 3 → ℝ => Matrix.of M * Q)
    (A' := fun i j => ∑ c, Q c j • ((ContinuousLinearMap.proj c : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘L
          (ContinuousLinearMap.proj i : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ))) (y₀ := M₀)
    (fun i j => by
      refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq (.of_forall fun M => ?_)
      simp [Matrix.mul_apply, mul_comm]) h1
  have h4 := ((hasDerivAt_inv (x := (Matrix.of M₀ * Q).det) (by simp [h1])).comp_hasFDerivAt M₀
    h3).const_mul (Matrix.of M₀).det⁻¹
  simp only [h1, Matrix.det_one, one_pow, inv_one, neg_smul, one_smul, smul_neg] at h4
  refine h4.congr_of_eventuallyEq (.of_forall fun M => ?_)
  have h5 : Q.det = (Matrix.of M₀).det⁻¹ := eq_inv_of_mul_eq_one_right h2
  change (Matrix.of M).det⁻¹ = (Matrix.of M₀).det⁻¹ * (Matrix.of M * Q).det⁻¹
  rw [Matrix.det_mul, h5, mul_inv, inv_inv, mul_comm, mul_assoc, mul_inv_cancel₀ h0, mul_one]

/-- Sums with a matrix and its inverse. -/
private theorem sum_inv_smul_sum_smul {R Q : Matrix (Fin 3) (Fin 3) ℝ} (h : R * Q = 1)
    (f : Fin 3 → Fin 3 → ℍ[ℝ]) : ∑ a, ∑ i, Q a i • ∑ j, R j a • f i j = ∑ i, f i i := by
  have h1 (i j : Fin 3) : ∑ a, R j a * Q a i = (1 : Matrix (Fin 3) (Fin 3) ℝ) j i := by
    rw [← h, Matrix.mul_apply]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm (Q _ _), ← Finset.sum_smul, h1]
  simp [Matrix.one_apply]

/-- The derivatives of a turned one-form with a density. -/
private theorem smul_sum_smul_add {R Q : Matrix (Fin 3) (Fin 3) ℝ} (h : R * Q = 1) {c : ℝ}
    (hc : c ≠ 0) (f : Fin 3 → Fin 3 → ℍ[ℝ]) (g : Fin 3 → Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ)
    (b : Fin 3 → ℍ[ℝ]) :
    c • ∑ a, ∑ i, Q a i • (c⁻¹ • (∑ j, R j a • f i j + ∑ j, g i j a • b j) +
        u i • ∑ j, R j a • b j) =
      ∑ i, (f i i + (∑ m, ∑ a, Q a m * g m i a + c * u i) • b i) := by
  have h1 := sum_inv_smul_sum_smul h f
  have h2 := sum_inv_smul_sum_smul h fun i j => u i • b j
  have h3 : ∑ a, ∑ i, Q a i • ∑ j, g i j a • b j = ∑ i, (∑ m, ∑ a, Q a m * g m i a) • b i := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm.trans
      ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm)
  have h4 (a i) : Q a i • (c⁻¹ • (∑ j, R j a • f i j + ∑ j, g i j a • b j) +
      u i • ∑ j, R j a • b j) = c⁻¹ • (Q a i • ∑ j, R j a • f i j) +
        c⁻¹ • (Q a i • ∑ j, g i j a • b j) + Q a i • ∑ j, R j a • u i • b j := by
    simp only [smul_comm _ (u i), ← Finset.smul_sum]
    module
  simp only [h4]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, h1, h2, h3, add_smul, mul_smul, smul_add,
    smul_inv_smul₀ hc, add_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N} {k : T.Index} {b : Form}

namespace IsReading

/-- The derivatives of the density. -/
private theorem frameDeriv_inv_det (h : IsReading V G A₀ R F p) (hy : p y ∈ V) (j : Fin 3) :
    Manifold.frameDeriv T.frame j (fun z => (R (p z)).det⁻¹) y =
      -((R (p y)).det⁻¹ * ∑ i, ∑ c, (R (p y))⁻¹ c i *
        Manifold.frameDeriv T.frame j (fun z => R (p z) i c) y) := by
  have h1 (i c) : MDifferentiableAt I 𝓘(ℝ) (fun z => R (p z) i c) y :=
    (h.contMDiffAt_comp (h.smoothOn i c) hy).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) (fun z i c => R (p z) i c) y :=
    (contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2 fun c =>
      h.contMDiffAt_comp (h.smoothOn i c) hy).mdifferentiableAt (by simp)
  have h3 := (((hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_inv_det
    (M₀ := fun i c => R (p y) i c) (h.det_pos hy).ne')).comp y h2.hasMFDerivAt).mfderiv)
  have h4 (i c : Fin 3) := frameDeriv_clm_apply T.frame j
    ((ContinuousLinearMap.proj c : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘L
      (ContinuousLinearMap.proj i : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)) h2
  refine (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (T.frame j y)) h3).trans ?_
  refine Eq.trans ?_ (congrArg (fun q => -((R (p y)).det⁻¹ * q)) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun c _ => congrArg ((R (p y))⁻¹ c i * ·) (h4 i c).symm))
  simp only [ContinuousLinearMap.comp_apply]
  rfl

private theorem smoothOn_inv_det (h : IsReading V G A₀ R F p) :
    SmoothOn (fun x => (R x).det⁻¹) V := fun x hx => by
  refine ContDiffWithinAt.inv ?_ (h.det_pos hx).ne'
  simp only [Matrix.det_apply]
  exact ContDiffWithinAt.sum fun σ _ =>
    (contDiffWithinAt_prod fun i _ => h.smoothOn (σ i) i x hx).const_smul _

/-- The star of a smooth one-form is smooth. -/
private theorem smoothOn_starOne (h : IsReading V G A₀ R F p) (hb : ∀ a, SmoothOn (b a) V)
    (a : Fin 3) : SmoothOn (starOne G b a) V := by
  have h1 : SmoothOn (fun x => (R x).det⁻¹ • ∑ d, (∑ i, R x i a * R x i d) • b d x) V :=
    fun x hx => (h.smoothOn_inv_det x hx).smul (ContDiffWithinAt.sum fun d _ =>
      (ContDiffWithinAt.sum fun i _ => (h.smoothOn i a x hx).mul (h.smoothOn i d x hx)).smul
        (hb d x hx))
  refine ContDiffOn.congr h1 fun x hx => ?_
  simp only [starOne, h.sqrt_det hx, ← h.transpose_mul_self hx, Matrix.mul_apply,
    Matrix.transpose_apply]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N]

/-- The traces of the structure functions. -/
private theorem sum_bracket (h : IsReading V G A₀ R F p) (hk : y ∈ T.source k)
    (hT : ∀ z ∈ T.source k, p z ∈ V ∧ T.turn k z = 1) (i : Fin 3) :
    ∑ m, T.bracket k m i m y =
      ∑ m, ∑ a, (R (p y))⁻¹ a m * Manifold.frameDeriv T.frame m (fun z => R (p z) i a) y +
        (R (p y)).det * Manifold.frameDeriv T.frame i (fun z => (R (p z)).det⁻¹) y := by
  have hy := (hT y hk).1
  have h0 := (h.det_pos hy).ne'
  have h1 : R (p y) * (R (p y))⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0)
  have h2 : (R (p y))⁻¹ * R (p y) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0)
  have h3 (m : Fin 3) : T.bracket k m i m y =
      ∑ a, (R (p y))⁻¹ a m * ∑ l, T.bracket k m i l y * R (p y) l a := by
    have h4 (l : Fin 3) : ∑ a, (R (p y))⁻¹ a m * (T.bracket k m i l y * R (p y) l a) =
        T.bracket k m i l y * (1 : Matrix (Fin 3) (Fin 3) ℝ) l m := by
      rw [← h1, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [h4, Matrix.one_apply]
  have h4 : ∑ m, ∑ a, (R (p y))⁻¹ a m * (R (p y) m (a + 1) * R (p y) i (a + 2) -
      R (p y) m (a + 2) * R (p y) i (a + 1)) = 0 := by
    have h5 (a c : Fin 3) : ∑ m, (R (p y))⁻¹ a m * R (p y) m c =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a c := by rw [← h2, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, h5]
    simp
  rw [h.frameDeriv_inv_det hy, mul_neg, mul_inv_cancel_left₀ h0]
  have h5 (m a : Fin 3) (q r s : ℝ) : (R (p y))⁻¹ a m * (q - r + 2 * s) =
    (R (p y))⁻¹ a m * q - (R (p y))⁻¹ a m * r + 2 * ((R (p y))⁻¹ a m * s) := by ring
  simp only [h3, h.sum_bracket_mul hk hT, h5, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h4]
  ring

/-- **The divergence.** -/
theorem divergence_readForm (h : IsReading V G A₀ R F p) (hb : ∀ a, SmoothOn (b a) V)
    (hy : p y ∈ V) : F.divergence (readForm R p b) y =
      (Real.sqrt (G (p y)).det)⁻¹ • covDiv A₀ (starOne G b) (p y) := by
  obtain ⟨k, hk, hT⟩ := h.exists_gauge hy
  have h0 := (h.det_pos hy).ne'
  have hRQ : R (p y) * (R (p y))⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0)
  have hQR : (R (p y))⁻¹ * R (p y) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0)
  have hr (i a) : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => R (p z) i a) y :=
    h.contMDiffAt_comp (h.smoothOn i a) hy
  have hb' (j) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => readForm R p b z j) y := by
    change ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => ∑ a, R (p z) j a • b a (p z)) y
    exact contMDiffAt_finsetSum fun a _ => (hr j a).smul (h.contMDiffAt_comp (hb a) hy)
  have hd : MDifferentiableAt I 𝓘(ℝ) (fun z => (R (p z)).det⁻¹) y :=
    (h.contMDiffAt_comp h.smoothOn_inv_det hy).mdifferentiableAt (by simp)
  -- the divergence in the gauge
  have h1 : F.divergence (readForm R p b) y = ∑ i,
      (Manifold.frameDeriv T.frame i (fun z => readForm R p b z i) y +
        (∑ m, T.bracket k m i m y) • readForm R p b y i +
          ⁅∑ a, R (p y) i a • A₀ a (p y), readForm R p b y i⁆) := by
    have h2 (i) : (fun z => F.forms.read k (readForm R p b) z i) =ᶠ[𝓝 y]
        fun z => readForm R p b z i := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
      refine (F.forms_turn_apply k z _ i).trans ?_
      simp [(hT z hz).2.1, (hT z hz).2.2.1, Matrix.one_apply]
    have h3 (i) : Manifold.frameDeriv (T.gauge k) i
        (fun z => F.forms.read k (readForm R p b) z i) y =
          Manifold.frameDeriv T.frame i (fun z => readForm R p b z i) y := by
      have h4 : T.gauge k i y = T.frame i y := by
        simp [MetricFrame.gauge, (hT y hk).2.1, Matrix.one_apply]
      rw [Manifold.frameDeriv, (h2 i).mfderiv_eq, h4]
      rfl
    have h4 (i) (q : ℍ[ℝ]) : ∑ m, T.turn k y i m • F.form k m y q =
        ⁅∑ a, R (p y) i a • A₀ a (p y), q⁆ := by
      rw [← (hT y hk).2.2.2]
      simp [(hT y hk).2.1, Matrix.one_apply, QuaternionBundle.form_apply]
    have h5 := MetricBundle.turn_divergence hk (h.isSmoothAt_readForm hb hy).isDiffAt
    simpa only [(hT y hk).2.2.1, h3, h4, fun i => (h2 i).eq_of_nhds] using h5
  -- the derivatives of the star
  have h2 (i a) : ∑ c, R (p y) i c • SingularInstanton.frameDeriv c (starOne G b a) (p y) =
      (R (p y)).det⁻¹ • (∑ j, R (p y) j a • Manifold.frameDeriv T.frame i
        (fun z => readForm R p b z j) y + ∑ j, Manifold.frameDeriv T.frame i
          (fun z => R (p z) j a) y • readForm R p b y j) +
        Manifold.frameDeriv T.frame i (fun z => (R (p z)).det⁻¹) y •
          ∑ j, R (p y) j a • readForm R p b y j := by
    have h3 : (fun z => starOne G b a (p z)) =ᶠ[𝓝 y]
        fun z => (R (p z)).det⁻¹ • ∑ j, R (p z) j a • readForm R p b z j := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using h.starOne_eq b (hT z hz).1 a
    have h4 : Manifold.frameDeriv T.frame i (fun z => starOne G b a (p z)) y =
        Manifold.frameDeriv T.frame i
          (fun z => (R (p z)).det⁻¹ • ∑ j, R (p z) j a • readForm R p b z j) y := by
      rw [Manifold.frameDeriv, h3.mfderiv_eq]
      rfl
    have h5 (j) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => R (p z) j a • readForm R p b z j) y :=
      (hr j a).smul (hb' j)
    have h6 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => ∑ j, R (p z) j a • readForm R p b z j) y :=
      contMDiffAt_finsetSum fun j _ => h5 j
    rw [← h.frameDeriv_comp (h.smoothOn_starOne hb a) hy i]
    refine h4.trans ?_
    rw [frameDeriv_fun_smul _ _ hd (h6.mdifferentiableAt (by simp)),
      frameDeriv_finsetSum _ _ _ fun j _ => (h5 j).mdifferentiableAt (by simp)]
    simp only [frameDeriv_fun_smul _ _ ((hr _ a).mdifferentiableAt (by simp))
      ((hb' _).mdifferentiableAt (by simp)), Finset.sum_add_distrib]
  have h3 (a) : SingularInstanton.frameDeriv a (starOne G b a) (p y) = ∑ i, (R (p y))⁻¹ a i •
      ∑ c, R (p y) i c • SingularInstanton.frameDeriv c (starOne G b a) (p y) := by
    have h4 (c) : ∑ i, (R (p y))⁻¹ a i * R (p y) i c = (1 : Matrix (Fin 3) (Fin 3) ℝ) a c := by
      rw [← hQR, Matrix.mul_apply]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, h4, Matrix.one_apply]
  have h4 : (R (p y)).det • ∑ a, SingularInstanton.frameDeriv a (starOne G b a) (p y) =
      ∑ i, (Manifold.frameDeriv T.frame i (fun z => readForm R p b z i) y +
        (∑ m, T.bracket k m i m y) • readForm R p b y i) := by
    simp only [h3, h2, h.sum_bracket hk fun z hz => ⟨(hT z hz).1, (hT z hz).2.1⟩]
    exact smul_sum_smul_add hRQ h0 _ (fun i j a => Manifold.frameDeriv T.frame i
      (fun z => R (p z) j a) y) _ _
  have h5 : (R (p y)).det • ∑ a, ⁅A₀ a (p y), starOne G b a (p y)⁆ =
      ∑ i, ⁅∑ a, R (p y) i a • A₀ a (p y), readForm R p b y i⁆ := by
    simp only [h.starOne_eq b hy, Ring.lie_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
      Finset.sum_mul, ← smul_sub, ← Finset.smul_sum, ← Finset.sum_sub_distrib, smul_inv_smul₀ h0]
    exact Finset.sum_comm
  rw [h1, h.sqrt_det hy, inv_inv, Finset.sum_add_distrib, ← h4, ← h5, ← smul_add,
    ← Finset.sum_add_distrib]
  rfl

end IsReading

end FurtherProofs.InstantonKnot
