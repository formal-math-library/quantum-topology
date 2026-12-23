/-
The divergence of singular forms over a cobordism, read on a manifold.
-/
import Canon.Lemmas.Manifold.Divergence.Determinant
import Canon.Lemmas.FurtherProofs.SingularCobordism.SelfDual

/-!
# The divergence over the complement of a surface

The divergence of a one-form on the complement of a surface in `ℝ × S³` is given in the frame
`(∂/∂t, e₁, e₂, e₃)` by the Gram matrix.  On the manifold over `ℝ × S³` it is the covariant
divergence.

## Main result

* `FurtherProofs.InstantonKnot.IsCobordismReading.divergence_readPath`: the divergence.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivative of the inverse of the determinant. -/
private theorem hasFDerivAt_inv_det {M₀ : Fin 4 → Fin 4 → ℝ} (h0 : (Matrix.of M₀).det ≠ 0) :
    HasFDerivAt (fun M : Fin 4 → Fin 4 → ℝ => (Matrix.of M).det⁻¹)
      (-((Matrix.of M₀).det⁻¹ • ∑ i, ∑ c, (Matrix.of M₀)⁻¹ c i •
        ((ContinuousLinearMap.proj c : (Fin 4 → ℝ) →L[ℝ] ℝ) ∘L
          (ContinuousLinearMap.proj i : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ)))) M₀ := by
  set Q := (Matrix.of M₀)⁻¹
  have h1 : Matrix.of M₀ * Q = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0)
  have h2 : (Matrix.of M₀).det * Q.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  have h3 := hasFDerivAt_det_of_eq_one (A := fun M : Fin 4 → Fin 4 → ℝ => Matrix.of M * Q)
    (A' := fun i j => ∑ c, Q c j • ((ContinuousLinearMap.proj c : (Fin 4 → ℝ) →L[ℝ] ℝ) ∘L
          (ContinuousLinearMap.proj i : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ))) (y₀ := M₀)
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
private theorem sum_inv_smul_sum_smul {R Q : Matrix (Fin 4) (Fin 4) ℝ} (h : R * Q = 1)
    (f : Fin 4 → Fin 4 → ℍ[ℝ]) : ∑ a, ∑ i, Q a i • ∑ j, R j a • f i j = ∑ i, f i i := by
  have h1 (i j : Fin 4) : ∑ a, R j a * Q a i = (1 : Matrix (Fin 4) (Fin 4) ℝ) j i := by
    rw [← h, Matrix.mul_apply]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm (Q _ _), ← Finset.sum_smul, h1]
  simp [Matrix.one_apply]

/-- The derivatives of a turned one-form with a density. -/
private theorem smul_sum_smul_add {R Q : Matrix (Fin 4) (Fin 4) ℝ} (h : R * Q = 1) {c : ℝ}
    (hc : c ≠ 0) (f : Fin 4 → Fin 4 → ℍ[ℝ]) (g : Fin 4 → Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℝ)
    (b : Fin 4 → ℍ[ℝ]) :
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
  [IsManifold I ∞ N] {T : MetricFrame I N 4} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath}
  {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]} {y : N} {k : T.Index}

namespace IsCobordismReading

/-- The derivatives of the density. -/
private theorem frameDeriv_inv_det (h : IsCobordismReading W G A₀ R F p)
    (hy : (p y).2 ∈ W (p y).1) (j : Fin 4) :
    Manifold.frameDeriv T.frame j (fun z => (R (p z).1 (p z).2).det⁻¹) y =
      -((R (p y).1 (p y).2).det⁻¹ * ∑ i, ∑ c, (R (p y).1 (p y).2)⁻¹ c i *
        Manifold.frameDeriv T.frame j (fun z => R (p z).1 (p z).2 i c) y) := by
  have h2 : MDifferentiableAt I 𝓘(ℝ, Fin 4 → Fin 4 → ℝ) (fun z i c => R (p z).1 (p z).2 i c) y :=
    (contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2 fun c =>
      h.contMDiffAt_comp (h.isSmoothOver i c) hy).mdifferentiableAt (by simp)
  have h3 := (((hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_inv_det
    (M₀ := fun i c => R (p y).1 (p y).2 i c) (h.det_pos hy).ne')).comp y h2.hasMFDerivAt).mfderiv)
  have h4 (i c : Fin 4) := frameDeriv_clm_apply T.frame j
    ((ContinuousLinearMap.proj c : (Fin 4 → ℝ) →L[ℝ] ℝ) ∘L
      (ContinuousLinearMap.proj i : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ)) h2
  refine (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (T.frame j y)) h3).trans ?_
  refine Eq.trans ?_ (congrArg (fun q => -((R (p y).1 (p y).2).det⁻¹ * q))
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
      congrArg ((R (p y).1 (p y).2)⁻¹ c i * ·) (h4 i c).symm))
  simp only [ContinuousLinearMap.comp_apply]
  rfl

private theorem isSmoothOver_inv_det (h : IsCobordismReading W G A₀ R F p) :
    IsSmoothOver W fun t x => (R t x).det⁻¹ := fun q hq => by
  refine ContDiffWithinAt.inv ?_ (h.det_pos hq).ne'
  simp only [Matrix.det_apply]
  exact ContDiffWithinAt.sum fun σ _ =>
    (contDiffWithinAt_prod fun i _ => h.isSmoothOver (σ i) i q hq).const_smul _

/-- The vector field dual to a one-form. -/
theorem raise_eq (h : IsCobordismReading W G A₀ R F p) (u : PairPath) (hy : (p y).2 ∈ W (p y).1)
    (μ : Fin 4) : raise G u μ (p y).1 (p y).2 =
      (R (p y).1 (p y).2).det⁻¹ • ∑ i, R (p y).1 (p y).2 i μ • readPath R p u y i := by
  have h1 (ν : Fin 4) : (G (p y).1 (p y).2)⁻¹ μ ν =
      ∑ i, R (p y).1 (p y).2 i μ * R (p y).1 (p y).2 i ν := by
    rw [← h.transpose_mul_self hy, Matrix.mul_apply]
    rfl
  have h2 : raise G u μ (p y).1 (p y).2 = √(G (p y).1 (p y).2).det •
      ∑ ν, (G (p y).1 (p y).2)⁻¹ μ ν • component u ν (p y).1 (p y).2 := by
    rw [Fin.sum_univ_succ]
    rfl
  simp only [h2, h.sqrt_det hy, h1, readPath, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The dual vector field of a smooth one-form is smooth. -/
private theorem isSmoothOver_raise (h : IsCobordismReading W G A₀ R F p)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (μ : Fin 4) : IsSmoothOver W (raise G u μ) := by
  have h1 : IsSmoothOver W fun t x => (R t x).det⁻¹ •
      ∑ ν, (∑ i, R t x i μ * R t x i ν) • component u ν t x :=
    fun q hq => (h.isSmoothOver_inv_det q hq).smul (ContDiffWithinAt.sum fun ν _ =>
      (ContDiffWithinAt.sum fun i _ => (h.isSmoothOver i μ q hq).mul
        (h.isSmoothOver i ν q hq)).smul (hu ν q hq))
  refine ContDiffOn.congr h1 fun q hq => ?_
  have h2 : raise G u μ q.1 (‖q.2‖⁻¹ • q.2) = √(G q.1 (‖q.2‖⁻¹ • q.2)).det •
      ∑ ν, (G q.1 (‖q.2‖⁻¹ • q.2))⁻¹ μ ν • component u ν q.1 (‖q.2‖⁻¹ • q.2) := by
    rw [Fin.sum_univ_succ]
    rfl
  simp only [h2, h.sqrt_det hq, ← h.transpose_mul_self hq, Matrix.mul_apply,
    Matrix.transpose_apply]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N]

/-- The traces of the structure functions. -/
private theorem sum_bracket (h : IsCobordismReading W G A₀ R F p) (hk : y ∈ T.source k)
    (hT : ∀ z ∈ T.source k, (p z).2 ∈ W (p z).1 ∧ T.turn k z = 1) (i : Fin 4) :
    ∑ m, T.bracket k m i m y = ∑ m, ∑ a, (R (p y).1 (p y).2)⁻¹ a m *
        Manifold.frameDeriv T.frame m (fun z => R (p z).1 (p z).2 i a) y +
      (R (p y).1 (p y).2).det *
        Manifold.frameDeriv T.frame i (fun z => (R (p z).1 (p z).2).det⁻¹) y := by
  have hy := (hT y hk).1
  have h0 := (h.det_pos hy).ne'
  have h1 : R (p y).1 (p y).2 * (R (p y).1 (p y).2)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0)
  have h2 : (R (p y).1 (p y).2)⁻¹ * R (p y).1 (p y).2 = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0)
  have h3 (m : Fin 4) : T.bracket k m i m y =
      ∑ a, (R (p y).1 (p y).2)⁻¹ a m * ∑ l, T.bracket k m i l y * R (p y).1 (p y).2 l a := by
    have h4 (l : Fin 4) :
        ∑ a, (R (p y).1 (p y).2)⁻¹ a m * (T.bracket k m i l y * R (p y).1 (p y).2 l a) =
          T.bracket k m i l y * (1 : Matrix (Fin 4) (Fin 4) ℝ) l m := by
      rw [← h1, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [h4, Matrix.one_apply]
  have h4 : ∑ m, ∑ a, (R (p y).1 (p y).2)⁻¹ a m *
      frameConstants (R (p y).1 (p y).2 m) (R (p y).1 (p y).2 i) a = 0 := by
    have h5 (a c : Fin 4) : ∑ m, (R (p y).1 (p y).2)⁻¹ a m * R (p y).1 (p y).2 m c =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) a c := by rw [← h2, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => Fin.cases (by simp [frameConstants]) (fun a => ?_) a
    simp only [frameConstants, Fin.cons_succ, mul_sub, mul_left_comm _ (2 : ℝ),
      Finset.sum_sub_distrib]
    simp only [← mul_assoc]
    simp only [mul_assoc (2 : ℝ), ← Finset.mul_sum, ← Finset.sum_mul]
    simp [h5]
  rw [h.frameDeriv_inv_det hy, mul_neg, mul_inv_cancel_left₀ h0]
  simp only [h3, h.sum_bracket_mul hk hT, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [h4, add_zero, sub_eq_add_neg]

/-- **The divergence.** -/
theorem divergence_readPath (h : IsCobordismReading W G A₀ R F p)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (hy : (p y).2 ∈ W (p y).1) :
    F.divergence (readPath R p u) y = divergence G A₀ u (p y).1 (p y).2 := by
  obtain ⟨k, hk, hT⟩ := h.exists_gauge hy
  have h0 := (h.det_pos hy).ne'
  have hRQ : R (p y).1 (p y).2 * (R (p y).1 (p y).2)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0)
  have hQR : (R (p y).1 (p y).2)⁻¹ * R (p y).1 (p y).2 = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0)
  have hr (i a) : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => R (p z).1 (p z).2 i a) y :=
    h.contMDiffAt_comp (h.isSmoothOver i a) hy
  have hb (j) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => readPath R p u z j) y :=
    h.contMDiffAt_component hu hy j
  have hd : MDifferentiableAt I 𝓘(ℝ) (fun z => (R (p z).1 (p z).2).det⁻¹) y :=
    (h.contMDiffAt_comp h.isSmoothOver_inv_det hy).mdifferentiableAt (by simp)
  -- the divergence in the gauge
  have h1 : F.divergence (readPath R p u) y = ∑ i,
      (Manifold.frameDeriv T.frame i (fun z => readPath R p u z i) y +
        (∑ m, T.bracket k m i m y) • readPath R p u y i +
          ⁅readPath R p A₀ y i, readPath R p u y i⁆) := by
    have h2 (i) : (fun z => F.forms.read k (readPath R p u) z i) =ᶠ[𝓝 y]
        fun z => readPath R p u z i := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
      refine (F.forms_turn_apply k z _ i).trans ?_
      simp [(hT z hz).2.1, (hT z hz).2.2.1, Matrix.one_apply]
    have h3 (i) : Manifold.frameDeriv (T.gauge k) i
        (fun z => F.forms.read k (readPath R p u) z i) y =
          Manifold.frameDeriv T.frame i (fun z => readPath R p u z i) y := by
      have h4 : T.gauge k i y = T.frame i y := by
        simp [MetricFrame.gauge, (hT y hk).2.1, Matrix.one_apply]
      rw [Manifold.frameDeriv, (h2 i).mfderiv_eq, h4]
      rfl
    have h4 (i) (q : ℍ[ℝ]) : ∑ m, T.turn k y i m • F.form k m y q = ⁅readPath R p A₀ y i, q⁆ := by
      rw [← (hT y hk).2.2.2]
      simp [(hT y hk).2.1, Matrix.one_apply, QuaternionBundle.form_apply]
    have h5 := MetricBundle.turn_divergence hk (h.isSmoothAt_readPath hu hy).isDiffAt
    simpa only [(hT y hk).2.2.1, h3, h4, fun i => (h2 i).eq_of_nhds] using h5
  set D : Fin 4 → Fin 4 → ℍ[ℝ] := fun μ ν => surfaceDeriv (raise G u ν) (p y) (Pi.single μ 1)
  -- the derivatives of the dual vector field
  have h2 (i a) : ∑ c, R (p y).1 (p y).2 i c • D c a =
      (R (p y).1 (p y).2).det⁻¹ • (∑ j, R (p y).1 (p y).2 j a • Manifold.frameDeriv T.frame i
        (fun z => readPath R p u z j) y + ∑ j, Manifold.frameDeriv T.frame i
          (fun z => R (p z).1 (p z).2 j a) y • readPath R p u y j) +
        Manifold.frameDeriv T.frame i (fun z => (R (p z).1 (p z).2).det⁻¹) y •
          ∑ j, R (p y).1 (p y).2 j a • readPath R p u y j := by
    have h3 : (fun z => raise G u a (p z).1 (p z).2) =ᶠ[𝓝 y] fun z =>
        (R (p z).1 (p z).2).det⁻¹ • ∑ j, R (p z).1 (p z).2 j a • readPath R p u z j := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using h.raise_eq u (hT z hz).1 a
    have h4 : Manifold.frameDeriv T.frame i (fun z => raise G u a (p z).1 (p z).2) y =
        Manifold.frameDeriv T.frame i (fun z =>
          (R (p z).1 (p z).2).det⁻¹ • ∑ j, R (p z).1 (p z).2 j a • readPath R p u z j) y := by
      rw [Manifold.frameDeriv, h3.mfderiv_eq]
      rfl
    have h5 (j) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => R (p z).1 (p z).2 j a • readPath R p u z j)
        y := (hr j a).smul (hb j)
    have h6 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun z => ∑ j, R (p z).1 (p z).2 j a • readPath R p u z j) y :=
      contMDiffAt_finsetSum fun j _ => h5 j
    rw [← surfaceDeriv_eq_sum, ← h.frameDeriv_comp (h.isSmoothOver_raise hu a) hy i]
    refine h4.trans ?_
    rw [frameDeriv_fun_smul _ _ hd (h6.mdifferentiableAt (by simp)),
      frameDeriv_finsetSum _ _ _ fun j _ => (h5 j).mdifferentiableAt (by simp)]
    simp only [frameDeriv_fun_smul _ _ ((hr _ a).mdifferentiableAt (by simp))
      ((hb _).mdifferentiableAt (by simp)), Finset.sum_add_distrib]
  have h3 (a) : D a a = ∑ i, (R (p y).1 (p y).2)⁻¹ a i • ∑ c, R (p y).1 (p y).2 i c • D c a := by
    have h4 (c) : ∑ i, (R (p y).1 (p y).2)⁻¹ a i * R (p y).1 (p y).2 i c =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) a c := by rw [← hQR, Matrix.mul_apply]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, h4, Matrix.one_apply]
  have h4 : (R (p y).1 (p y).2).det • ∑ a, D a a =
      ∑ i, (Manifold.frameDeriv T.frame i (fun z => readPath R p u z i) y +
        (∑ m, T.bracket k m i m y) • readPath R p u y i) := by
    simp only [h3, h2, h.sum_bracket hk fun z hz => ⟨(hT z hz).1, (hT z hz).2.1⟩]
    exact smul_sum_smul_add hRQ h0 _ (fun i j a => Manifold.frameDeriv T.frame i
      (fun z => R (p z).1 (p z).2 j a) y) _ _
  have h5 : (R (p y).1 (p y).2).det • ∑ a, ⁅component A₀ a (p y).1 (p y).2,
      raise G u a (p y).1 (p y).2⁆ = ∑ i, ⁅readPath R p A₀ y i, readPath R p u y i⁆ := by
    have h6 (i) : readPath R p A₀ y i =
        ∑ a, R (p y).1 (p y).2 i a • component A₀ a (p y).1 (p y).2 := rfl
    simp only [h.raise_eq u hy, h6, Ring.lie_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
      Finset.sum_mul, ← smul_sub, ← Finset.smul_sum, ← Finset.sum_sub_distrib, smul_inv_smul₀ h0]
    exact Finset.sum_comm
  rw [h1, Finset.sum_add_distrib, ← h4, ← h5, ← smul_add, ← Finset.sum_add_distrib, divergence,
    h.sqrt_det hy, inv_inv, Fin.sum_univ_succ]
  simp only [D, surfaceDeriv_single_zero, surfaceDeriv_single_succ]
  rfl

end IsCobordismReading

end FurtherProofs.InstantonKnot
