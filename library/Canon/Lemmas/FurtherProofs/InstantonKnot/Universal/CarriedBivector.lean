/-
Closed bivector fields for different metrics of one manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FrameForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryLength
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BivectorDivergence

/-!
# Bivector fields for different metrics

A surface in a four-manifold is given by a closed bivector field, whose components belong to the
frames of a metric.  For another metric there is a bivector field which has the same integrals with
all two-forms.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.carryBivector T T' β`: the bivector field for `T'`.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.integral_carryBivector`: the integrals.
* `FurtherProofs.InstantonKnot.IsClosedBivector.carryBivector`: it is closed.
-/

open scoped Manifold ContDiff Matrix RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {n : ℕ}

/-- Sums over both indices as products of matrices. -/
private theorem sum_sum_mul_mul (D : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → Fin n → ℝ)
    (p q : Fin n) : ∑ i, ∑ k, D i p * D k q * b i k = (Dᵀ * Matrix.of b * D) p q := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- A two-form on combinations of vectors. -/
private theorem sum_sum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E [⋀^Fin 2]→L[ℝ] ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → E) (i k : Fin n) :
    ∑ p, ∑ q, D i p * D k q * η ![v p, v q] = η ![∑ p, D i p • v p, ∑ q, D k q • v q] := by
  have h (c : Fin n → ℝ) (w : E) : η ![∑ p, c p • v p, w] = ∑ p, c p * η ![v p, w] := by
    have h1 := congrArg (fun L : E [⋀^Fin 1]→L[ℝ] ℝ => L ![w])
      (map_sum η.curryLeft (fun p => c p • v p) Finset.univ)
    simp only [map_smul] at h1
    exact h1.trans (by simp)
  have hs (a b : E) : η ![a, b] = -η ![b, a] := by
    refine (congrArg η ?_).trans (η.map_swap ![b, a] zero_ne_one)
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hs, h, ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [hs (v p), mul_assoc, mul_neg]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' T'' : MetricFrame I M n}
  {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}

namespace MetricFrame

/-- The frames of two metrics. -/
private theorem derivMatrix_id_mul (x : M) : T.derivMatrix T' id x * T'.derivMatrix T'' id x =
    T.derivMatrix T'' id x :=
  (derivMatrix_comp (T := T'') (T' := T') (T'' := T) (f := id) (g := id) (x := x)
    mdifferentiableAt_id mdifferentiableAt_id).symm

/-- The bivector field `β` for another metric, which has the same integrals with two-forms. -/
def carryBivector (T T' : MetricFrame I M n)
    (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) (x : M) :
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ :=
  WithLp.toLp 2 fun p => WithLp.toLp 2 fun q => (T.derivMatrix T' id x).det⁻¹ *
    ∑ i, ∑ k, T.derivMatrix T' id x i p * T.derivMatrix T' id x k q * β x i k

theorem carryBivector_apply (x : M) (p q : Fin n) : T.carryBivector T' β x p q =
    (T.derivMatrix T' id x).det⁻¹ *
      ∑ i, ∑ k, T.derivMatrix T' id x i p * T.derivMatrix T' id x k q * β x i k := rfl

private theorem of_carryBivector (x : M) : Matrix.of (fun p q => T.carryBivector T' β x p q) =
    (T.derivMatrix T' id x).det⁻¹ • ((T.derivMatrix T' id x)ᵀ * Matrix.of (fun i k => β x i k) *
      T.derivMatrix T' id x) :=
  Matrix.ext fun p q => congrArg _ (sum_sum_mul_mul _ _ p q)

/-- **Carrying twice.** -/
theorem carryBivector_carryBivector :
    T'.carryBivector T'' (T.carryBivector T' β) = T.carryBivector T'' β := by
  funext x
  refine PiLp.ext fun p => PiLp.ext fun q => congrFun (congrFun (?_ : Matrix.of (fun p q =>
    T'.carryBivector T'' (T.carryBivector T' β) x p q) = Matrix.of fun p q =>
      T.carryBivector T'' β x p q) p) q
  rw [of_carryBivector, of_carryBivector, of_carryBivector,
    ← derivMatrix_id_mul (T := T) (T' := T') (T'' := T''), Matrix.det_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_inv, mul_comm]

theorem carryBivector_self : T.carryBivector T β = β := funext fun x => by
  refine PiLp.ext fun p => PiLp.ext fun q => ?_
  rw [carryBivector_apply, derivMatrix_eq_one (.of_forall fun _ => rfl)]
  simp [Matrix.one_apply]

/-- For isometric metrics the components are turned like the frames. -/
theorem IsIsometry.carryBivector_apply (h : T.IsIsometry T' (.refl M)) (x : M) (p q : Fin n) :
    T.carryBivector T' β x p q =
      ∑ i, ∑ k, T.derivMatrix T' id x i p * T.derivMatrix T' id x k q * β x i k := by
  obtain ⟨R, hR, h1⟩ := h.exists_turn x trivial
  have h2 : T.derivMatrix T' id x = R := T'.eq_of_sum_smul_frame_eq (x := x) fun i =>
    (mfderiv_frame_eq_sum T T' id x i).symm.trans (h1 i)
  rw [MetricFrame.carryBivector_apply, h2, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, inv_one,
    one_mul]

variable (h : T.IsPositive T' (.refl M))
include h

private theorem det_derivMatrix_pos (x : M) : 0 < (T.derivMatrix T' id x).det := by
  obtain ⟨B, hB, h1⟩ := h.exists_matrix x trivial
  rwa [T'.eq_of_sum_smul_frame_eq (x := x) fun i =>
    (mfderiv_frame_eq_sum T T' id x i).symm.trans (h1 i)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The volumes of two metrics. -/
private theorem exists_volume_eq : ∃ g : M → ℝ, Continuous g ∧
    (∀ x, 0 < g x ∧ g x = (T.derivMatrix T' id x).det⁻¹) ∧
      T.volume = T'.volume.withDensity fun x => ENNReal.ofReal (g x) := by
  obtain ⟨G, -, hG⟩ := exists_isIsometry_stretch h (φ := fun _ => 1) contMDiff_const
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ _ => trivial)
  have h1 : T.IsIsometry (T'.stretch G) (.refl M) := ⟨contMDiff_id.contMDiffOn,
    contMDiff_id.contMDiffOn, fun x _ => (hG isOpen_univ fun _ _ => rfl).exists_turn x ⟨⟨⟩, ⟨⟩⟩⟩
  refine ⟨fun x => (G.toFun x).det⁻¹, G.continuous_det.inv₀ fun x => (G.det_pos x).ne',
    fun x => ⟨inv_pos.2 (G.det_pos x), ?_⟩, by rw [h1.volume_eq, G.volume_stretch]⟩
  obtain ⟨R, hR, h2⟩ := h1.exists_turn x trivial
  have h3 : T.derivMatrix T' id x = R * G.toFun x := T'.eq_of_sum_smul_frame_eq (x := x) fun i =>
    (mfderiv_frame_eq_sum T T' id x i).symm.trans ((h2 i).trans
      (sum_mul_smul R (G.toFun x) (fun l => T'.frame l x) i).symm)
  rw [h3, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, one_mul]

/-- **The integrals with two-forms** are the same. -/
theorem integral_carryBivector (c : M → Fin n → Fin n → ℝ) :
    ∫ x, ∑ p, ∑ q, T.carryBivector T' β x p q *
        ∑ i, ∑ k, T'.derivMatrix T id x p i * T'.derivMatrix T id x q k * c x i k ∂T'.volume =
      ∫ x, ∑ i, ∑ k, β x i k * c x i k ∂T.volume := by
  obtain ⟨g, hg, h1, h2⟩ := exists_volume_eq h
  rw [h2, integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (h1 x).1.le, (h1 x).2, smul_eq_mul]
  have h4 : T.derivMatrix T' id x * T'.derivMatrix T id x = 1 :=
    (derivMatrix_id_mul x).trans (derivMatrix_eq_one (.of_forall fun _ => rfl))
  have h5 (p q : Fin n) := sum_sum_mul_mul (T'.derivMatrix T id x)ᵀ (c x) p q
  simp only [Matrix.transpose_apply, Matrix.transpose_transpose] at h5
  simp only [h5]
  show (Matrix.of (fun p q => T.carryBivector T' β x p q) * (T'.derivMatrix T id x *
    Matrix.of (c x) * (T'.derivMatrix T id x)ᵀ)ᵀ).trace = (T.derivMatrix T' id x).det⁻¹ *
      (Matrix.of (fun i k => β x i k) * (Matrix.of (c x))ᵀ).trace
  rw [of_carryBivector, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  refine congrArg ((T.derivMatrix T' id x).det⁻¹ * ·) ?_
  calc _ = ((T.derivMatrix T' id x)ᵀ * (Matrix.of (fun i k => β x i k) *
        (T.derivMatrix T' id x * T'.derivMatrix T id x) * (Matrix.of (c x))ᵀ *
          (T'.derivMatrix T id x)ᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = (Matrix.of (fun i k => β x i k) * (Matrix.of (c x))ᵀ *
        (T.derivMatrix T' id x * T'.derivMatrix T id x)ᵀ).trace := by
      rw [Matrix.trace_mul_comm, h4, mul_one, ← h4, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4, Matrix.transpose_one, mul_one]

omit h in
/-- The integrals with two-forms for a metric which is given by matrices. -/
theorem integral_carryBivector_stretch (G : T.Stretch) (c : M → Fin n → Fin n → ℝ) :
    ∫ x, ∑ p, ∑ q, T.carryBivector (T.stretch G) β x p q *
        ∑ i, ∑ k, G.toFun x p i * G.toFun x q k * c x i k ∂(T.stretch G).volume =
      ∫ x, ∑ i, ∑ k, β x i k * c x i k ∂T.volume := by
  have h1 (x : M) : (T.stretch G).derivMatrix T id x = G.toFun x := by
    refine T.eq_of_sum_smul_frame_eq (x := x) fun i =>
      (mfderiv_frame_eq_sum (T.stretch G) T id x i).symm.trans ?_
    rw [mfderiv_id]
    rfl
  simpa only [h1] using integral_carryBivector (T.isPositive_stretch G).symm c

end MetricFrame

variable [FiniteDimensional ℝ E]

/-- The components of a bivector field in a gauge. -/
private theorem read_eq (k : T.Index) (x : M) (i l : Fin n) :
    (MetricBundle.trivial T ℝ).forms.forms.read k β x i l =
      (T.turn k x * Matrix.of (fun i k => β x i k) * (T.turn k x)ᵀ) i l := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [MetricBundle.read, MetricBundle.forms_turn_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, MetricBundle.trivial_turn, LinearIsometryEquiv.coe_refl, id_eq, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun p _ => congrArg _ (Finset.sum_congr rfl fun q _ => mul_comm _ _)

/-- The components for another metric in a gauge. -/
private theorem read_carryBivector (m : T.Index) (k : T'.Index) (x : M) (i l : Fin n) :
    (MetricBundle.trivial T' ℝ).forms.forms.read k (T.carryBivector T' β) x i l =
      (T.turn m x * T.derivMatrix T' id x * (T'.turn k x)ᵀ).det⁻¹ * ∑ p, ∑ q,
        (T.turn m x * T.derivMatrix T' id x * (T'.turn k x)ᵀ) p i *
          (T.turn m x * T.derivMatrix T' id x * (T'.turn k x)ᵀ) q l *
            (MetricBundle.trivial T ℝ).forms.forms.read m β x p q := by
  have h1 : Matrix.of (fun i l => (MetricBundle.trivial T ℝ).forms.forms.read m β x i l) = _ :=
    Matrix.ext fun i l => read_eq m x i l
  have h2 := transpose_mul_of_mem (T.turn_mem m x)
  rw [sum_sum_mul_mul, h1, read_eq, MetricFrame.of_carryBivector, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem m x)).2,
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T'.turn_mem k x)).2, one_mul, mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  refine congrArg (_ * ·) (congrFun (congrFun ?_ i) l)
  calc _ = T'.turn k x * ((T.derivMatrix T' id x)ᵀ * ((T.turn m x)ᵀ * T.turn m x) *
        Matrix.of (fun i k => β x i k) * ((T.turn m x)ᵀ * T.turn m x) * T.derivMatrix T' id x) *
        (T'.turn k x)ᵀ := by rw [h2, mul_one, mul_one]
    _ = _ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Bivector fields for another metric are smooth. -/
private theorem isSmooth_carryBivector (h : T.IsPositive T' (.refl M))
    (hβ : (MetricBundle.trivial T ℝ).forms.forms.IsSmooth β) :
    (MetricBundle.trivial T' ℝ).forms.forms.IsSmooth (T.carryBivector T' β) := by
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  have hk := T'.mem_source_index x
  set k := T'.index x
  have hm := T.mem_source_index x
  set m := T.index x
  refine (MetricBundle.isSmoothAt_iff hk).2 ?_
  have h1 (i p : Fin n) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x => (T.turn m x * T.derivMatrix T' id x * (T'.turn k x)ᵀ) i p) x :=
    (MetricFrame.contMDiffAt_derivMatrix (P := ℝ) (r := fun _ => (id : M → M)) contMDiff_snd
      (q := (0, x)) hk hm i p).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x => (T.turn m x * T.derivMatrix T' id x * (T'.turn k x)ᵀ).det) x := by
    simp only [Matrix.det_apply']
    exact contMDiffAt_finsetSum fun σ _ =>
      contMDiffAt_const.mul (contMDiffAt_finsetProd fun i _ => h1 _ _)
  have h3 : (T.turn m x * T.derivMatrix T' id x * (T'.turn k x)ᵀ).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem m x)).2,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T'.turn_mem k x)).2, one_mul, mul_one]
    exact (MetricFrame.det_derivMatrix_pos h x).ne'
  have h4 (p q : Fin n) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x => (MetricBundle.trivial T ℝ).forms.forms.read m β x p q) x :=
    (PiLp.proj 2 (fun _ : Fin n => ℝ) q : _ →L[ℝ] ℝ).contMDiff.contMDiffAt.comp x
      ((PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) p : _ →L[ℝ] _).contMDiff
        |>.contMDiffAt.comp x (hβ.contMDiffAt hm))
  exact ((PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.2
    fun i => (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.2
      fun l => (h2.inv₀ h3).mul (contMDiffAt_finsetSum fun p _ => contMDiffAt_finsetSum
        fun q _ => ((h1 p i).mul (h1 q l)).mul (h4 p q))))).congr_of_eventuallyEq
          (.of_forall fun y => PiLp.ext fun i => PiLp.ext fun l => read_carryBivector m k y i l)

/-- Bivector fields for another metric. -/
private theorem isBivector_carryBivector (h : T.IsPositive T' (.refl M)) (hβ : IsBivector T β) :
    IsBivector T' (T.carryBivector T' β) where
  isSmooth := isSmooth_carryBivector h hβ.isSmooth
  hasCompactSupport := hβ.hasCompactSupport.mono fun x hx h0 => hx <| PiLp.ext fun p =>
    PiLp.ext fun q => by
      rw [MetricFrame.carryBivector_apply]
      simp [h0]
  swap x p q := by
    rw [MetricFrame.carryBivector_apply, MetricFrame.carryBivector_apply, Finset.sum_comm,
      ← mul_neg]
    simp only [← Finset.sum_neg_distrib]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_)
    rw [hβ.swap]
    ring

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M]

/-- The integral with the exterior derivative of a one-form. -/
private theorem integral_extDeriv (hβ : IsBivector T β) {a : M → PiLp 2 fun _ : Fin n => ℝ}
    (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) :
    ∫ x, ∑ i, ∑ k, β x i k * (MetricBundle.trivial T ℝ).extDeriv a i k x ∂T.volume =
      -2 * ∫ x, ⟪a x, (MetricBundle.trivial T ℝ).forms.divergence β x⟫ ∂T.volume := by
  rw [MetricBundle.integral_inner_divergence _ ha hβ.isSmooth (.inr hβ.hasCompactSupport),
    neg_mul_neg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 := hβ.sum_mul_swap x fun i k => (MetricBundle.trivial T ℝ).forms.deriv i a x k
  have h2 : ⟪(MetricBundle.trivial T ℝ).forms.gradient a x, β x⟫ =
      ∑ i, ∑ k, β x i k * (MetricBundle.trivial T ℝ).forms.deriv i a x k :=
    (real_inner_comm _ _).trans (inner_eq_sum_mul _ _)
  simp only [mul_add, Finset.sum_add_distrib] at h1
  simp only [h2, MetricBundle.extDeriv, mul_sub, Finset.sum_sub_distrib]
  linarith

omit [SigmaCompactSpace M] [T2Space M] in
/-- A form has no divergence if its integral with the divergence vanishes. -/
private theorem eq_zero_of_integral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {a : M → PiLp 2 fun _ : Fin n => V}
    (ha : F.forms.IsSmooth a) (hc : HasCompactSupport a) (h : F.IsSmooth (F.divergence a) →
      ∫ x, ⟪F.divergence a x, F.divergence a x⟫ ∂T.volume = 0) (x : M) : F.divergence a x = 0 := by
  have h1 : F.IsSmooth (F.divergence a) :=
    F.isParallel_traceForm.isSmooth (MetricBundle.isSmooth_gradient ha)
  have h2 : HasCompactSupport fun x => traceForm (F.forms.gradient a x) :=
    (MetricBundle.hasCompactSupport_gradient (F := F.forms) hc).comp_left (map_zero traceForm)
  have h3 : Continuous fun x => ⟪F.divergence a x, F.divergence a x⟫ := by
    simp only [real_inner_self_eq_norm_sq]
    exact h1.continuous_norm.pow 2
  exact inner_self_eq_zero.1 (congrFun ((h3.ae_eq_iff_eq T.volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
      (h3.integrable_of_hasCompactSupport (HasCompactSupport.comp_left (f := F.divergence a)
        (g := fun v => ⟪v, v⟫) h2 (inner_zero_left _)))).1 (h h1))) x)

/-- **Closed bivector fields** are closed for each metric. -/
theorem IsClosedBivector.carryBivector (hβ : IsClosedBivector T β)
    (h : T.IsPositive T' (.refl M)) : IsClosedBivector T' (T.carryBivector T' β) := by
  have hb := isBivector_carryBivector h hβ.isBivector
  refine ⟨hb.isSmooth, hb.hasCompactSupport, hb.swap,
    eq_zero_of_integral hb.isSmooth hb.hasCompactSupport fun ha => ?_⟩
  obtain ⟨θ, hθ, hθa⟩ := T'.exists_components_eq ha
  have h1 (x : M) (p q : Fin n) : (MetricBundle.trivial T' ℝ).extDeriv (T'.components θ) p q x =
      ∑ i, ∑ k, T'.derivMatrix T id x p i * T'.derivMatrix T id x q k *
        (MetricBundle.trivial T ℝ).extDeriv (T.components θ) i k x := by
    have h2 (p : Fin n) : T'.frame p x = ∑ i, T'.derivMatrix T id x p i • T.frame i x :=
      (T.sum_coeff_smul x _).symm.trans (by simp [MetricFrame.derivMatrix])
    simp only [T'.extDeriv_components hθ, T.extDeriv_components hθ]
    rw [h2 p, h2 q]
    exact (sum_sum_apply (E := E) (Manifold.extDeriv I θ x) _ (fun i => T.frame i x) p q).symm
  have h2 := integral_extDeriv hb ha
  have h3 : (∫ x, ∑ p, ∑ q, T.carryBivector T' β x p q *
      (MetricBundle.trivial T' ℝ).extDeriv (T'.components θ) p q x ∂T'.volume) = 0 := by
    simp only [h1]
    rw [MetricFrame.integral_carryBivector h fun x i k =>
      (MetricBundle.trivial T ℝ).extDeriv (T.components θ) i k x,
      integral_extDeriv hβ.isBivector (T.isSmooth_components hθ)]
    simp only [hβ.divergence_eq_zero, inner_zero_right, integral_zero, mul_zero]
  rw [hθa, h2] at h3
  exact (mul_eq_zero.1 h3).resolve_left (by norm_num)

end FurtherProofs.InstantonKnot
