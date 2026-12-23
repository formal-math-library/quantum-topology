/-
Linear charts of index zero whose image is the whole space.
-/
import Canon.Published2.Morse.GradientLike
import Canon.Published2.Morse.StableManifold
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Linear charts onto the whole space

In a linear chart of index zero the trajectories of the vector field are the curves `e^t v`. If the
image of the chart is the whole space, then these trajectories run for all times, and on a Hausdorff
manifold the chart is defined on the whole unstable manifold of its centre.

The identity is such a chart of the radial field. The contraction of `ℝⁿ` to its unit ball is a linear
chart, not onto, of a field whose trajectories reach infinity in finite time.
-/

open Filter Set Manifold
open scoped Manifold ContDiff Topology

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {ξ : ∀ x : M, TangentSpace I x} {p : M}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The standard field of index zero is the radial field. -/
theorem standardField_zero_apply (v : EuclideanSpace ℝ (Fin n)) : standardField 0 v = v :=
  PiLp.ext fun i => by simp [standardField]

/-- A centred chart is differentiable in both directions. -/
theorem IsCentredChart.mdifferentiable (h : IsCentredChart I p φ) : φ.MDifferentiable I (𝓡 n) :=
  ⟨h.contMDiffOn.mdifferentiableOn (by simp), h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩

/-- In a linear chart of index zero the field is the radial field. -/
theorem IsLinearChart.mfderiv_apply_zero (h : IsLinearChart I ξ p 0 φ) {x : M} (hx : x ∈ φ.source) :
    mfderiv I (𝓡 n) φ x (ξ x) = φ x :=
  (h.mfderiv_apply x hx).trans (standardField_zero_apply (φ x))

/-- The inverse of a linear chart of index zero carries the radial field to the field. -/
theorem IsLinearChart.mfderiv_symm_apply_zero (h : IsLinearChart I ξ p 0 φ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ φ.target) :
    mfderiv (𝓡 n) I φ.symm v v = ξ (φ.symm v) := by
  have hd := h.mdifferentiable
  refine hd.mfderiv_injective (φ.map_target hv) ?_
  rw [h.mfderiv_apply_zero (φ.map_target hv)]
  have h₁ := hd.symm.symm_comp_deriv (x := v) hv
  exact (DFunLike.congr_fun h₁ v).trans (φ.right_inv hv).symm

/-- In a linear chart of index zero the curve `e^t v` is a trajectory. -/
theorem IsLinearChart.hasMFDerivAt_exp_smul (h : IsLinearChart I ξ p 0 φ)
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : Real.exp t • v ∈ φ.target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => φ.symm (Real.exp s • v)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ (φ.symm (Real.exp t • v)))) := by
  have h₁ : HasFDerivAt (fun s => Real.exp s • v)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Real.exp t • v)) t :=
    ((Real.hasDerivAt_exp t).smul_const v).hasFDerivAt
  have h₂ := ((h.mdifferentiable.symm.mdifferentiableAt ht).hasMFDerivAt).comp t h₁.hasMFDerivAt
  refine h₂.congr_mfderiv (ContinuousLinearMap.ext fun s : ℝ => ?_)
  rw [← h.mfderiv_symm_apply_zero ht]
  exact map_smul (mfderiv (𝓡 n) I φ.symm (Real.exp t • v)) s (Real.exp t • v)

/-- A linear change of the coordinates turns a linear chart of index zero into another one. -/
theorem IsLinearChart.transHomeomorph (h : IsLinearChart I ξ p 0 φ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsLinearChart I ξ p 0 (φ.transHomeomorph A.toHomeomorph) := by
  refine ⟨⟨?_, ?_, h.mem_source, ?_⟩, n.zero_le, fun x hx => ?_⟩
  · exact A.contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn
  · exact h.contMDiffOn_symm.comp A.symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy
  · exact (congrArg A h.apply_eq_zero).trans (map_zero A)
  · have h₁ : HasMFDerivAt I (𝓡 n) (A ∘ φ) x _ :=
      A.hasFDerivAt.hasMFDerivAt.comp x (h.mdifferentiable.mdifferentiableAt hx).hasMFDerivAt
    exact (DFunLike.congr_fun h₁.mfderiv (ξ x)).trans
      ((congrArg A (h.mfderiv_apply_zero hx)).trans (standardField_zero_apply (A (φ x))).symm)

/-- In a linear chart of index zero every trajectory is a curve `e^t v`, as long as it runs in the
domain of the chart. -/
theorem IsLinearChart.apply_eq_exp_smul (h : IsLinearChart I ξ p 0 φ) {γ : ℝ → M} {s : Set ℝ}
    (hs : Convex ℝ s) (hγ : IsMIntegralCurveOn γ ξ s) (hsrc : ∀ t ∈ s, γ t ∈ φ.source) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : φ (γ b) = Real.exp (b - a) • φ (γ a) := by
  have h₁ : ∀ t ∈ s, HasDerivWithinAt (fun t => Real.exp (-t) • φ (γ t)) 0 s t := fun t ht => by
    have h₂ := ((h.mdifferentiable.mdifferentiableAt (hsrc t ht)).hasMFDerivAt).comp_hasMFDerivWithinAt
      t (hγ t ht)
    obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n), L = (mfderiv I (𝓡 n) φ (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ (γ t))) := ⟨_, rfl⟩
    have h₃ : HasFDerivWithinAt (fun t => φ (γ t)) L s t :=
      hL ▸ hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h₂
    have h₄ : L 1 = φ (γ t) := by
      rw [hL, ← h.mfderiv_apply_zero (hsrc t ht)]
      exact congrArg (mfderiv I (𝓡 n) φ (γ t)) (one_smul ℝ (ξ (γ t)))
    have h₅ := h₃.hasDerivWithinAt
    rw [h₄] at h₅
    refine (((hasDerivAt_neg t).exp.hasDerivWithinAt).smul h₅).congr_deriv ?_
    simp
  have h₂ := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h₁ (by simp) ha hb
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h₂
  rw [sub_eq_add_neg, Real.exp_add, mul_smul, ← h₂, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul]

/-- If the image of a linear chart of index zero is star-shaped about the origin, then the points of its
domain lie in the unstable manifold of the centre. -/
theorem IsLinearChart.source_subset_unstableManifold (h : IsLinearChart I ξ p 0 φ)
    (ht : StarConvex ℝ 0 φ.target) : φ.source ⊆ unstableManifold ξ p := fun x hx => by
  have hmem : ∀ t ≤ 0, Real.exp t • φ x ∈ φ.target := fun t h0 =>
    ht.smul_mem (φ.map_source hx) (Real.exp_nonneg t) (Real.exp_le_one_iff.2 h0)
  refine ⟨fun t => φ.symm (Real.exp t • φ x), ?_, fun t h0 =>
    (h.hasMFDerivAt_exp_smul (hmem t h0)).hasMFDerivWithinAt, ?_⟩
  · simp [φ.left_inv hx]
  · have h₁ : Tendsto (fun t => Real.exp t • φ x) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.smul_const (φ x)
    have h₂ : φ.symm 0 = p := by rw [← h.apply_eq_zero, φ.left_inv h.mem_source]
    exact h₂ ▸ (φ.continuousAt_symm (h.apply_eq_zero ▸ φ.map_source h.mem_source)).tendsto.comp h₁

/-- If the image of a linear chart of index zero on a Hausdorff manifold is the whole space, then its
domain is the unstable manifold of the centre. -/
theorem IsLinearChart.source_eq_unstableManifold [T2Space M] (h : IsLinearChart I ξ p 0 φ)
    (ht : φ.target = univ) : φ.source = unstableManifold ξ p := by
  refine (h.source_subset_unstableManifold (ht ▸ starConvex_univ 0)).antisymm ?_
  rintro x ⟨γ, rfl, hγ, hp⟩
  obtain ⟨T, hT⟩ := eventually_atBot.1
    ((hp.eventually (φ.open_source.mem_nhds h.mem_source)).and (eventually_le_atBot 0))
  set δ : ℝ → M := fun t => φ.symm (Real.exp (t - T) • φ (γ T)) with hδ
  have hδs : ∀ t, δ t ∈ φ.source := fun t => φ.map_target (ht ▸ mem_univ _)
  have hδc : Continuous δ := by
    have h₁ : Continuous φ.symm := by
      rw [← continuousOn_univ, ← ht]
      exact φ.continuousOn_symm
    exact h₁.comp (by fun_prop)
  have hγc : ContinuousOn γ (Icc T 0) := fun t ht' =>
    (hγ t ht'.2).continuousWithinAt.mono fun s hs => hs.2
  have hmain : Icc T 0 ⊆ {t | γ t = δ t} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ fun t ht' => ?_
    · rw [inter_comm]
      exact (hγc.prodMk hδc.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_diagonal
    · simp [hδ, φ.left_inv (hT T le_rfl).1]
    · have h₁ : ContinuousAt γ t := ((hγ t ht'.2.2.le).continuousWithinAt).continuousAt
        (Iic_mem_nhds ht'.2.2)
      have h₂ : ∀ᶠ s in 𝓝 t, γ s ∈ φ.source := h₁.eventually_mem
        (φ.open_source.mem_nhds ((ht'.1 : γ t = δ t) ▸ hδs t))
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h₂.and (Iio_mem_nhds ht'.2.2))
      refine mem_of_superset (Ioo_mem_nhdsGT (show t < t + ε by linarith)) fun s hs => ?_
      have h₃ : ∀ r ∈ Ico t (t + ε), r ∈ Metric.ball t ε := fun r hr => by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [hr.1], hr.2⟩
      have h₄ := h.apply_eq_exp_smul (convex_Ico t (t + ε))
        (hγ.mono fun r hr => (hb r (h₃ r hr)).2.le) (fun r hr => (hb r (h₃ r hr)).1)
        (left_mem_Ico.2 (by linarith)) (Ioo_subset_Ico_self hs)
      have h₅ : φ (γ t) = Real.exp (t - T) • φ (γ T) := by
        rw [(ht'.1 : γ t = δ t)]
        exact φ.right_inv (ht ▸ mem_univ _)
      change γ s = φ.symm (Real.exp (s - T) • φ (γ T))
      rw [← φ.left_inv (hb s (h₃ s (Ioo_subset_Ico_self hs))).1, h₄, h₅, smul_smul, ← Real.exp_add,
        sub_add_sub_cancel]
  exact (hmain ⟨(hT T le_rfl).2, le_rfl⟩ : γ 0 = δ 0) ▸ hδs 0

/-- The identity is a linear chart of the radial field. -/
theorem isLinearChart_refl {n : ℕ} :
    IsLinearChart (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) => v) 0 0 (.refl _) :=
  ⟨⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl⟩, n.zero_le, fun v _ =>
    (DFunLike.congr_fun (mfderiv_id (I := 𝓡 n)) v).trans (standardField_zero_apply v).symm⟩

/-- The contraction of `ℝⁿ` to the unit ball is a linear chart of the field `(1 + |v|²) v`, whose
trajectories reach infinity in finite time. -/
theorem isLinearChart_univUnitBall {n : ℕ} :
    IsLinearChart (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) => (1 + ‖v‖ ^ 2) • v) 0 0
      OpenPartialHomeomorph.univUnitBall := by
  refine ⟨⟨OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn,
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn, mem_univ _,
    OpenPartialHomeomorph.univUnitBall_apply_zero⟩, n.zero_le, fun v _ => ?_⟩
  have hr : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have h₁ : HasDerivAt (fun s : ℝ => (√(1 + (s * ‖v‖) ^ 2))⁻¹ * s) ((√(1 + ‖v‖ ^ 2))⁻¹ / (1 + ‖v‖ ^ 2))
      1 := by
    have h₂ : HasDerivAt (fun s : ℝ => 1 + (s * ‖v‖) ^ 2) (2 * ‖v‖ ^ 2) 1 := by
      have := (((hasDerivAt_id (1 : ℝ)).mul_const ‖v‖).pow 2).const_add 1
      refine this.congr_deriv ?_
      simp
      ring
    have h₃ := ((h₂.sqrt (by simpa using hr.ne')).inv
      (by simpa using (Real.sqrt_pos.2 hr).ne')).mul (hasDerivAt_id (1 : ℝ))
    refine h₃.congr_deriv ?_
    have h₄ := Real.sq_sqrt hr.le
    have h₅ := Real.sqrt_pos.2 hr
    simp only [one_mul, id, mul_one, Pi.inv_apply]
    rw [h₄]
    field_simp
    ring
  have h₂ : HasFDerivAt (OpenPartialHomeomorph.univUnitBall : EuclideanSpace ℝ (Fin n) → _)
      (fderiv ℝ OpenPartialHomeomorph.univUnitBall v) v :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable one_ne_zero v |>.hasFDerivAt
  have h₃ : fderiv ℝ OpenPartialHomeomorph.univUnitBall v v =
      ((√(1 + ‖v‖ ^ 2))⁻¹ / (1 + ‖v‖ ^ 2)) • v := by
    have h₄ := h₂.comp_hasDerivAt_of_eq 1 ((hasDerivAt_id (1 : ℝ)).smul_const v) (one_smul ℝ v).symm
    rw [one_smul] at h₄
    refine h₄.unique ((h₁.smul_const v).congr_of_eventuallyEq (.of_forall fun s => ?_))
    simp [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, mul_smul, mul_pow]
  rw [mfderiv_eq_fderiv, standardField_zero_apply]
  refine (map_smul (fderiv ℝ OpenPartialHomeomorph.univUnitBall v) (1 + ‖v‖ ^ 2) v).trans ?_
  rw [h₃, smul_smul, OpenPartialHomeomorph.univUnitBall_apply, mul_div_cancel₀ _ hr.ne']

end Published2.Morse
