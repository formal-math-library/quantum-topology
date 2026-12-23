/-
Flat charts at the tetrahedral points of a foam.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldCone.Models
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Lifts
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamBifold
import Canon.Lemmas.FurtherProofs.ConicalBifolds.RadialCoordinates

/-!
# Flat charts at tetrahedral points

Near a tetrahedral point the Riemannian bifold of a foam is the quotient of a ball in flat
four-space by the even sign changes.  In each of its charts over the point there are positive flat
coordinates which commute with the even sign changes.

## Main result

* `FoamBifolds.IsFlatConeAt.exists_flatChart`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace FoamBifolds

section Signs

private theorem signAct_zero (s : Fin 4 → ℤˣ) : signAct s (0 : Coord 4) = 0 := by
  ext k
  simp [signAct]

private theorem tendsto_signAct (s : Fin 4 → ℤˣ) : Tendsto (signAct s) (𝓝 0) (𝓝 0) :=
  (continuous_signAct s).tendsto' 0 0 (signAct_zero s)

private theorem norm_signAct (s : Fin 4 → ℤˣ) (x : Coord 4) : ‖signAct s x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, signAct]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]

/-- Even sign changes tell two axes apart. -/
private theorem exists_sign : ∀ k l : Fin 4, k ≠ l →
    ∃ t : Fin 4 → ℤˣ, ∏ m, t m = 1 ∧ t k = -1 ∧ t l = 1 := by
  decide

/-- The diagonal matrix of a sign change. -/
private abbrev signMatrix (s : Fin 4 → ℤˣ) : Matrix (Fin 4) (Fin 4) ℝ :=
  .diagonal fun k => ((s k : ℤ) : ℝ)

open Matrix in
/-- A matrix which permutes the even sign changes is diagonal and positive up to an isometry. -/
private theorem exists_orthogonal {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : J.det ≠ 0)
    (h : ∀ t ∈ signGroup (Finset.univ : Finset (Fin 4)), ∃ s, J * signMatrix s = signMatrix t * J) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * M = 1 ∧ 0 < (J * M).det ∧
      ∀ s t, J * signMatrix s = signMatrix t * J → M * signMatrix t = signMatrix s * M := by
  have h1 {k l : Fin 4} (hkl : k ≠ l) (m : Fin 4) : J k m * J l m = 0 := by
    obtain ⟨t, ht, hk, hl⟩ := exists_sign k l hkl
    obtain ⟨s, hs⟩ := h t ⟨fun l hl => absurd (Finset.mem_univ l) hl, ht⟩
    have h2 := congrFun (congrFun hs k) m
    have h3 := congrFun (congrFun hs l) m
    simp only [mul_diagonal, diagonal_mul, hk, hl] at h2 h3
    push_cast at h2 h3
    linear_combination (1 / 2) * (J l m * h2 - J k m * h3)
  let d (k : Fin 4) : ℝ := ∑ m, J k m ^ 2
  have h2 : J * Jᵀ = diagonal d := by
    ext k l
    obtain rfl | hkl := eq_or_ne k l
    · simp [mul_apply, d, sq]
    · simp [mul_apply, hkl, h1 hkl]
  have h3 (k : Fin 4) : 0 < d k := by
    refine (Finset.sum_nonneg fun m _ => sq_nonneg _).lt_of_ne fun h => hJ ?_
    refine det_eq_zero_of_row_eq_zero k fun m => ?_
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg _).1 h.symm m
  refine ⟨Jᵀ * diagonal fun k => (√(d k))⁻¹, ?_, ?_, fun s t e => ?_⟩
  · rw [transpose_mul, transpose_transpose, diagonal_transpose, mul_assoc, ← mul_assoc J, h2,
      diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    have h4 := Real.mul_self_sqrt (h3 k).le
    have h5 := (Real.sqrt_pos.2 (h3 k)).ne'
    field_simp
    linarith
  · rw [← mul_assoc, h2, diagonal_mul_diagonal, det_diagonal]
    exact Finset.prod_pos fun k _ => mul_pos (h3 k) (inv_pos.2 (Real.sqrt_pos.2 (h3 k)))
  · have h4 := congrArg transpose e
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at h4
    rw [← mul_assoc, h4, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]

/-- Orthogonal matrices as changes of coordinates. -/
private theorem exists_isometry {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ * M = 1) :
    ∃ L : Coord 4 ≃L[ℝ] Coord 4, (∀ x, jacobian L x = M) ∧ ∀ s t,
      M * signMatrix t = signMatrix s * M → ∀ x, L (signAct t x) = signAct s (L x) := by
  refine ⟨.equivOfInverse (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ)
    (fun x => ?_) (fun x => ?_), fun x => ?_, fun s t h x => ?_⟩
  · exact WithLp.ofLp_injective 2 (by simp [Matrix.ofLp_toEuclideanCLM, hM])
  · exact WithLp.ofLp_injective 2 (by simp [Matrix.ofLp_toEuclideanCLM, mul_eq_one_comm.1 hM])
  · ext a b
    rw [jacobian, ContinuousLinearEquiv.fderiv]
    simp [Matrix.ofLp_toEuclideanCLM]
  · have h1 (s : Fin 4 → ℤˣ) (x : Coord 4) : (signAct s x).ofLp = signMatrix s *ᵥ x.ofLp := by
      ext k
      simp [signAct, Matrix.mulVec_diagonal]
    exact WithLp.ofLp_injective 2 (by simp [Matrix.ofLp_toEuclideanCLM, h1, h])

end Signs

section LocalDiffeomorphism

variable {φ : Coord 4 → Coord 4} (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ φ 0)

include hφ

/-- Local diffeomorphisms are diffeomorphisms of small balls. -/
private theorem exists_ball {P : Coord 4 → Prop} (hP : ∀ᶠ x in 𝓝 0, P x) :
    ∃ (Φ : OpenPartialHomeomorph (Coord 4) (Coord 4)) (r : ℝ), 0 < r ∧ Φ.source = Metric.ball 0 r ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
        ∀ x ∈ Φ.source, Φ =ᶠ[𝓝 x] φ ∧ P x := by
  obtain ⟨Φ, h0, hΦ⟩ := hφ
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((Φ.open_source.eventually_mem h0).and hP)
  have h2 : Φ.source ∩ Metric.ball 0 r = Metric.ball 0 r := inter_eq_right.2 fun x hx => (h1 x hx).1
  refine ⟨Φ.toOpenPartialHomeomorph.restrOpen _ (Metric.isOpen_ball (x := 0) (ε := r)), r, hr, h2,
    Φ.contMDiffOn_toFun.contDiffOn.mono inter_subset_left,
    Φ.contMDiffOn_invFun.contDiffOn.mono inter_subset_left, fun x hx => ⟨?_, (h1 x hx.2).2⟩⟩
  exact (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx.1)).symm

/-- The derivative takes sign changes to sign changes if the map does. -/
private theorem jacobian_mul_signMatrix {s t : Fin 4 → ℤˣ}
    (h : ∀ᶠ x in 𝓝 0, φ (signAct s x) = signAct t (φ x)) :
    jacobian φ 0 * signMatrix s = signMatrix t * jacobian φ 0 := by
  have hd : DifferentiableAt ℝ φ 0 := hφ.contMDiffAt.contDiffAt.differentiableAt (by simp)
  have hc (s : Fin 4 → ℤˣ) (x : Coord 4) : DifferentiableAt ℝ (signAct s) x :=
    (contDiff_signAct s).differentiable (by simp) x
  have h1 := jacobian_comp (φ := φ) (ψ := signAct s) (x := 0) (by rwa [signAct_zero]) (hc s 0)
  have h2 : φ ∘ signAct s =ᶠ[𝓝 0] signAct t ∘ φ := h
  rw [signAct_zero, jacobian_signAct] at h1
  rw [← h1, signMatrix, ← jacobian_signAct t (φ 0), ← jacobian_comp (hc t _) hd, jacobian,
    h2.fderiv_eq, jacobian]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 4 I M S} {i : A.Index} (hi : φ 0 ∈ A.domain i)

include hi

/-- A sign change which keeps the points below belongs to the chart. -/
private theorem exists_comp_signAct {s : Fin 4 → ℤˣ}
    (hs : ∀ᶠ x in 𝓝 0, A.chart i (φ (signAct s x)) = A.chart i (φ x)) :
    ∃ t ∈ signGroup (A.axes i), ∀ᶠ x in 𝓝 0, φ (signAct s x) = signAct t (φ x) := by
  obtain ⟨k, hk, hk'⟩ := exists_inverse_of_isLocalDiffeomorphAt hφ
  have h1 : Tendsto φ (𝓝 0) (𝓝 (φ 0)) := hk.self_of_nhds.1.continuousAt
  have h2 : Tendsto k (𝓝 (φ 0)) (𝓝 0) := by
    simpa only [ContinuousAt, hk.self_of_nhds.2.2.1] using hk.self_of_nhds.2.1.continuousAt
  have h3 := (tendsto_signAct s).comp h2
  have h4 : ∀ᶠ y in 𝓝 (φ 0), y ∈ A.domain i ∧ φ (signAct s (k y)) ∈ A.domain i ∧
      ContDiffAt ℝ ∞ (fun y => φ (signAct s (k y))) y ∧
        A.chart i (φ (signAct s (k y))) = A.chart i y := by
    have h5 := (A.isOpen_domain i).mem_nhds hi
    filter_upwards [h5, (h1.comp h3).eventually h5, hk', h2.eventually hk, h3.eventually hk,
      h2.eventually hs] with y h6 h7 h8 h9 h10 h11
    rw [h8] at h9 h11
    exact ⟨h6, h7, h10.1.comp y ((contDiff_signAct s).contDiffAt.comp y h9.2.1), h11⟩
  obtain ⟨U, hU, hUo, h0U⟩ := _root_.eventually_nhds_iff.1 h4
  obtain ⟨t, ht, e⟩ := (BifoldAtlas.IsLift.refl (A := A) i).exists_eventuallyEq_signAct
    (φ := fun y => φ (signAct s (k y))) ⟨hUo, fun y hy => (hU y hy).1, fun y hy => (hU y hy).2.1,
      fun y hy => (hU y hy).2.2.1.contDiffWithinAt, fun y hy => (hU y hy).2.2.2⟩ hi h0U
  refine ⟨t, ht, ?_⟩
  filter_upwards [h1.eventually e, hk] with x h5 h6
  rwa [h6.2.2.1] at h5

variable (hs : ∀ s ∈ signGroup (Finset.univ : Finset (Fin 4)),
  ∀ᶠ x in 𝓝 0, A.chart i (φ (signAct s x)) = A.chart i (φ x))

include hs

/-- All even sign changes belong to the chart, and come from sign changes. -/
private theorem exists_signAct_comp {t : Fin 4 → ℤˣ} (ht : t ∈ signGroup Finset.univ) :
    t ∈ signGroup (A.axes i) ∧ ∃ s, ∀ᶠ x in 𝓝 0, φ (signAct s x) = signAct t (φ x) := by
  choose α hα e using fun s : signGroup (Finset.univ : Finset (Fin 4)) =>
    exists_comp_signAct hφ hi (hs s s.2)
  let β (s : signGroup (Finset.univ : Finset (Fin 4))) : signGroup (Finset.univ : Finset (Fin 4)) :=
    ⟨α s, fun k hk => absurd (Finset.mem_univ k) hk, (hα s).2⟩
  have h1 : Function.Injective β := fun s s' h => by
    obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hφ
    have h1 : ∀ᶠ x in 𝓝 (0 : Coord 4), signAct s x = signAct s' x := by
      filter_upwards [e s, e s', (tendsto_signAct s).eventually hk,
        (tendsto_signAct s').eventually hk] with x h2 h3 h4 h5
      rw [← h4.2.2.1, ← h5.2.2.1, h2, h3, show α s = α s' from congrArg Subtype.val h]
    obtain ⟨U, hU, hUo, h0U⟩ := _root_.eventually_nhds_iff.1 h1
    obtain ⟨x, hx, h0⟩ := BifoldCone.exists_forall_ne_zero hUo h0U
    refine Subtype.ext (funext fun k => Units.ext (Int.cast_injective (α := ℝ) ?_))
    simpa [signAct, h0 k] using congrArg (fun y : Coord 4 => y k) (hU x hx)
  obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.1 h1 ⟨t, ht⟩
  have h2 : α s = t := congrArg Subtype.val hs
  exact ⟨h2 ▸ hα s, s, h2 ▸ e s⟩

/-- The chart is centred, and all its axes are singular. -/
private theorem apex_eq_zero : φ 0 = 0 ∧ A.axes i = Finset.univ := by
  have h1 (k : Fin 4) : φ 0 k = 0 ∧ k ∈ A.axes i := by
    obtain ⟨t, ht, hk, -⟩ := exists_sign k (k + 1) (by simp)
    obtain ⟨h1, s, h2⟩ := exists_signAct_comp hφ hi hs
      (t := t) ⟨fun l hl => absurd (Finset.mem_univ l) hl, ht⟩
    refine ⟨?_, not_not.1 fun h3 => by simpa [hk] using h1.1 k h3⟩
    have h3 : φ 0 k = signAct t (φ 0) k := by rw [← h2.self_of_nhds, signAct_zero]
    exact self_eq_neg.1 (by simpa [signAct, hk] using h3)
  exact ⟨PiLp.ext fun k => (h1 k).1, Finset.eq_univ_of_forall fun k => (h1 k).2⟩

end LocalDiffeomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 4 I M S} {g : BifoldMetric A} {p : M}

/-- **Flat charts.**  Each chart of a Riemannian bifold over a point where the bifold is a flat cone
is centred there, and all its axes are singular.  Near its centre there are positive flat
coordinates which commute with the even sign changes. -/
theorem IsFlatConeAt.exists_flatChart (h : IsFlatConeAt g p) {i : A.Index}
    {z : Coord 4} (hz : z ∈ A.domain i) (hzp : A.chart i z = p) :
    z = 0 ∧ A.axes i = Finset.univ ∧ ∃ (φ : OpenPartialHomeomorph (Coord 4) (Coord 4)) (r : ℝ),
      0 < r ∧ φ.source = Metric.ball 0 r ∧ φ.target ⊆ A.domain i ∧ φ 0 = 0 ∧
        ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
          (∀ x ∈ φ.source, 0 < (jacobian φ x).det ∧
            (jacobian φ x)ᵀ * g.gram i (φ x) * jacobian φ x = 1) ∧
              ∀ s ∈ signGroup (Finset.univ : Finset (Fin 4)), ∀ x ∈ φ.source,
                φ (signAct s x) = signAct s (φ x) := by
  obtain ⟨ψ, rfl, hi⟩ := h
  obtain ⟨φ, rfl, hφ, hφi⟩ := hi.exists_lift (mem_univ 0) TetrahedralCone.chart_zero hz hzp
  have hs (s : Fin 4 → ℤˣ) (hs : s ∈ signGroup Finset.univ) :
      ∀ᶠ x in 𝓝 0, A.chart i (φ (signAct s x)) = A.chart i (φ x) := by
    filter_upwards [hφi, (tendsto_signAct s).eventually hφi] with x h1 h2
    rw [h1.1, h2.1, (TetrahedralCone.atlas.chart_eq_iff () x trivial _ trivial).2 ⟨s, hs, rfl⟩]
  obtain ⟨h0, hA⟩ := apex_eq_zero hφ hz hs
  refine ⟨h0, hA, ?_⟩
  -- an isometry of the flat coordinates
  have h1 : (jacobian φ 0).det ≠ 0 := fun h => by
    simpa [h] using congrArg Matrix.det (hφi.self_of_nhds.2.trans rfl :
      _ = (1 : Matrix (Fin 4) (Fin 4) ℝ))
  obtain ⟨N, hN, hdet, hNs⟩ := exists_orthogonal h1 fun t ht =>
    (exists_signAct_comp hφ hz hs ht).2.imp fun s h => jacobian_mul_signMatrix hφ h
  obtain ⟨L, hL, hLs⟩ := exists_isometry hN
  have hL0 : Tendsto L (𝓝 0) (𝓝 0) := L.continuous.tendsto' _ _ (map_zero L)
  have hφL : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ (φ ∘ L) 0 :=
    (L.toDiffeomorph.isLocalDiffeomorph 0).comp (g := φ) _ _ (by simpa using hφ)
  have h2 : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ φ x ∧ 0 < (jacobian φ x * N).det := by
    obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hφ
    have h2 : ContinuousAt (jacobian φ) 0 := continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.continuousAt.comp
        ((hk.self_of_nhds.1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
    exact (hk.mono fun x hx => hx.1.differentiableAt (by simp)).and
      (((continuous_id.matrix_mul continuous_const).matrix_det.continuousAt.comp h2).eventually
        (lt_mem_nhds hdet))
  have h3 : ∀ᶠ x in 𝓝 0, ∀ t ∈ signGroup (Finset.univ : Finset (Fin 4)),
      φ (L (signAct t x)) = signAct t (φ (L x)) := by
    refine eventually_all.2 fun t => eventually_imp_distrib_left.2 fun ht => ?_
    obtain ⟨-, s, hs⟩ := exists_signAct_comp hφ hz hs ht
    filter_upwards [hL0.eventually hs] with x hx
    rw [hLs s t (hNs s t (jacobian_mul_signMatrix hφ hs)), hx]
  have h4 : ∀ᶠ x in 𝓝 0, (φ (L x) ∈ A.domain i ∧ 0 < (jacobian (φ ∘ L) x).det ∧
      (jacobian (φ ∘ L) x)ᵀ * g.gram i (φ (L x)) * jacobian (φ ∘ L) x = 1) ∧
        ∀ s ∈ signGroup (Finset.univ : Finset (Fin 4)),
          φ (L (signAct s x)) = signAct s (φ (L x)) := by
    filter_upwards [hL0.eventually h2, hL0.eventually hφi, h3, hL0.eventually
      (hφ.contMDiffAt.continuousAt.eventually ((A.isOpen_domain i).mem_nhds hz))]
      with x ⟨h4, h5⟩ h6 h8 h9
    refine ⟨⟨h9, ?_⟩, h8⟩
    rw [jacobian_comp h4 L.differentiableAt, hL]
    have h10 := congrArg (fun G => Nᵀ * G * N) (h6.2.trans (rfl : _ = (1 : Matrix _ _ ℝ)))
    exact ⟨h5, by simpa only [Matrix.transpose_mul, mul_assoc, mul_one, one_mul, hN] using h10⟩
  obtain ⟨Φ, r, hr, hΦ, h5, h6, h7⟩ := exists_ball hφL h4
  refine ⟨Φ, r, hr, hΦ, fun y hy => ?_, ?_, h5, h6, fun x hx => ?_, fun s hs x hx => ?_⟩
  · rw [← Φ.right_inv hy, (h7 _ (Φ.map_target hy)).1.self_of_nhds]
    exact (h7 _ (Φ.map_target hy)).2.1.1
  · rw [(h7 0 (hΦ ▸ Metric.mem_ball_self hr)).1.self_of_nhds, Function.comp_apply, map_zero, h0]
  · obtain ⟨h8, ⟨-, h9⟩, -⟩ := h7 x hx
    rwa [jacobian, h8.fderiv_eq, h8.self_of_nhds]
  · have h8 : signAct s x ∈ Φ.source := by
      rw [hΦ] at hx ⊢
      simpa [norm_signAct] using hx
    rw [(h7 x hx).1.self_of_nhds, (h7 _ h8).1.self_of_nhds]
    exact (h7 x hx).2.2 s hs

end FoamBifolds
