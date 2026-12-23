import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Analysis.FlatPrimitive
import Canon.Lemmas.Gauge.WilsonLoop
import Canon.Lemmas.Links2.Proofs.Gauge.FlatConnection
import Canon.Other.Proofs.Manifold.Torsion.FlatConnection

/-!
# Parallel transport of flat connections

The proofs define the parallel transport of a flat connection `d + A` along a continuous path by
gauges of `A` near the points of the path (`Canon.IsParallelTransport`).  Officially the holonomy
along a smooth path is the solution of a differential equation
(`Gauge.Connection.HasHolonomyAlong`).  Along every smooth path the parallel transport is the
inverse of the holonomy.

## Main results

* `Published2.Links.ParallelTransport.exists_isLocalGauge`: a flat connection has a gauge near every
  point.
* `Published2.Links.ParallelTransport.isParallelTransport_iff`: transport and holonomy.
-/

open Set Filter Canon
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.ParallelTransport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {A : MatrixOneForm I M n} {U : Set M} {h : M → Matrix (Fin n) (Fin n) ℂ}

/-- A map to matrices is differentiable when its entries are. -/
theorem hasDerivWithinAt_of_entries {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' : Matrix (Fin n) (Fin n) ℂ} {s : Set ℝ} {t : ℝ}
    (hf : ∀ i j, HasDerivWithinAt (fun r => f r i j) (f' i j) s t) : HasDerivWithinAt f f' s t := by
  have h1 : HasDerivWithinAt (fun s => (f s : Fin n → Fin n → ℂ)) (f' : Fin n → Fin n → ℂ) s t :=
    hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => hf i j
  exact h1

/-- The derivative of a gauge along a smooth path. -/
theorem hasDerivWithinAt_gauge (hh : IsLocalGauge A U h) {Γ : ℝ → M} {t : ℝ}
    (hΓ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t) (ht : Γ t ∈ U) :
    HasDerivWithinAt (fun s => h (Γ s))
      (h (Γ t) * A (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ))) (Icc 0 1) t := by
  refine hasDerivWithinAt_of_entries fun i j => ?_
  have h1 := Gauge.hasDerivWithinAt_comp_path (u := fun y => h y i j)
    (((hh.2.2.1 i j).contMDiffAt (hh.1.mem_nhds ht)).mdifferentiableAt (by simp)) hΓ
  exact h1.congr_deriv (hh.2.2.2 _ ht _ i j)

/-- Let `k` solve the equation `k' = k A (Γ')` of the holonomy.  Then `k h⁻¹` is constant near every
moment at which the path is in the domain of the gauge `h`. -/
theorem eventually_mul_inv_eq (hh : IsLocalGauge A U h) {Γ : ℝ → M}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc 0 1)) {k : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt k
      (k t * A (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ))) (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htU : Γ t ∈ U) :
    ∀ᶠ s in 𝓝[Icc 0 1] t, k s * (h (Γ s))⁻¹ = k t * (h (Γ t))⁻¹ := by
  have hΓd := fun s (hs : s ∈ Icc (0 : ℝ) 1) => (hΓ s hs).mdifferentiableWithinAt (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hΓ t ht).continuousWithinAt (hh.1.mem_nhds htU))
  have hd : ∀ s ∈ Metric.ball t ε ∩ Icc 0 1,
      HasDerivWithinAt (fun r => k r * (h (Γ r))⁻¹) 0 (Metric.ball t ε ∩ Icc 0 1) s := by
    intro s hs
    obtain ⟨x, hx⟩ := hh.2.1 _ (hball hs)
    have h1 := (hasFDerivAt_ringInverse (𝕜 := ℝ) x).comp_hasDerivWithinAt_of_eq s
      (hasDerivWithinAt_gauge hh (hΓd s hs.2) (hball hs)) hx
    have h2 := (hk s hs.2).mul h1
    rw [show (k * (Ring.inverse ∘ fun r => h (Γ r))) = fun r => k r * (h (Γ r))⁻¹ from
      funext fun r => by rw [Matrix.nonsing_inv_eq_ringInverse]; rfl] at h2
    refine (h2.congr_deriv ?_).mono inter_subset_right
    simp [← hx, mul_assoc]
  filter_upwards [inter_mem_nhdsWithin (Icc 0 1) (Metric.ball_mem_nhds t hε)] with s hs
  have h3 := ((convex_ball t ε).inter (convex_Icc 0 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hd (fun _ _ => by simp) ⟨Metric.mem_ball_self hε, ht⟩ hs.symm
  simpa [sub_eq_zero] using h3

variable [IsManifold I ∞ M] {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {B : Gauge.Connection I M G}

/-- **Parallel transport and holonomy.**  Let the connection `d + A` have a gauge near every point.
Along a smooth path the transport of the proofs is `P` exactly when the official holonomy is the
inverse of `P`. -/
theorem isParallelTransport_iff_of_isLocalGauge (hB : ∀ x v, B x ![v] = A x v)
    (hA : ∀ x, ∃ U h, IsLocalGauge A U h ∧ x ∈ U) {a b : M} (γ : Path a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) (P : Matrix (Fin n) (Fin n) ℂ) :
    IsParallelTransport A γ P ↔ B.HasHolonomyAlong γ.extend P⁻¹ := by
  simp only [Gauge.Connection.HasHolonomyAlong, hB]
  have hinv : ∀ {U : Set M} {h : M → Matrix (Fin n) (Fin n) ℂ}, IsLocalGauge A U h → ∀ x ∈ U,
      (h x)⁻¹⁻¹ = h x := fun hh x hx =>
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hh.2.1 x hx))
  have hU : ∀ {U : Set M} {h : M → Matrix (Fin n) (Fin n) ℂ}, IsLocalGauge A U h →
      ∀ t : unitInterval, γ t ∈ U → ∀ᶠ s in 𝓝 t, γ s ∈ U := fun hh t ht =>
    γ.continuous.continuousAt.eventually (hh.1.mem_nhds ht)
  have hloc : ∀ {k : ℝ → Matrix (Fin n) (Fin n) ℂ}, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt k (k t *
      A (γ.extend t) (mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) t (1 : ℝ))) (Icc 0 1) t) →
      ∀ {U : Set M} {h : M → Matrix (Fin n) (Fin n) ℂ}, IsLocalGauge A U h →
      ∀ t : unitInterval, γ t ∈ U →
        ∀ᶠ s : unitInterval in 𝓝 t, k s * (h (γ s))⁻¹ = k t * (h (γ t))⁻¹ := by
    intro k hk U h hh t ht
    have h1 := eventually_mul_inv_eq hh hγ hk t.2 (by simpa using ht)
    rw [← map_nhds_subtype_val, eventually_map] at h1
    simpa using h1
  constructor
  · rintro ⟨u, hu0, hu1, hu⟩
    refine ⟨hγ, fun s => (u (projIcc 0 1 zero_le_one s))⁻¹, by simp [hu0], fun t ht => ?_,
      fun k hk0 hk t ht => ?_, by simp [hu1]⟩
    · obtain ⟨U, h, hh, htU, hev⟩ := hu (projIcc 0 1 zero_le_one t)
      have hev' : ∀ᶠ s in 𝓝 t, (u (projIcc 0 1 zero_le_one s))⁻¹ =
          (h (γ.extend t) * u (projIcc 0 1 zero_le_one t))⁻¹ * h (γ.extend s) := by
        filter_upwards [continuous_projIcc.continuousAt.eventually hev,
          continuous_projIcc.continuousAt.eventually (hU hh _ htU)] with s hs hsU
        have h1 : h (γ.extend t) * u (projIcc 0 1 zero_le_one t) =
          h (γ.extend s) * u (projIcc 0 1 zero_le_one s) := hs.symm
        rw [h1, Matrix.mul_inv_rev, mul_assoc, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).1 (hh.2.1 (γ.extend s) hsU)), mul_one]
      have hd := (hasDerivWithinAt_gauge hh ((hγ t ht).mdifferentiableWithinAt (by simp))
        htU).const_mul (h (γ.extend t) * u (projIcc 0 1 zero_le_one t))⁻¹
      refine (hd.congr_of_eventuallyEq (nhdsWithin_le_nhds hev') hev'.self_of_nhds).congr_deriv ?_
      rw [← mul_assoc, ← hev'.self_of_nhds]
    · have hc : IsLocallyConstant fun s : unitInterval => k s * u s := by
        refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
        obtain ⟨U, h, hh, hsU, hev⟩ := hu s₀
        have key : ∀ s, γ s ∈ U → k s * u s = k s * (h (γ s))⁻¹ * (h (γ s) * u s) := fun s hs => by
          rw [mul_assoc, ← mul_assoc _ (h _), Matrix.nonsing_inv_mul _
            ((Matrix.isUnit_iff_isUnit_det _).1 (hh.2.1 _ hs)), one_mul]
        filter_upwards [hev, hloc hk hh s₀ hsU, hU hh _ hsU] with s h1 h2 h3
        rw [key s h3, key s₀ hsU, h1, h2]
      have h1 := hc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ 0
      refine (Matrix.inv_eq_left_inv ?_).symm
      rw [projIcc_of_mem _ ht]
      simpa [hk0, hu0] using h1
  · rintro ⟨-, k, hk0, hk, -, hP⟩
    have hunit : IsUnit (k 1) := by
      have hc : IsLocallyConstant fun t : unitInterval => IsUnit (k t).det := by
        refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
        obtain ⟨U, h, hh, ht⟩ := hA (γ t)
        filter_upwards [hloc hk hh t ht, hU hh t ht] with s hs hsU
        have h1 := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => IsUnit X.det) hs
        have h2 : ∀ x ∈ U, IsUnit (h x)⁻¹.det := fun x hx =>
          (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_nonsing_inv_iff.2 (hh.2.1 x hx))
        simpa only [Matrix.det_mul, IsUnit.mul_iff, h2 _ hsU, h2 _ ht, and_true] using h1
      have h1 := hc.apply_eq_of_preconnectedSpace 1 0
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [hk0] using h1
    refine ⟨fun t => (k t)⁻¹, by simp [hk0], ?_, fun t => ?_⟩
    · rw [← hP, Matrix.isUnit_nonsing_inv_iff, Matrix.isUnit_iff_isUnit_det] at hunit
      simp [← hP, Matrix.nonsing_inv_nonsing_inv _ hunit]
    · obtain ⟨U, h, hh, ht⟩ := hA (γ t)
      refine ⟨U, h, hh, ht, ?_⟩
      filter_upwards [hloc hk hh t ht, hU hh t ht] with s hs hsU
      have h1 := congrArg (·⁻¹) hs
      simp only [Matrix.mul_inv_rev, hinv hh _ hsU, hinv hh _ ht] at h1
      exact h1

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

open FlatConnection in
/-- A flat connection on a manifold without boundary has a gauge near every point. -/
theorem exists_isLocalGauge (hA : IsFlatConnection A) (x₀ : M) :
    ∃ U h, IsLocalGauge A U h ∧ x₀ ∈ U := by
  set φ := extChartAt I x₀
  have hopen : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless x₀
  let a : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun z =>
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
      (F := Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)).symm (Manifold.formInChartB I x₀ (toForm A) z)
  have hav : ∀ z ∈ φ.target, ∀ v, a z v = A.pullback φ.symm z v := fun z hz v =>
    formInChartB_toForm A x₀ hz fun _ => v
  have ha : ContDiffOn ℝ ∞ a φ.target :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
      (F := Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)).symm.contDiff.comp_contDiffOn
        ((isSmooth_iff A).1 hA.1 x₀)
  have hflat : ∀ z ∈ φ.target, ∀ u v,
      fderiv ℝ a z u v - fderiv ℝ a z v u + (a z u * a z v - a z v * a z u) = 0 := by
    intro z hz u v
    have hd : DifferentiableAt ℝ a z :=
      (ha.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
    have key : ∀ p q : E, directionalDerivative (A.pullback φ.symm) z p q = fderiv ℝ a z p q := by
      intro p q
      ext i j
      let L : (E →L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℂ :=
        (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).comp
          (ContinuousLinearMap.apply ℝ _ q)
      have he : (fun w => A.pullback φ.symm w q i j) =ᶠ[𝓝 z] fun w => L (a w) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) (hav w hw q).symm
      refine (DFunLike.congr_fun he.fderiv_eq p).trans ?_
      exact DFunLike.congr_fun (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv p
    have h1 := hA.2 x₀ z hz u v
    rw [curvature, key, key, ← hav z hz, ← hav z hz] at h1
    exact h1
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hopen _ (mem_extChartAt_target x₀)
  obtain ⟨g, hg, hg1, hgd⟩ := FlatPrimitive.exists_primitive (half_lt_self hR) (ha.mono hball)
    fun z hz => hflat z (hball hz)
  set W : Set E := Metric.ball (φ x₀) (R / 2) ∩ g ⁻¹' {y | IsUnit y}
  have hW : IsOpen W := Metric.isOpen_ball.inter (Units.isOpen.preimage hg.continuous)
  let ent : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := fun i j =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  refine ⟨φ.source ∩ φ ⁻¹' W, fun x => g (φ x), ⟨(continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) hW, fun x hx => hx.2.2, fun i j x hx => ?_, fun x hx v i j => ?_⟩,
    mem_extChartAt_source x₀, Metric.mem_ball_self (half_pos hR), ?_⟩
  · have hx' : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    exact (((ent i j).contDiff.comp hg).contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := I) hx')).contMDiffWithinAt
  · have hx' : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    have hm : HasMFDerivAt I 𝓘(ℝ, E) φ x (mfderiv I 𝓘(ℝ, E) φ x) :=
      (mdifferentiableAt_extChartAt hx').hasMFDerivAt
    have hmd := (((ent i j).hasFDerivAt.comp _ (hgd (φ x) hx.2.1)).hasMFDerivAt.comp x hm).mfderiv
    have hval : a (φ x) (tangentCoordChange I x x₀ x v) = A x v := by
      refine (hav _ (φ.map_source hx.1) _).trans ?_
      rw [MatrixOneForm.pullback, mfderiv_extChartAt_symm x₀ (φ.map_source hx.1), φ.left_inv hx.1]
      exact congrArg (A x) ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx.1⟩,
        mem_extChartAt_source x⟩).trans (tangentCoordChange_self (mem_extChartAt_source x)))
    refine (DFunLike.congr_fun hmd v).trans ?_
    rw [← hval, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hx']
    rfl
  · show IsUnit (g (φ x₀))
    rw [hg1]
    exact isUnit_one

/-- **Parallel transport of flat connections.**  Let `B` be an official connection on a trivial
bundle over a manifold without boundary, with the flat matrix of one-forms `A`.  Along a smooth path
the transport of the proofs is `P` exactly when the official holonomy is the inverse of `P`. -/
theorem isParallelTransport_iff (hA : IsFlatConnection A) (hB : ∀ x v, B x ![v] = A x v) {a b : M}
    (γ : Path a b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1))
    (P : Matrix (Fin n) (Fin n) ℂ) :
    IsParallelTransport A γ P ↔ B.HasHolonomyAlong γ.extend P⁻¹ :=
  isParallelTransport_iff_of_isLocalGauge hB (exists_isLocalGauge hA) γ hγ P

end Published2.Links.ParallelTransport
