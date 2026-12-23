/-
Local compactness of families of connections with bounded curvature.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Bernstein
import Canon.Lemmas.Gauge.CurvatureEstimates.SpecialUnitary
import Canon.Lemmas.Gauge.RadialGauge.Bounds
import Canon.Lemmas.Gauge.RadialGauge.Convergence
import Canon.Lemmas.Gauge.Uhlenbeck.Groups

/-!
# Local compactness

A sequence of `SU(2)` connections in coordinates whose curvature satisfies the equations of the
curvature estimates and is bounded on a ball has a subsequence which, after changes of gauge with
values in `SU(2)`, converges with all derivatives on the ball of half the radius: the estimates
bound all covariant derivatives of the curvature, and in radial gauges these bound all
derivatives of the forms.

## Main results

* `Gauge.RadialGauge.det_eq_one_of_radial`: a radial gauge of a trace free form has determinant
  one.
* `Gauge.CurvatureEstimates.transformed_mem_lieAlgebra`: the transformed form stays in the Lie
  algebra.
* `Gauge.CurvatureEstimates.IsSystem.exists_subseq_specialUnitary_gauge`: local compactness.
-/

open Set Metric Filter Topology Module SmoothConvergence
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.RadialGauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {κ : Type*} [Fintype κ] (b : Basis κ ℝ E) {m : Type} [Fintype m] [DecidableEq m]

/-- **A radial gauge of a trace free form has determinant one.** -/
theorem det_eq_one_of_radial {r : ℝ} {u : E → Matrix m m ℂ} {A : κ → E → Matrix m m ℂ}
    (hu : ContDiffOn ℝ ∞ u (ball 0 r)) (hU : ∀ y ∈ ball (0 : E) r, u y ∈ unitary (Matrix m m ℂ))
    (h0 : u 0 = 1) (htr : ∀ p, ∀ y ∈ ball (0 : E) r, (A p y).trace = 0)
    (hrad : ∀ y ∈ ball (0 : E) r, ∑ p, coordL b p y • transformed u (A p) (b p) y = 0)
    {x : E} (hx : x ∈ ball (0 : E) r) : (u x).det = 1 := by
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (u (s • x)).det)
      ((u (s • x)).det * (star (u (s • x)) * fderiv ℝ u (s • x) x).trace) s := by
    intro s hs
    have hy : s • x ∈ ball (0 : E) r := smul_mem_ball hx hs
    have hd : HasFDerivAt u (fderiv ℝ u (s • x)) (s • x) :=
      ((hu.differentiableOn (by simp) _ hy).differentiableAt
        (isOpen_ball.mem_nhds hy)).hasFDerivAt
    refine Uhlenbeck.hasDerivAt_det_of_mem_unitary ?_ (hU _ hy)
    simpa [Function.comp_def] using hd.comp_hasDerivAt s ((hasDerivAt_id s).smul_const x)
  have hzero : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (u (s • x)).det) 0 s := by
    intro s hs
    have hy : s • x ∈ ball (0 : E) r := smul_mem_ball hx (Ioc_subset_Icc_self hs)
    refine (hder s (Ioc_subset_Icc_self hs)).congr_deriv ?_
    have h1 : ∑ p, coordL b p (s • x) • fderiv ℝ u (s • x) (b p) = fderiv ℝ u (s • x) (s • x) := by
      conv_rhs => arg 2; rw [← b.sum_repr (s • x)]
      simp [map_sum, coordL]
    have h2 := hrad _ hy
    simp only [transformed, smul_add, Finset.sum_add_distrib, ← mul_smul_comm,
      ← Finset.mul_sum, h1] at h2
    have h3 := congrArg Matrix.trace h2
    rw [Matrix.trace_add, Matrix.trace_zero, Matrix.trace_sum] at h3
    have h4 : ∀ p, (star (u (s • x)) * A p (s • x) * (coordL b p (s • x) • u (s • x))).trace = 0 :=
      fun p => by
        rw [mul_smul_comm, Matrix.trace_smul, Matrix.trace_mul_cycle,
          Unitary.mul_star_self_of_mem (hU _ hy), one_mul, htr p _ hy, smul_zero]
    rw [Finset.sum_eq_zero fun p _ => h4 p, zero_add, map_smul, mul_smul_comm,
      Matrix.trace_smul, smul_eq_zero] at h3
    rw [h3.resolve_left hs.1.ne', mul_zero]
  set g : ℝ → ℂ := fun s => (u (s • x)).det with hg
  have hconst : ∀ ε ∈ Ioo (0 : ℝ) 1, g 1 = g ε := fun ε hε =>
    constant_of_has_deriv_right_zero
      (fun s hs => (hder s ⟨hε.1.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt)
      (fun s hs => (hzero s ⟨hε.1.trans_le hs.1, hs.2.le⟩).hasDerivWithinAt) 1
      (right_mem_Icc.2 hε.2.le)
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    (hder 0 (left_mem_Icc.2 zero_le_one)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h10 : g 1 = g 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hconst)) hlim
  simpa [hg, h0] using h10

omit [FiniteDimensional ℝ E] in
/-- Convergence with all derivatives near a point gives convergence at the point. -/
theorem tendsto_of_tendstoNear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℕ → E → V} {g : E → V} {x : E} (h : TendstoNear atTop f g x) :
    Tendsto (fun j => f j x) atTop (𝓝 (g x)) := by
  obtain ⟨W, hW, hu⟩ := h.tendstoUniformlyOn_iteratedFDeriv
  have h0 := ((continuousMultilinearCurryFin0 ℝ E V).continuous.tendsto _).comp
    ((hu 0).tendsto_at (mem_of_mem_nhds hW))
  simpa [Function.comp_def] using h0

end Gauge.RadialGauge

namespace Gauge.CurvatureEstimates

open Gauge.RadialGauge (transformed)

/-- The transform of a form with values in the Lie algebra of `SU(2)` by a map into `SU(2)` has
values in the Lie algebra. -/
theorem transformed_mem_lieAlgebra {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {u A : Space n → Matrix (Fin 2) (Fin 2) ℂ} {x : Space n} (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u x)
    (hmem : ∀ y ∈ U, u y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hA : A x ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (v : Space n) :
    transformed u A v x ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff, ← Matrix.star_eq_conjTranspose] at hA ⊢
  have hun : ∀ y ∈ U, u y ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun y hy => (hmem y hy).1
  have hskew : star (star (u x) * fderiv ℝ u x v) = -(star (u x) * fderiv ℝ u x v) := by
    have h := RadialGauge.fderiv_star_apply_of_unitary hU hu hun hx v
    rw [fderiv_star, ContinuousLinearMap.comp_apply] at h
    have h' : star (fderiv ℝ u x v) = -(star (u x) * fderiv ℝ u x v * star (u x)) := h
    rw [star_mul, star_star, h', neg_mul, mul_assoc,
      Unitary.star_mul_self_of_mem (hun x hx), mul_one]
  have htrace : (star (u x) * fderiv ℝ u x v).trace = 0 := by
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd : HasDerivAt (fun s : ℝ => u (x + s • v)) (fderiv ℝ u x v) 0 := by
      have h := hu.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      simpa [Function.comp_def] using h
    have h := Uhlenbeck.hasDerivAt_det_of_mem_unitary hd (by simpa using hun x hx)
    have hev : (fun s : ℝ => (u (x + s • v)).det) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
      have : ∀ᶠ s : ℝ in 𝓝 0, x + s • v ∈ U :=
        hline.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hx))
      exact this.mono fun s hs => (Matrix.mem_specialUnitaryGroup_iff.mp (hmem _ hs)).2
    have h0 := (h.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
    simpa [(Matrix.mem_specialUnitaryGroup_iff.mp (hmem x hx)).2] using h0
  refine ⟨?_, ?_⟩
  · rw [transformed, star_add, hskew, star_mul, star_mul, star_star, hA.1]
    noncomm_ring
  · rw [transformed, Matrix.trace_add, htrace, Matrix.trace_mul_cycle,
      Unitary.mul_star_self_of_mem (hun x hx), one_mul, hA.2, add_zero]

/-- The derivative of a function with values in the coordinates of the Lie algebra, in
matrices. -/
theorem fderiv_su2Matrix_comp_add {n : ℕ} {f : Space n → Space 3} {c y : Space n}
    (hf : DifferentiableAt ℝ f (c + y)) (i : Fin n) :
    fderiv ℝ (fun z => su2Matrix (f (c + z))) y (basisVec i) = su2Matrix (pd i f (c + y)) := by
  rw [fderiv_comp_add_left (f := fun z => su2Matrix (f z)) c, su2Matrix_pd hf]
  rfl

variable {n : ℕ}

/-- **Radial gauges in `SU(2)` with bounds.**  Bounds on the covariant derivatives of the
curvature of a form on a ball, order by order, give a gauge with values in `SU(2)` in which all
derivatives of the form are bounded. -/
theorem exists_specialUnitary_gauge_bounded (c : Space n) (r : ℝ) (M : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, ∀ a : Fin n → Space n → Space 3, 0 < r →
      (∀ e, ContDiffOn ℝ ∞ (a e) (ball c r)) →
      (∀ k I, ∀ x ∈ ball c r, ‖covTensor su2Bracket a k I x‖ ≤ M k) →
      ∃ u : Space n → Matrix (Fin 2) (Fin 2) ℂ, ContDiffOn ℝ ∞ u (ball c r) ∧
        (∀ x ∈ ball c r, u x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ x ∈ ball c r, ∀ e,
          ContDiffAt ℝ ∞ (transformed u (fun y => su2Matrix (a e y)) (basisVec e)) x ∧
          ∀ k, ‖iteratedFDeriv ℝ k
            (transformed u (fun y => su2Matrix (a e y)) (basisVec e)) x‖ ≤ B k := by
  set bas := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hbas
  have hbv : ∀ e, bas e = basisVec e := fun e => by simp [hbas]
  obtain ⟨B, hB⟩ := RadialGauge.exists_gauge_bounded (𝔸 := Matrix (Fin 2) (Fin 2) ℂ) bas
    M r (Σ k : ℕ, Fin (k + 2) → Fin n)
  refine ⟨B, fun a hr ha hM => ?_⟩
  have hmaps : ∀ y ∈ ball (0 : Space n) r, c + y ∈ ball c r := fun y hy => by
    simpa [dist_eq_norm] using hy
  have hd : ∀ (f : Space n → Space 3), ContDiffOn ℝ ∞ f (ball c r) → ∀ y ∈ ball (0 : Space n) r,
      DifferentiableAt ℝ f (c + y) := fun f hf y hy =>
    differentiableAt_of_contDiffOn isOpen_ball hf (hmaps y hy)
  have hsmooth : ∀ (f : Space n → Space 3), ContDiffOn ℝ ∞ f (ball c r) →
      ContDiffOn ℝ ∞ (fun y => su2Matrix (f (c + y))) (ball 0 r) := fun f hf =>
    su2Matrix.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hf.comp (contDiff_const.add contDiff_id).contDiffOn hmaps)
  obtain ⟨u, hu, huu, hy⟩ := hB r (fun e z => su2Matrix (a e (c + z)))
    (fun I z => su2Matrix (covTensor su2Bracket a I.1 I.2 (c + z))) (fun I => I.1)
    (fun I e => ⟨I.1 + 1, Fin.cons e I.2⟩) (fun p e => ⟨0, ![p, e]⟩) le_rfl
    (fun e => hsmooth _ (ha e))
    (fun I => hsmooth _ (contDiffOn_covTensor (β := su2Bracket) isOpen_ball ha I.1 I.2))
    (fun e z _ => star_su2Matrix _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun I e z hz => by
      have hT := hd _ (contDiffOn_covTensor (β := su2Bracket) isOpen_ball ha I.1 I.2) z hz
      rw [hbv, fderiv_su2Matrix_comp_add hT, covTensor_cons, su2Matrix_covD _ hT,
        su2Matrix_pd hT])
    (fun p e z hz => by
      have ha' := fun i => hd _ (ha i) z hz
      rw [hbv, hbv, fderiv_su2Matrix_comp_add (ha' e), fderiv_su2Matrix_comp_add (ha' p),
        covTensor_pair, su2Matrix_curv ha', su2Matrix_pd (ha' e), su2Matrix_pd (ha' p)])
    (fun I z hz => by rw [LinearIsometry.norm_map]; exact hM I.1 I.2 _ (hmaps z hz))
  have hmaps' : MapsTo (fun x => x - c) (ball c r) (ball (0 : Space n) r) :=
    fun x hx => by simpa [dist_eq_norm] using hx
  refine ⟨fun x => u (x - c), hu.comp (contDiff_id.sub contDiff_const).contDiffOn hmaps',
    fun x hx => Matrix.mem_specialUnitaryGroup_iff.mpr ⟨huu _ (hmaps' hx), ?_⟩, fun x hx e => ?_⟩
  · refine RadialGauge.det_eq_one_of_radial bas hu huu (hy 0 (mem_ball_self hr)).1 (fun p z _ => ?_)
      (fun z hz => (hy z hz).2.1) (hmaps' hx)
    exact ((mem_lieAlgebra_specialUnitaryGroup_iff _).mp (su2Matrix_mem_lieAlgebra _)).2
  · have htr : transformed (fun x => u (x - c)) (fun y => su2Matrix (a e y)) (basisVec e) =
        fun x => transformed u (fun z => su2Matrix (a e (c + z))) (basisVec e) (x - c) := by
      funext x
      simp [transformed, fderiv_comp_sub]
    obtain ⟨h1, h2⟩ := (hy (x - c) (hmaps' hx)).2.2 e
    rw [hbv] at h1 h2
    rw [htr]
    exact ⟨h1.comp x (contDiffAt_id.sub contDiffAt_const), fun k => by
      rw [iteratedFDeriv_comp_sub]; exact h2 k⟩

variable {U : Set (Space n)} {G : ℕ → Fin n → Fin n → Space n → ℝ}
  {b : ℕ → Fin n → Fin n → Fin n → Space n → ℝ} {a : ℕ → Fin n → Space n → Space 3} {μ : ℝ}

/-- **Local compactness.**  A sequence of connections that form a system and have curvature
bounded on a ball has a subsequence that, after changes of gauge with values in `SU(2)`, tends
with all derivatives to a smooth form with values in the Lie algebra near every point of the ball
of half the radius. -/
theorem IsSystem.exists_subseq_specialUnitary_gauge (hs : IsSystem su2Bracket U G b a μ)
    {c : Space n} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ U) {M : ℝ}
    (hM : ∀ m, ∀ x ∈ closedBall c r, covNormSq su2Bracket (a m) 0 x ≤ M) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → Space n → Matrix (Fin 2) (Fin 2) ℂ)
      (α : Fin n → Space n → Matrix (Fin 2) (Fin 2) ℂ), StrictMono φ ∧
      (∀ m, ContDiffOn ℝ ∞ (u m) (ball c (r / 2))) ∧
      (∀ m, ∀ x ∈ ball c (r / 2), u m x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ e, ContDiffOn ℝ ∞ (α e) (ball c (r / 2))) ∧
      (∀ e, ∀ x ∈ ball c (r / 2), α e x ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) ∧
      ∀ e, ∀ x ∈ ball c (r / 2), TendstoNear atTop
        (fun m => transformed (u m) (fun y => su2Matrix (a (φ m) e y)) (basisVec e)) (α e) x := by
  choose C hC using fun k => hs.exists_covNormSq_le k (half_pos hr) M
  have hcB : ∀ x ∈ ball c (r / 2), closedBall x (r / 2) ⊆ closedBall c r := fun x hx =>
    closedBall_subset_closedBall' (by have := mem_ball.1 hx; linarith)
  have hbU : ball c (r / 2) ⊆ U := fun x hx =>
    hsub (hcB x hx (mem_closedBall_self (half_pos hr).le))
  obtain ⟨B, hB⟩ := exists_specialUnitary_gauge_bounded c (r / 2) fun k => √(C k)
  choose w hws hwmem hwbd using fun m => hB (a m) (half_pos hr)
    (fun e => (hs.smooth m e).mono hbU) fun k I x hx => (norm_covTensor_le k I x).trans
      (Real.sqrt_le_sqrt (hC k m x ((hcB x hx).trans hsub) (fun z hz => hM m z (hcB x hx hz))
        k le_rfl))
  obtain ⟨φ, α, hφ, hα, hlim⟩ := RadialGauge.exists_subseq_tendstoNear_pi isOpen_ball
    (convex_ball c (r / 2))
    (f := fun m e => transformed (w m) (fun y => su2Matrix (a m e y)) (basisVec e)) (B := B)
    (fun m e x hx => (hwbd m x hx e).1) fun m e k x hx => (hwbd m x hx e).2 k
  refine ⟨φ, fun m => w (φ m), α, hφ, fun m => hws _, fun m => hwmem _, hα, fun e x hx => ?_,
    hlim⟩
  -- the Lie algebra is closed
  have hclosed : IsClosed (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
    rw [lieAlgebra_specialUnitaryGroup_two]
    exact Submodule.closed_of_finiteDimensional _
  refine hclosed.mem_of_tendsto (RadialGauge.tendsto_of_tendstoNear (hlim e x hx))
    (Eventually.of_forall fun m => ?_)
  have hd : DifferentiableAt ℝ (w (φ m)) x :=
    ((hws (φ m)).differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  exact transformed_mem_lieAlgebra (u := w (φ m)) (A := fun y => su2Matrix (a (φ m) e y))
    isOpen_ball hx hd (hwmem _) (su2Matrix_mem_lieAlgebra (a (φ m) e x)) _

end Gauge.CurvatureEstimates
