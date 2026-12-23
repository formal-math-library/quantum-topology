/-
Lines between discs along which a one-form is not closed.
-/
import Canon.Lemmas.Manifold3.PageStokes
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Proofs.Sweep
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Lines

/-!
# Lines along which a one-form is not closed

Let the differential of a one-form `l` be positive on discs across a flow and vanish on its field.
A form near to `l` can be closed near many orbits, but not near all orbits from one disc to another:
the integrals of the two forms over a small circle are nearly the same.

## Main results

* `FurtherProofs.TautFoliation.exists_forall_isLine_ne_zero`
-/

noncomputable section

open Canon Canon.MorseDynamics Filter Set Topology
open FurtherProofs.TautFoliation.RimField
open scoped ContDiff Manifold

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : M → E}
  {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Let the differential of a one-form be positive on an annulus.  Then that of a form near to it
does not vanish on the whole annulus. -/
theorem exists_forall_extDeriv_ne_zero (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hl : Manifold.IsSmoothForm (𝓡 3) l) {Φ : ℝ × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Φ)
    {a b T : ℝ} (hab : a < b) (hT : 0 < T) (hper : ∀ p : ℝ × ℝ, Φ (p + (0, T)) = Φ p)
    (hpos : ∀ p ∈ Ioo a b ×ˢ Ioo 0 T, 0 < Manifold.extDeriv (𝓡 3) l (Φ p)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p ((0, 1) : ℝ × ℝ)]) :
    ∃ ε > 0, ∀ l₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 3) l₀ →
      (∀ x (v : Space), |l₀ x ![v] - l x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) →
      ∃ p ∈ Ioo a b ×ˢ Ioo 0 T, Manifold.extDeriv (𝓡 3) l₀ (Φ p)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p ((1, 0) : ℝ × ℝ),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p ((0, 1) : ℝ × ℝ)] ≠ 0 := by
  have hf : ContDiff ℝ ∞ (e ∘ Φ) := (he.comp hΦ).contDiff
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc a b ×ˢ Icc 0 T) ((hf.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((0, 1) : ℝ × ℝ)))).continuousOn
  have h1 := Manifold3.PageStokes.integral_edge_lt hl hΦ hab hT hper hpos
  set G : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) → ℝ → ℝ := fun α c =>
    ∫ t in 0..T, α (Φ (c, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ (c, t) ((0, 1) : ℝ × ℝ)] with hG
  have h1 : G l a < G l b := h1
  have hint {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
      (hα : Manifold.IsSmoothForm (𝓡 3) α) (c : ℝ) : IntervalIntegrable (fun t =>
        α (Φ (c, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ (c, t) ((0, 1) : ℝ × ℝ)]) MeasureTheory.volume
          0 T :=
    ((Manifold3.PageStokes.continuous_apply_mfderiv hα hΦ (0, 1)).comp
      (Continuous.prodMk_right c)).intervalIntegrable 0 T
  refine ⟨(G l b - G l a) / (4 * (|L| * T + 1)), by positivity [sub_pos.2 h1], fun l₀ hl₀ h2 => ?_⟩
  by_contra! h3
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (G l b - G l a) / (4 * (|L| * T + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ by positivity [sub_pos.2 h1]
  rw [← hε] at h2
  -- the integrals of the two forms are near to each other
  have h4 : ∀ c ∈ Icc a b, |G l₀ c - G l c| ≤ ε * |L| * T := fun c hc => by
    rw [← intervalIntegral.integral_sub (hint hl₀ c) (hint hl c)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (C := ε * |L|)
      fun t ht => ?_).trans (by rw [sub_zero, abs_of_pos hT])
    rw [uIoc_of_le hT.le] at ht
    refine (h2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hε0.le)
    have h5 : fderiv ℝ (e ∘ Φ) (c, t) (0, 1) = differential (𝓡 3) 𝓘(ℝ, E) e (Φ (c, t))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ (c, t) ((0, 1) : ℝ × ℝ)) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp (I' := 𝓡 3) (c, t) (he.mdifferentiableAt (by simp))
        (hΦ.mdifferentiableAt (by simp))]
      rfl
    rw [← h5]
    exact (hL (c, t) ⟨hc, Ioc_subset_Icc_self ht⟩).trans (le_abs_self L)
  -- the form `l - 2 l₀` has the differential of `l`
  have hsub {k : ℕ} (α β : Space [⋀^Fin k]→L[ℝ] ℝ) (m : Fin k → Space) :
      (α + (-2 : ℝ) • β) m = α m - 2 * β m := by
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      neg_mul, ← sub_eq_add_neg]
  have h5 := Manifold3.PageStokes.integral_edge_lt (α := l + (-2 : ℝ) • l₀)
    (hl.add (hl₀.const_smul _)) hΦ hab hT hper fun p hp => by
      rw [Manifold.extDeriv_add hl (hl₀.const_smul _), Manifold.extDeriv_smul]
      refine (hpos p hp).trans_eq (((hsub _ _ _).trans ?_).symm)
      exact (congrArg (fun c => _ - 2 * c) (h3 p hp)).trans (sub_eq_self.2 (mul_zero 2))
  have h6 (c : ℝ) : G (l + (-2 : ℝ) • l₀) c = G l c - 2 * G l₀ c := by
    rw [hG]
    simp only
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hint hl c)
      ((hint hl₀ c).const_mul 2)]
    exact intervalIntegral.integral_congr fun t _ => hsub _ _ _
  have h7 : G (l + (-2 : ℝ) • l₀) a < G (l + (-2 : ℝ) • l₀) b := h5
  have h8 := abs_le.1 (h4 a (left_mem_Icc.2 hab.le))
  have h9 := abs_le.1 (h4 b (right_mem_Icc.2 hab.le))
  have h10 : ε * (4 * (|L| * T + 1)) = G l b - G l a := by
    rw [hε, div_mul_cancel₀ _ (by positivity)]
  rw [h6, h6] at h7
  linarith

variable {N : ℕ} (D : FlowDiscs M N)

/-- A small annulus about a point inside a disc. -/
theorem exists_discAnnulus {i : Fin N} {x : M} (hx : x ∈ D.openDisc i) {U : Set M} (hU : U ∈ 𝓝 x)
    (hker : ∀ x (w : Space), Manifold.extDeriv (𝓡 3) l x ![D.field x, w] = 0)
    (hpos : ∀ x ∈ (D.chart i).source, ∀ v w : Space,
      differential (𝓡 3) (𝓡 3) (D.chart i) x v = EuclideanSpace.single 0 1 →
      differential (𝓡 3) (𝓡 3) (D.chart i) x w = EuclideanSpace.single 1 1 →
      0 < Manifold.extDeriv (𝓡 3) l x ![v, w]) :
    ∃ b : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b ∧ (∀ p, b (p + (0, 2 * Real.pi)) = b p) ∧
      (∀ p, b p ∈ U ∩ D.openDisc i) ∧ ∀ p ∈ Ioo 0 (Real.pi / 2) ×ˢ Ioo 0 (2 * Real.pi),
        0 < Manifold.extDeriv (𝓡 3) l (b p) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b p ((1, 0) : ℝ × ℝ),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b p ((0, 1) : ℝ × ℝ)] := by
  set φ := D.chart i
  obtain ⟨hxs, hx1, hx2⟩ := hx
  have hφ := contMDiffOn_symm_of_mem_maximalAtlas (D.chart_mem i)
  have hmd : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas (D.chart_mem i)).mdifferentiableOn (by simp),
      hφ.mdifferentiableOn (by simp)⟩
  -- a small ball in the chart
  have h1 : ∀ᶠ y in 𝓝 (φ x), y ∈ φ.target ∧ φ.symm y ∈ U ∧ y 0 ^ 2 + y 1 ^ 2 < 1 := by
    have h2 : ContinuousAt (fun y : Space => y 0 ^ 2 + y 1 ^ 2) (φ x) := by fun_prop
    have h3 := φ.continuousAt_symm (φ.map_source hxs)
    rw [ContinuousAt, φ.left_inv hxs] at h3
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hxs), h3 hU,
      h2.eventually_lt continuousAt_const hx1] with y h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
  set u : ℝ → Space := fun t => Real.cos t • EuclideanSpace.single 0 1 +
    Real.sin t • EuclideanSpace.single 1 1 with hu
  set c : ℝ × ℝ → Space := fun p => φ x + (r / 2 * Real.sin p.1) • u p.2 with hc
  have hcs : ContDiff ℝ ∞ c := by fun_prop
  have hc1 (p : ℝ × ℝ) : fderiv ℝ c p (1, 0) = (r / 2 * Real.cos p.1) • u p.2 :=
    ((hcs.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique
        ((((Real.hasDerivAt_sin p.1).const_mul (r / 2)).smul_const (u p.2)).const_add (φ x))
  have hud (t : ℝ) : HasDerivAt u (-Real.sin t • EuclideanSpace.single 0 1 +
      Real.cos t • EuclideanSpace.single 1 1) t :=
    ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
  have hc2 (p : ℝ × ℝ) : fderiv ℝ c p (0, 1) = (r / 2 * Real.sin p.1) •
      (-Real.sin p.2 • EuclideanSpace.single 0 1 + Real.cos p.2 • EuclideanSpace.single 1 1) :=
    ((hcs.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).unique
        (((hud p.2).const_smul (r / 2 * Real.sin p.1)).const_add (φ x))
  have hcb (p : ℝ × ℝ) : dist (c p) (φ x) < r := by
    have h2 : ‖u p.2‖ = 1 := by
      rw [hu, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
      simp
    have h3 := abs_le.2 ⟨Real.neg_one_le_sin p.1, Real.sin_le_one p.1⟩
    rw [hc, dist_self_add_left, norm_smul, h2, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (half_pos hr)]
    nlinarith
  refine ⟨fun p => φ.symm (c p), fun p => ?_, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  · exact (hφ.contMDiffAt (φ.open_target.mem_nhds (hball (hcb p)).1)).comp p
      hcs.contMDiff.contMDiffAt
  · simp [hc, hu]
  · obtain ⟨h2, h3, h4⟩ := hball (hcb p)
    refine ⟨h3, φ.map_target h2, ?_, ?_⟩
    · rwa [φ.right_inv h2]
    · rw [φ.right_inv h2]
      simpa [hc, hu] using hx2
  · obtain ⟨h2, -, -⟩ := hball (hcb p)
    let A : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) φ.symm (c p)
    have hφA (v : Space) : differential (𝓡 3) (𝓡 3) φ (φ.symm (c p)) (A v) = v :=
      DFunLike.congr_fun (hmd.comp_symm_deriv h2) v
    have hA2 : A (EuclideanSpace.single 2 1) = D.field (φ.symm (c p)) := by
      rw [← D.vertical i _ (φ.map_target h2)]
      have h3 := DFunLike.congr_fun (hmd.symm_comp_deriv (φ.map_target h2))
        (D.field (φ.symm (c p)))
      rw [φ.right_inv h2] at h3
      exact h3
    have hb (v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => φ.symm (c p)) p v =
        A (fderiv ℝ c p v) := by
      have h3 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) p ((hφ.contMDiffAt
        (φ.open_target.mem_nhds h2)).mdifferentiableAt (by simp))
          (hcs.contMDiff.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h3
      exact DFunLike.congr_fun h3 v
    have hσ (v w : Space) : (Manifold.extDeriv (𝓡 3) l (φ.symm (c p))).compContinuousLinearMap A
        ![v, w] = Manifold.extDeriv (𝓡 3) l (φ.symm (c p)) ![A v, A w] :=
      congrArg (Manifold.extDeriv (𝓡 3) l (φ.symm (c p))) (funext fun k => by fin_cases k <;> rfl)
    have h3 := apply_eq_mul_of_vertical (fun v => (hσ _ v).trans (by rw [hA2]; exact hker _ _))
      (fderiv ℝ c p (1, 0)) (fderiv ℝ c p (0, 1))
    rw [hσ, hσ, ← hb, ← hb] at h3
    refine lt_of_lt_of_eq (mul_pos ?_ (hpos _ (φ.map_target h2) _ _ (hφA _) (hφA _))) h3.symm
    have h4 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1.1, Real.pi_pos], hp.1.2⟩
    have h5 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 (by linarith [hp.1.2, Real.pi_pos])
    refine (mul_pos (mul_pos (half_pos hr) h4) (mul_pos (half_pos hr) h5)).trans_eq ?_
    rw [hc1, hc2]
    simp [hu]
    linear_combination (-(r / 2 * Real.cos p.1 * (r / 2 * Real.sin p.1))) *
      Real.sin_sq_add_cos_sq p.2

variable [T2Space M] [CompactSpace M] {D}

/-- Off the insides of the boxes let the differential of `l₀` be a multiple of that of `l`.  Then
its density is constant along a line. -/
theorem RimField.FlowDiscs.IsLine.density_eq {i j : Fin N} {b : ℝ × ℝ → M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b) {p : ℝ × ℝ} {τ : ℝ} (hτ : D.IsLine i j (b p) τ)
    (hker : ∀ x (w : Space), Manifold.extDeriv (𝓡 3) l x ![D.field x, w] = 0) {h : ℝ}
    (hh : h ∈ Ioo 0 D.halfHeight)
    {l₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hl₀ : Manifold.IsSmoothForm (𝓡 3) l₀)
    (hu : ∀ x, (∀ i, x ∈ (D.chart i).source → |D.chart i x 2| < h →
      1 ≤ D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2) →
        ∃ u : ℝ, Manifold.extDeriv (𝓡 3) l₀ x = u • Manifold.extDeriv (𝓡 3) l x) {s : ℝ}
    (hs : s ∈ Icc h (τ - h)) :
    density (sweep D.flow b) (Manifold.extDeriv (𝓡 3) l₀) !₂[p.1, p.2, s] =
      density (sweep D.flow b) (Manifold.extDeriv (𝓡 3) l₀) !₂[p.1, p.2, h] := by
  obtain rfl | hs1 := hs.1.eq_or_lt
  · rfl
  have hΘ := contMDiff_sweep D.isFlow hb
  have hρ := (contDiff_density hΘ hl₀).differentiable (by simp)
  -- the insides of the boxes
  set K : Set M := ⋃ k, (fun q : ℝ × M => D.flow q.1 q.2) '' (Icc (-h) h ×ˢ D.disc k) with hK
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun k =>
    ((isCompact_Icc.prod (FlowDiscs.isClosed_disc k).isCompact).image
      D.isFlow.contMDiff.continuous).isClosed
  have h1 : ∀ c ∈ Ioo h s, D.flow c (b p) ∉ K := fun c hc hcK => by
    obtain ⟨k, ⟨⟨r, x⟩, ⟨hr, hx⟩, h2⟩⟩ := mem_iUnion.1 hcK
    refine hτ.2.2.2 (-r + c) ⟨by linarith [hr.2, hc.1], by linarith [hr.1, hc.2, hs.2]⟩ k ?_
    rwa [D.isFlow.map_add, ← h2, ← D.isFlow.map_add, neg_add_cancel, D.isFlow.map_zero]
  have h2 : ∀ c ∈ Ioo h s, fderiv ℝ (density (sweep D.flow b) (Manifold.extDeriv (𝓡 3) l₀))
      !₂[p.1, p.2, c] (EuclideanSpace.single 2 1) = 0 := fun c hc => by
    refine IsVerticalAt.fderiv_density hΘ hl₀ ?_
    filter_upwards [hΘ.continuous.continuousAt.eventually (hKc.isOpen_compl.mem_nhds (h1 c hc))]
      with z hz v
    obtain ⟨u, hu'⟩ := hu (sweep D.flow b z) fun k hk h3 => by
      by_contra! h4
      obtain ⟨h5, h6⟩ := FlowDiscs.chart_flow hk (by linarith) (h3.trans hh.2).le
        (u := -D.chart k (sweep D.flow b z) 2) (by simpa using D.halfHeight_pos.le)
      refine hz (mem_iUnion.2 ⟨k, ⟨D.chart k (sweep D.flow b z) 2, _⟩,
        ⟨abs_le.1 h3.le, h5, ?_⟩, ?_⟩)
      · rw [h6]
        simpa using h4.le
      · beta_reduce
        rw [← D.isFlow.map_add, add_neg_cancel, D.isFlow.map_zero]
    have h3 := reading_sweep_single_two D.isFlow hb hker z v
    rw [reading_apply] at h3 ⊢
    rw [hu']
    exact (congrArg (u * ·) h3).trans (mul_zero u)
  have h3 (c : ℝ) : HasDerivAt (fun c : ℝ => (!₂[p.1, p.2, c] : Space)) (EuclideanSpace.single 2 1)
      c := by
    have h4 : (fun c : ℝ => (!₂[p.1, p.2, c] : Space)) =
        fun c => !₂[p.1, p.2, 0] + c • EuclideanSpace.single 2 1 := by
      ext c k
      fin_cases k <;> simp
    rw [h4]
    exact (((hasDerivAt_id c).smul_const _).const_add _).congr_deriv (one_smul _ _)
  have h4 (c : ℝ) := (hρ !₂[p.1, p.2, c]).hasFDerivAt.comp_hasDerivAt c (h3 c)
  obtain ⟨c, hc, h5⟩ := exists_hasDerivAt_eq_slope _ _ hs1
    (fun c _ => (h4 c).continuousAt.continuousWithinAt) fun c _ => h4 c
  rw [h2 c hc, eq_comm, div_eq_zero_iff, or_iff_left (sub_pos.2 hs1).ne'] at h5
  exact sub_eq_zero.1 h5

/-- **Lines along which a one-form near to `l` is not closed.**  Let the differential of `l` vanish
on the field of the flow and be positive on the discs.  If `l₀` is near enough to `l`, and its
differential is a multiple of that of `l` off the insides of the boxes, then for all discs between
which there is a line there is one along which `l₀` is nowhere closed. -/
theorem exists_forall_isLine_ne_zero (D : FlowDiscs M N) (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hl : Manifold.IsSmoothForm (𝓡 3) l)
    (hker : ∀ x (w : Space), Manifold.extDeriv (𝓡 3) l x ![D.field x, w] = 0)
    (hpos : ∀ i, ∀ x ∈ (D.chart i).source, ∀ v w : Space,
      differential (𝓡 3) (𝓡 3) (D.chart i) x v = EuclideanSpace.single 0 1 →
      differential (𝓡 3) (𝓡 3) (D.chart i) x w = EuclideanSpace.single 1 1 →
      0 < Manifold.extDeriv (𝓡 3) l x ![v, w]) {h : ℝ} (hh : h ∈ Ioo 0 D.halfHeight) :
    ∃ ε > 0, ∀ l₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 3) l₀ →
      (∀ x (v : Space), |l₀ x ![v] - l x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) →
      (∀ x, (∀ i, x ∈ (D.chart i).source → |D.chart i x 2| < h →
        1 ≤ D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2) →
          ∃ u : ℝ, Manifold.extDeriv (𝓡 3) l₀ x = u • Manifold.extDeriv (𝓡 3) l x) →
      ∀ i j x t, D.IsLine i j x t → ∃ y τ, D.IsLine i j y τ ∧
        ∀ s ∈ Icc h (τ - h), Manifold.extDeriv (𝓡 3) l₀ (D.flow s y) ≠ 0 := by
  have key (q : Fin N × Fin N) : ∃ ε > 0, ∀ l₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 3) l₀ →
      (∀ x (v : Space), |l₀ x ![v] - l x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) →
      (∀ x, (∀ i, x ∈ (D.chart i).source → |D.chart i x 2| < h →
        1 ≤ D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2) →
          ∃ u : ℝ, Manifold.extDeriv (𝓡 3) l₀ x = u • Manifold.extDeriv (𝓡 3) l x) →
      ∀ x t, D.IsLine q.1 q.2 x t → ∃ y τ, D.IsLine q.1 q.2 y τ ∧
        ∀ s ∈ Icc h (τ - h), Manifold.extDeriv (𝓡 3) l₀ (D.flow s y) ≠ 0 := by
    by_cases hq : ∃ x t, D.IsLine q.1 q.2 x t
    swap
    · exact ⟨1, one_pos, fun _ _ _ _ x t h => absurd ⟨x, t, h⟩ hq⟩
    obtain ⟨x, t, hx⟩ := hq
    obtain ⟨b, hb, hbT, hbU, hbp⟩ := exists_discAnnulus D hx.1 hx.eventually_isLine hker (hpos q.1)
    have hΘ := contMDiff_sweep D.isFlow hb
    -- the annulus at the height `h`
    set L : ℝ × ℝ →L[ℝ] Space := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (EuclideanSpace.single 0 1) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (EuclideanSpace.single 1 1) with hL
    set ι : ℝ × ℝ → Space := fun p => L p + EuclideanSpace.single 2 h with hι
    have hιp (p : ℝ × ℝ) : ι p = !₂[p.1, p.2, h] := by
      ext k
      fin_cases k <;> simp [hι, hL]
    have hιs : ContDiff ℝ ∞ ι := L.contDiff.add contDiff_const
    have hL1 : L (1, 0) = EuclideanSpace.single 0 1 := by simp [hL]
    have hL2 : L (0, 1) = EuclideanSpace.single 1 1 := by simp [hL]
    have hd (σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (p : ℝ × ℝ) :
        σ (sweep D.flow b (ι p)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (sweep D.flow b ∘ ι) p
          ((1, 0) : ℝ × ℝ), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (sweep D.flow b ∘ ι) p ((0, 1) : ℝ × ℝ)] =
        density (sweep D.flow b) σ (ι p) := by
      have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) p (hΘ.mdifferentiableAt (x := ι p) (by simp))
        (hιs.contMDiff.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, (L.hasFDerivAt.add_const _ : HasFDerivAt ι L p).fderiv] at h1
      refine congrArg (σ (sweep D.flow b (ι p))) (funext fun k => ?_)
      fin_cases k
      · exact (DFunLike.congr_fun h1 ((1, 0) : ℝ × ℝ)).trans
          (congrArg (mfderiv (𝓡 3) (𝓡 3) (sweep D.flow b) (ι p)) hL1)
      · exact (DFunLike.congr_fun h1 ((0, 1) : ℝ × ℝ)).trans
          (congrArg (mfderiv (𝓡 3) (𝓡 3) (sweep D.flow b) (ι p)) hL2)
    have hT (p : ℝ × ℝ) : sweep D.flow b (ι (p + (0, 2 * Real.pi))) = sweep D.flow b (ι p) := by
      have h1 := hbT p
      simp only [sweep, hιp]
      exact congrArg (D.flow h) h1
    obtain ⟨ε, hε, H⟩ := exists_forall_extDeriv_ne_zero he hl (Φ := sweep D.flow b ∘ ι)
      (hΘ.comp hιs.contMDiff) (half_pos Real.pi_pos) Real.two_pi_pos hT fun p hp => by
        refine ((hbp p hp).trans_eq ?_).trans_eq (hd _ p).symm
        rw [density_sweep D.isFlow hb hker hl, hιp]
        rfl
    refine ⟨ε, hε, fun l₀ hl₀ h1 hu _ _ _ => ?_⟩
    obtain ⟨p, -, hp⟩ := H l₀ hl₀ h1
    obtain ⟨τ, hτ⟩ := (hbU p).1 (hbU p).2
    refine ⟨b p, τ, hτ, fun s hs h2 => hp ((hd _ p).trans ?_)⟩
    rw [hιp, ← hτ.density_eq hb hker hh hl₀ hu hs]
    exact congrArg (fun σ : Space [⋀^Fin 2]→L[ℝ] ℝ => σ _) h2
  choose ε hε H using key
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q, δ ≤ ε q := eventually_all.2 fun q =>
    mem_of_superset (Ioo_mem_nhdsGT (hε q)) fun δ hδ => hδ.2.le
  obtain ⟨δ, hδ, hδ0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ0, fun l₀ hl₀ h1 hu i j => H (i, j) l₀ hl₀ (fun x v => (h1 x v).trans
    (mul_le_mul_of_nonneg_right (hδ _) (norm_nonneg _))) hu⟩

end FurtherProofs.TautFoliation

end
