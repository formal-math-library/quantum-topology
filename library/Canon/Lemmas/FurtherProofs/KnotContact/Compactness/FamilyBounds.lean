/-
Bounds for families of targets on compact sets, and the tangent spaces of conical Lagrangians.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothLimits
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounds for families of targets

The jets of the members of a family of targets, at the points of a compact set of non-zero
covectors, form a compact set.  So the derivatives of the structures are bounded there, and the
structures tame the form `dp ∧ dq` uniformly.

## Main results

* `KnotContact.Compactness.IsFamily.isCompact_jets`: the jets form a compact set.
* `KnotContact.Compactness.IsFamily.exists_norm_iteratedFDeriv_le`,
  `KnotContact.Compactness.IsFamily.exists_le_liouvillePairing`: the bounds.
* `KnotContact.Compactness.IsLagrangianCone.liouvillePairing_eq_zero`: the form `dp ∧ dq` vanishes
  on the tangent spaces of a conical Lagrangian.
-/

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {K : Set Phase}

/-- The derivatives of convergent maps at convergent points converge. -/
theorem TendstoSmoothlyOn.tendsto_iteratedFDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℕ → Phase → F} {g : Phase → F}
    (h : TendstoSmoothlyOn univ punctured f g) (hg : ContDiffOn ℝ ∞ g punctured) (k : ℕ)
    {x : ℕ → Phase} {x' : Phase} (hx : ∀ n, x n ∈ punctured) (hx' : x' ∈ punctured)
    (hxx' : Tendsto x atTop (𝓝 x')) :
    Tendsto (fun n => iteratedFDeriv ℝ k (f n) (x n)) atTop (𝓝 (iteratedFDeriv ℝ k g x')) := by
  have h1 := h k
  simp only [iteratedFDerivWithin_univ, inter_univ] at h1
  refine h1.tendsto_comp ?_ hx' (tendsto_nhdsWithin_iff.2 ⟨hxx', Eventually.of_forall hx⟩)
  exact ((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
    isOpen_punctured.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen k isOpen_punctured).symm) x' hx'

/-- The jets of the members of a family at the points of a compact set form a compact set. -/
theorem IsFamily.isCompact_jets (h : IsFamily 𝒯) (hK : IsCompact K) (hK' : K ⊆ punctured)
    (k : ℕ) : IsCompact ((fun q : Target × Phase =>
      (q.2, iteratedFDeriv ℝ k q.1.acs q.2, iteratedFDeriv ℝ k q.1.weight q.2)) '' 𝒯 ×ˢ K) := by
  refine IsSeqCompact.isCompact fun p hp => ?_
  choose q hq hqp using hp
  obtain ⟨x', hx', φ, hφ, hφ'⟩ := hK.tendsto_subseq fun n => (hq n).2
  obtain ⟨T', hT', ψ, hψ, h1, h2⟩ := h.exists_limit (fun n => (q (φ n)).1) fun n => (hq (φ n)).1
  have hlim := hφ'.comp hψ.tendsto_atTop
  have hmem (n : ℕ) : (q (φ (ψ n))).2 ∈ punctured := hK' (hq _).2
  refine ⟨_, mem_image_of_mem _ (mk_mem_prod hT' hx'), φ ∘ ψ, hφ.comp hψ, ?_⟩
  have := hlim.prodMk_nhds ((h1.tendsto_iteratedFDeriv (h.contDiffOn_acs _ hT') k hmem (hK' hx')
    hlim).prodMk_nhds (h2.tendsto_iteratedFDeriv (h.contDiffOn_weight _ hT') k hmem (hK' hx') hlim))
  exact this.congr fun n => hqp _

/-- The structures of a family have bounded derivatives of every order on compact sets. -/
theorem IsFamily.exists_norm_iteratedFDeriv_le (h : IsFamily 𝒯) {K : Set Phase}
    (hK : IsCompact K) (hK' : K ⊆ punctured) (k : ℕ) :
    ∃ C : ℝ, ∀ T ∈ 𝒯, ∀ x ∈ K, ‖iteratedFDeriv ℝ k T.acs x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k T.weight x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (h.isCompact_jets hK hK' k).isBounded.exists_norm_le
  refine ⟨C, fun T hT x hx => ?_⟩
  have := hC _ (mem_image_of_mem _ (mk_mem_prod hT hx))
  exact ⟨(norm_fst_le _).trans ((norm_snd_le _).trans this),
    (norm_snd_le _).trans ((norm_snd_le _).trans this)⟩

/-- The structures of a family at the points of a compact set form a compact set. -/
theorem IsFamily.isCompact_acs (h : IsFamily 𝒯) (hK : IsCompact K) (hK' : K ⊆ punctured) :
    IsCompact ((fun q : Target × Phase => (q.2, q.1.acs q.2)) '' 𝒯 ×ˢ K) := by
  have := (h.isCompact_jets hK hK' 0).image (f := fun p => (p.1, p.2.1 0)) (by fun_prop)
  rw [image_image] at this
  simpa using this

/-- The members of a family tame the form `dp ∧ dq` uniformly on compact sets. -/
theorem IsFamily.exists_le_liouvillePairing (h : IsFamily 𝒯) {K : Set Phase}
    (hK : IsCompact K) (hK' : K ⊆ punctured) :
    ∃ a > 0, ∀ T ∈ 𝒯, ∀ x ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤ liouvillePairing v (T.acs x v) := by
  have hc : Continuous fun p : (Phase × (Phase →L[ℝ] Phase)) × Phase =>
      liouvillePairing p.2 (p.1.2 p.2) := by
    unfold liouvillePairing
    fun_prop
  obtain ⟨a, ha, h1⟩ := ((h.isCompact_acs hK hK').prod
    (isCompact_sphere (0 : Phase) 1)).exists_forall_le' hc.continuousOn (a := 0) (by
      rintro ⟨_, v⟩ ⟨⟨⟨T, x⟩, ⟨hT, hx⟩, rfl⟩, hv⟩
      exact h.liouvillePairing_pos T hT x (hK' hx) v (ne_of_mem_of_not_mem hv (by simp)))
  refine ⟨a, ha, fun T hT x hx v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [liouvillePairing]
  have h2 := h1 ((x, T.acs x), ‖v‖⁻¹ • v)
    ⟨mem_image_of_mem (fun q : Target × Phase => (q.2, q.1.acs q.2)) (mk_mem_prod hT hx),
      by simp [norm_smul, hv]⟩
  have hv' := norm_pos_iff.2 hv
  have h3 : liouvillePairing (‖v‖⁻¹ • v) (T.acs x (‖v‖⁻¹ • v)) =
      (‖v‖ ^ 2)⁻¹ * liouvillePairing v (T.acs x v) := by
    simp only [liouvillePairing, map_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [h3, le_inv_mul_iff₀ (by positivity)] at h2
  linarith

variable {φ : OpenPartialHomeomorph Phase Phase} {V : Submodule ℝ Phase}

/-- The form `p dq` vanishes on the tangent spaces of a conical Lagrangian, read in a chart. -/
theorem IsLagrangianCone.inner_fderiv_symm_eq_zero (hL : IsLagrangianCone L)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) (h : ∀ y ∈ φ.source, (y ∈ L ↔ φ y ∈ V)) {y : Phase}
    (hy : y ∈ φ.target) (hyV : y ∈ V) {v : Phase} (hv : v ∈ V) :
    ⟪(φ.symm y).2, (fderiv ℝ φ.symm y v).1⟫ = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target y hy
  have hv0 : 0 < ‖v‖ + 1 := by positivity
  set c := ε / (‖v‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  have hmem (t : ℝ) : y + (c * Real.sin t) • v ∈ φ.target := by
    refine hball ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_mul, Real.norm_of_nonneg hc0.le]
    calc c * ‖Real.sin t‖ * ‖v‖ ≤ c * 1 * ‖v‖ := by
          gcongr
          exact Real.abs_sin_le_one t
      _ < ε := by
          rw [hc, mul_one, div_mul_eq_mul_div, div_lt_iff₀ hv0]
          nlinarith
  have hd : HasDerivAt (fun t : ℝ => y + (c * Real.sin t) • v) (c • v) 0 := by
    have := (((Real.hasDerivAt_sin 0).const_mul c).smul_const v).const_add y
    simpa using this
  have hψ : HasFDerivAt φ.symm (fderiv ℝ φ.symm y) (y + (c * Real.sin 0) • v) := by
    have : y + (c * Real.sin 0) • v = y := by simp
    rw [this]
    exact ((hφ'.contDiffAt (φ.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h0 := hL.inner_eq_zero (fun t => φ.symm (y + (c * Real.sin t) • v))
    (hφ'.comp_contDiff (by fun_prop) hmem) (fun t => (h _ (φ.map_target (hmem t))).2 (by
      rw [φ.right_inv (hmem t)]
      exact V.add_mem hyV (V.smul_mem _ hv))) 0
  have hd' : HasDerivAt (fun t : ℝ => φ.symm (y + (c * Real.sin t) • v))
      (fderiv ℝ φ.symm y (c • v)) 0 := hψ.comp_hasDerivAt 0 hd
  rw [hd'.deriv] at h0
  simpa [real_inner_smul_right, hc0.ne'] using h0

/-- The derivatives of a chart and of its inverse are inverse to each other. -/
theorem fderiv_symm_fderiv (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    {x : Phase} (hx : x ∈ φ.source) (v : Phase) :
    fderiv ℝ φ.symm (φ x) (fderiv ℝ φ x v) = v := by
  have h1 := ((hφ.contDiffAt (φ.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hφ'.contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt
    (by simp)).hasFDerivAt
  have h3 := (h2.comp x h1).congr_of_eventuallyEq (f₁ := id)
    ((φ.eventually_left_inverse hx).mono fun z hz => hz.symm)
  exact congrArg (· v) (h3.unique (hasFDerivAt_id x))

/-- The form `dp ∧ dq` vanishes on the tangent spaces of a conical Lagrangian, read in a chart. -/
theorem IsLagrangianCone.liouvillePairing_eq_zero (hL : IsLagrangianCone L)
    {φ : OpenPartialHomeomorph Phase Phase} {V : Submodule ℝ Phase}
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (h : ∀ y ∈ φ.source, (y ∈ L ↔ φ y ∈ V)) {x : Phase} (hx : x ∈ φ.source) (hxL : x ∈ L)
    {v w : Phase} (hv : fderiv ℝ φ x v ∈ V) (hw : fderiv ℝ φ x w ∈ V) :
    liouvillePairing v w = 0 := by
  set y := φ x with hy
  have hyt : y ∈ φ.target := φ.map_source hx
  have hyV : y ∈ V := (h x hx).1 hxL
  have hψ : ContDiffAt ℝ ∞ φ.symm y := hφ'.contDiffAt (φ.open_target.mem_nhds hyt)
  have hψ1 : HasFDerivAt φ.symm (fderiv ℝ φ.symm y) y := (hψ.differentiableAt (by simp)).hasFDerivAt
  have hψ2 : HasFDerivAt (fderiv ℝ φ.symm) (fderiv ℝ (fderiv ℝ φ.symm) y) y :=
    ((hψ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)).hasFDerivAt
  -- the derivative of the vanishing form in a direction of the subspace
  have key (a b : Phase) (ha : a ∈ V) (hb : b ∈ V) :
      ⟪(φ.symm y).2, (fderiv ℝ (fderiv ℝ φ.symm) y b a).1⟫ +
        ⟪(fderiv ℝ φ.symm y b).2, (fderiv ℝ φ.symm y a).1⟫ = 0 := by
    have hl : HasDerivAt (fun t : ℝ => y + t • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add y
    have hy0 : y + (0 : ℝ) • b = y := by simp
    have h1 : HasDerivAt (fun t : ℝ => φ.symm (y + t • b)) (fderiv ℝ φ.symm y b) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (by rwa [hy0]) hl
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ φ.symm (y + t • b))
        (fderiv ℝ (fderiv ℝ φ.symm) y b) 0 := HasFDerivAt.comp_hasDerivAt 0 (by rwa [hy0]) hl
    have h3 : HasDerivAt (fun t : ℝ => (φ.symm (y + t • b)).2) (fderiv ℝ φ.symm y b).2 0 :=
      (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivAt 0 h1
    have h4 : HasDerivAt (fun t : ℝ => (fderiv ℝ φ.symm (y + t • b) a).1)
        (fderiv ℝ (fderiv ℝ φ.symm) y b a).1 0 :=
      ((ContinuousLinearMap.fst ℝ Space Space).comp
        (ContinuousLinearMap.apply ℝ Phase a)).hasFDerivAt.comp_hasDerivAt 0 h2
    have h5 := HasDerivAt.inner ℝ h3 h4
    have h6 : (fun t : ℝ => ⟪(φ.symm (y + t • b)).2, (fderiv ℝ φ.symm (y + t • b) a).1⟫) =ᶠ[𝓝 0]
        fun _ => 0 := by
      have : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • b ∈ φ.target :=
        hl.continuousAt.eventually_mem (φ.open_target.mem_nhds (by rwa [hy0]))
      filter_upwards [this] with t ht
      exact hL.inner_fderiv_symm_eq_zero hφ' h ht (V.add_mem hyV (V.smul_mem t hb)) ha
    simpa [hy0] using h5.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq h6)
  have h1 := key _ _ hv hw
  have h2 := key _ _ hw hv
  simp only [y, fderiv_symm_fderiv hφ hφ' hx] at h1 h2
  have h3 := hψ.isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.trans_le
    (WithTop.coe_le_coe.2 le_top)) (fderiv ℝ φ x v) (fderiv ℝ φ x w)
  rw [h3] at h2
  rw [liouvillePairing]
  linarith

end KnotContact.Compactness
