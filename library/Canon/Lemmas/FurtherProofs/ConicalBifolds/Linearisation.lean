/-
Radial vector fields are linear in suitable coordinates.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Linearisation of radial vector fields

A vector field on `P × Y` that vanishes on `P`, and is there the radial field of `Y` to first order,
is the radial field in suitable coordinates.  They are unique, and they exist near compact subsets
of `P`.  They come from an equation without singular points: the point with coordinates `(s, u y)`
is `(α, u β)`, where `α` and `β` solve an ordinary equation in `u` which begins at `(s, y)`.

## Main definitions

* `FoamBifolds.IsRadialAt`: radial vector fields.
* `FoamBifolds.IsLinearisationAt`: coordinates in which a field is the radial field of `Y`.

## Main results

* `FoamBifolds.exists_isLinearisationAt`: existence.
* `FoamBifolds.IsLinearisationAt.eventually_eq`: uniqueness.
* `FoamBifolds.IsLinearisationAt.eventually_mem_ray_iff`: they keep the rays to which the field is
  tangent.
-/

open scoped ContDiff Topology Manifold
open Set Filter Function

noncomputable section

namespace FoamBifolds

variable {P Y W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The vector field `X` on `P × Y` vanishes on `P` near `p`, and to first order it is there the
radial field of `Y` modulo `P`. -/
def IsRadialAt (X : P × Y → P × Y) (p : P) : Prop :=
  (∀ᶠ q in 𝓝 (p, (0 : Y)), ContDiffAt ℝ ∞ X q) ∧
    ∀ᶠ s in 𝓝 p, X (s, 0) = 0 ∧ ∀ y, (fderiv ℝ X (s, 0) (0, y)).2 = y

/-- Near `p` the map `e` carries the radial field of `Y` to the vector field `X`; it fixes `P`, and
to first order it is there the identity modulo `P`. -/
def IsLinearisationAt (X e : P × Y → P × Y) (p : P) : Prop :=
  (∀ᶠ q in 𝓝 (p, (0 : Y)), ContDiffAt ℝ ∞ e q ∧ fderiv ℝ e q (0, q.2) = X (e q)) ∧
    ∀ᶠ s in 𝓝 p, e (s, 0) = (s, 0) ∧ ∀ y, (fderiv ℝ e (s, 0) (0, y)).2 = y

/-- **Hadamard's lemma with parameters.** -/
theorem exists_eq_apply [CompleteSpace W] {f : P × Y → W} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ s, f (s, 0) = 0) : ∃ A : P × Y → Y →L[ℝ] W, ContDiff ℝ ∞ A ∧ (∀ q, f q = A q q.2) ∧
      ∀ s y, A (s, 0) y = fderiv ℝ f (s, 0) (0, y) := by
  let ψ (q : P × Y) (θ : ℝ) : Y →L[ℝ] W := (fderiv ℝ f (q.1, θ • q.2)).comp (.inr ℝ P Y)
  have hψ : ContDiff ℝ ∞ (uncurry ψ) :=
    ((hf.fderiv_right (by simp)).comp (f := fun p : (P × Y) × ℝ => (p.1.1, p.2 • p.1.2))
      (by fun_prop)).clm_comp contDiff_const
  have hc (q : P × Y) : Continuous (ψ q) := hψ.continuous.comp (Continuous.prodMk_right q)
  refine ⟨fun q => ∫ θ in (0 : ℝ)..1, ψ q θ, contDiff_intervalIntegral_of_contDiff hψ, fun q => ?_,
    fun s y => by simp [ψ]⟩
  have hd (θ : ℝ) : HasDerivAt (fun θ : ℝ => f (q.1, θ • q.2)) (ψ q θ q.2) θ :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ q.1).prodMk ((hasDerivAt_id θ).smul_const q.2)) |>.congr_deriv
        (by simp [ψ])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun θ _ => hd θ)
    (((hc q).clm_apply continuous_const).intervalIntegrable _ _)
  rw [one_smul, zero_smul, h0, sub_zero] at h
  rw [ContinuousLinearMap.intervalIntegral_apply ((hc q).intervalIntegrable _ _), h]

/-- A path on which `u h' = (0, h₂)` is affine. -/
theorem eq_of_smul_deriv {h h' : ℝ → P × Y} (hd : ∀ u ∈ Ico (0 : ℝ) 2, HasDerivAt h (h' u) u)
    (hr : ∀ u ∈ Ico (0 : ℝ) 2, u • h' u = (0, (h u).2)) : h 1 = ((h 0).1, (h' 0).2) := by
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨one_pos, one_lt_two⟩
  have h0 := hr 0 ⟨le_rfl, two_pos⟩
  rw [zero_smul] at h0
  have h0' : (h 0).2 = 0 := (congrArg Prod.snd h0).symm
  have hd0 := hd 0 ⟨le_rfl, two_pos⟩
  have hI : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) 2 := Ioo_mem_nhdsGT two_pos
  let g (u : ℝ) : P × Y := ((h u).1, u⁻¹ • (h u).2)
  have hg (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 2) : HasDerivAt g 0 u := by
    have h2 := hd u ⟨hu.1.le, hu.2⟩
    have h3 := hr u ⟨hu.1.le, hu.2⟩
    have h4 : (h' u).1 = 0 := (smul_eq_zero.1 (congrArg Prod.fst h3)).resolve_left hu.1.ne'
    have h5 : (h u).2 = u • (h' u).2 := (congrArg Prod.snd h3).symm
    refine ((ContinuousLinearMap.fst ℝ P Y).hasFDerivAt.comp_hasDerivAt u h2 |>.prodMk
      ((hasDerivAt_inv hu.1.ne').smul
        ((ContinuousLinearMap.snd ℝ P Y).hasFDerivAt.comp_hasDerivAt u h2))).congr_deriv
      (Prod.ext h4 ?_)
    have h6 : u⁻¹ + -(u ^ 2)⁻¹ * u = 0 := by
      have : u ≠ 0 := hu.1.ne'
      field_simp
      ring
    simp only [Function.comp_apply, ContinuousLinearMap.coe_snd', h5, Prod.snd_zero, smul_smul]
    rw [← add_smul, h6, zero_smul]
  have hc (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 2) : g u = g 1 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hg u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hg u hu).deriv)
      hu h1
  have hl : Tendsto g (𝓝[>] 0) (𝓝 ((h 0).1, (h' 0).2)) := by
    refine (hd0.continuousAt.fst.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds ?_
    refine ((hasDerivAt_iff_tendsto_slope.1 hd0.snd).mono_left
      (nhdsWithin_mono _ fun u (hu : 0 < u) => hu.ne')).congr fun u => ?_
    simp [slope_def_module, h0']
  have h2 := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hI.mono fun u hu => (hc u hu).symm))
  rw [h2]
  simp [g]

omit [NormedSpace ℝ P] in
/-- What holds near `(p, 0)` holds along the segments to `P`. -/
theorem eventually_forall_smul {Q : P × Y → Prop} {p : P} (h : ∀ᶠ q in 𝓝 (p, (0 : Y)), Q q) :
    ∀ᶠ q in 𝓝 (p, (0 : Y)), ∀ u ∈ Icc (0 : ℝ) 2, Q (q.1, u • q.2) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
  have hc : Continuous fun z : (P × Y) × ℝ => (z.1.1, z.2 • z.1.2) := by fun_prop
  exact (hc.tendsto' ((p, 0), u) (p, 0) (by simp)).eventually h

/-- Maps which commute with dilations are linear. -/
theorem eventually_eq_of_radial {g : P × Y → P × Y} {p : P}
    (hg : ∀ᶠ q in 𝓝 (p, (0 : Y)), ContDiffAt ℝ ∞ g q ∧ fderiv ℝ g q (0, q.2) = (0, (g q).2)) :
    ∀ᶠ q in 𝓝 (p, (0 : Y)),
      g q = ((g (q.1, 0)).1, (fderiv ℝ g (q.1, 0) (0, q.2)).2) := by
  filter_upwards [eventually_forall_smul hg] with q hq
  have h := eq_of_smul_deriv (h := fun u => g (q.1, u • q.2))
    (h' := fun u => fderiv ℝ g (q.1, u • q.2) (0, q.2)) (fun u hu => ?_) fun u hu => ?_
  · simpa using h
  · refine ((hq u ⟨hu.1, hu.2.le⟩).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u q.1).prodMk ((hasDerivAt_id u).smul_const q.2)) |>.congr_deriv (by simp)
  · rw [← map_smul, ← (hq u ⟨hu.1, hu.2.le⟩).2, Prod.smul_mk, smul_zero]

section

variable {X e e' : P × Y → P × Y} {p : P}

/-- Along `P` a linearisation is the identity to first order. -/
theorem IsLinearisationAt.eventually_fderiv_apply (h : IsLinearisationAt X e p) :
    ∀ᶠ s in 𝓝 p, ∀ v : P × Y, (fderiv ℝ e (s, 0) v).2 = v.2 ∧
      ∀ σ, fderiv ℝ e (s, 0) (σ, 0) = (σ, 0) := by
  have h1 : Tendsto (fun s => (s, (0 : Y))) (𝓝 p) (𝓝 (p, 0)) :=
    (Continuous.prodMk_left (0 : Y)).tendsto p
  filter_upwards [h.2.eventually_nhds, h1.eventually h.1] with s hs hs' v
  have h2 (σ : P) : fderiv ℝ e (s, 0) (σ, 0) = (σ, 0) := by
    have h3 := HasFDerivAt.comp (f := fun t => (t, (0 : Y))) s
      (hs'.1.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left s (0 : Y))
    have h4 := h3.unique ((hasFDerivAt_prodMk_left s (0 : Y)).congr_of_eventuallyEq
      (hs.mono fun t ht => ht.1))
    exact DFunLike.congr_fun h4 σ
  refine ⟨?_, h2⟩
  rw [show v = (v.1, 0) + (0, v.2) by simp, map_add, h2, Prod.snd_add, hs.self_of_nhds.2]
  simp

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y]

theorem IsLinearisationAt.isLocalDiffeomorphAt (h : IsLinearisationAt X e p) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P × Y) 𝓘(ℝ, P × Y) ∞ e (p, 0) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  have h1 := h.eventually_fderiv_apply.self_of_nhds
  have hi : Injective (fderiv ℝ e (p, 0)) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h2 : v.2 = 0 := by rw [← (h1 v).1, hv, Prod.snd_zero]
    have h3 := (h1 v).2 v.1
    rw [show (v.1, (0 : Y)) = v from Prod.ext rfl h2.symm, hv] at h3
    exact h3.symm
  exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (h.1.mono fun _ h => h.1)
    (h.1.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- The inverse of a linearisation carries the vector field to the radial field. -/
theorem IsLinearisationAt.exists_inverse (h : IsLinearisationAt X e p) : ∃ k : P × Y → P × Y,
    (∀ᶠ q in 𝓝 (p, 0), k (e q) = q) ∧
      (∀ᶠ z in 𝓝 (p, 0), ContDiffAt ℝ ∞ k z ∧ e (k z) = z ∧ fderiv ℝ k z (X z) = (0, (k z).2)) ∧
      ∀ᶠ s in 𝓝 p, k (s, 0) = (s, 0) ∧ ∀ v, (fderiv ℝ k (s, 0) v).2 = v.2 := by
  have he : e (p, 0) = (p, 0) := h.2.self_of_nhds.1
  obtain ⟨k, h1, h2, h3⟩ : ∃ k : P × Y → P × Y, (∀ᶠ q in 𝓝 (p, 0), k (e q) = q) ∧
      (∀ᶠ z in 𝓝 (p, 0), e (k z) = z) ∧ ∀ᶠ z in 𝓝 (p, 0), ContDiffAt ℝ ∞ k z := by
    have hd := h.isLocalDiffeomorphAt
    have h1 := hd.localInverse_eventuallyEq_right
    have h2 := hd.localInverse_mem_source
    rw [he] at h1 h2
    refine ⟨_, hd.localInverse_eventuallyEq_left, h1, ?_⟩
    filter_upwards [hd.localInverse_open_source.mem_nhds h2] with z hz
    exact (hd.localInverse_contMDiffOn.contMDiffAt
      (hd.localInverse_open_source.mem_nhds hz)).contDiffAt
  have hk : k (p, 0) = (p, 0) := by rw [← he, h1.self_of_nhds, he]
  have h4 : Tendsto k (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    have h5 := h3.self_of_nhds.continuousAt.tendsto
    rwa [hk] at h5
  refine ⟨k, h1, ?_, ?_⟩
  · filter_upwards [h2, h3, h4.eventually h.1, h4.eventually h1.eventually_nhds] with z h5 h6 h7 h8
    refine ⟨h6, h5, ?_⟩
    have h9 := HasFDerivAt.comp (g := k) (k z)
      (by rw [h5]; exact (h6.differentiableAt (by simp)).hasFDerivAt)
      (h7.1.differentiableAt (by simp)).hasFDerivAt
    have h10 := DFunLike.congr_fun (h9.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h8))
      (0, (k z).2)
    rwa [ContinuousLinearMap.comp_apply, h7.2, h5] at h10
  · have h5 : Tendsto (fun s => (s, (0 : Y))) (𝓝 p) (𝓝 (p, 0)) :=
      (Continuous.prodMk_left (0 : Y)).tendsto p
    filter_upwards [h.2, h5.eventually h1, h5.eventually h.1, h5.eventually h3,
      h5.eventually h2.eventually_nhds, h.eventually_fderiv_apply] with s h6 h7 h8 h9 h10 h11
    rw [h6.1] at h7
    refine ⟨h7, fun v => ?_⟩
    have h12 := HasFDerivAt.comp (g := e) (s, (0 : Y))
      (by rw [h7]; exact (h8.1.differentiableAt (by simp)).hasFDerivAt)
      (h9.differentiableAt (by simp)).hasFDerivAt
    have h13 := DFunLike.congr_fun (h12.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h10)) v
    rw [← (h11 _).1]
    exact congrArg Prod.snd h13

/-- Linearisations are unique. -/
theorem IsLinearisationAt.eventually_eq (h : IsLinearisationAt X e p)
    (h' : IsLinearisationAt X e' p) : ∀ᶠ q in 𝓝 (p, (0 : Y)), e q = e' q := by
  obtain ⟨k, -, hk', hk⟩ := h'.exists_inverse
  have he : Tendsto e (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    have h1 := h.1.self_of_nhds.1.continuousAt.tendsto
    rwa [h.2.self_of_nhds.1] at h1
  have hg : ∀ᶠ q in 𝓝 (p, (0 : Y)),
      HasFDerivAt (k ∘ e) ((fderiv ℝ k (e q)).comp (fderiv ℝ e q)) q := by
    filter_upwards [h.1, he.eventually hk'] with q h1 h2
    exact (h2.1.differentiableAt (by simp)).hasFDerivAt.comp q
      (h1.1.differentiableAt (by simp)).hasFDerivAt
  have h1 : Tendsto (fun q : P × Y => (q.1, (0 : Y))) (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    have hc : Continuous fun q : P × Y => (q.1, (0 : Y)) := by fun_prop
    exact hc.tendsto' _ _ rfl
  have h2 : Tendsto (Prod.fst : P × Y → P) (𝓝 (p, 0)) (𝓝 p) := continuous_fst.tendsto _
  have h3 := eventually_eq_of_radial (g := k ∘ e) (p := p) (by
    filter_upwards [h.1, he.eventually hk', hg] with q h1 h2 h3
    refine ⟨h2.1.comp q h1.1, ?_⟩
    rw [h3.fderiv, ContinuousLinearMap.comp_apply, h1.2, h2.2.2]
    rfl)
  filter_upwards [h3, h1.eventually hg, h2.eventually hk, h2.eventually h.2, he.eventually hk']
    with q h4 h5 h6 h7 h8
  rw [h5.fderiv, ContinuousLinearMap.comp_apply, h7.1, h6.2, h7.2, comp_apply, comp_apply, h7.1,
    h6.1] at h4
  rw [← h8.2.1, h4]

/-- Near a compact part of `P` a radial field is the radial field of `Y` up to higher order. -/
theorem exists_eq_of_isRadialAt {K : Set P} (hK : IsCompact K) (hX : ∀ p ∈ K, IsRadialAt X p) :
    ∃ (A : P × Y → Y →L[ℝ] P) (B : P × Y → Y →L[ℝ] Y →L[ℝ] Y), ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      ∀ p ∈ K, ∀ᶠ q in 𝓝 (p, 0), X q = (A q q.2, q.2 + B q q.2 q.2) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let U := interior {q : P × Y | ContDiffAt ℝ ∞ X q ∧ X (q.1, 0) = 0 ∧
    ∀ y, (fderiv ℝ X (q.1, 0) (0, y)).2 = y}
  have hKU : K ×ˢ {(0 : Y)} ⊆ U := by
    rintro ⟨p, y⟩ ⟨hp, rfl : y = 0⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(hX p hp).1, (continuous_fst.tendsto (p, (0 : Y))).eventually (hX p hp).2]
      with q h1 h2 using ⟨h1, h2⟩
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχC⟩ := Manifold.exists_contDiff_eq_one_near
    (hK.prod isCompact_singleton) isOpen_interior hKU
  have hC0 (q : P × Y) (hq : q ∉ C) : χ =ᶠ[𝓝 q] 0 := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hq] with z hz using hχC z hz
  let R : P × Y →L[ℝ] P × Y := (ContinuousLinearMap.inr ℝ P Y).comp (.snd ℝ P Y)
  let Z (q : P × Y) : P × Y := χ q • (X q - R q)
  have hZ : ContDiff ℝ ∞ Z := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ C
    · exact hχ.contDiffAt.smul ((interior_subset (hCU hq)).1.sub R.contDiff.contDiffAt)
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hC0 q hq] with z hz
      simp [Z, hz]
  have hZ0 (s : P) : Z (s, 0) = 0 := by
    by_cases hq : (s, (0 : Y)) ∈ C
    · simp [Z, R, (interior_subset (hCU hq)).2.1]
    · simp [Z, hχC _ hq]
  have hZ1 (s : P) (y : Y) : (fderiv ℝ Z (s, 0) (0, y)).2 = 0 := by
    by_cases hq : (s, (0 : Y)) ∈ C
    · have h1 := interior_subset (hCU hq)
      have h2 : HasFDerivAt Z _ (s, (0 : Y)) := (hχ.differentiable (by simp) _).hasFDerivAt.smul
        ((h1.1.differentiableAt (by simp)).hasFDerivAt.sub R.hasFDerivAt)
      rw [h2.fderiv]
      simp [R, h1.2.1, h1.2.2]
    · have h1 : Z =ᶠ[𝓝 (s, 0)] fun _ => 0 := by
        filter_upwards [hC0 _ hq] with z hz
        simp [Z, hz]
      rw [h1.fderiv_eq]
      simp
  obtain ⟨A, hA, hZA, hA0⟩ := exists_eq_apply hZ hZ0
  obtain ⟨B, hB, hAB, -⟩ := exists_eq_apply
    (f := fun q => (ContinuousLinearMap.snd ℝ P Y).comp (A q)) (contDiff_const.clm_comp hA)
    fun s => ContinuousLinearMap.ext fun y => by simp [hA0, hZ1]
  refine ⟨fun q => (ContinuousLinearMap.fst ℝ P Y).comp (A q), B, contDiff_const.clm_comp hA, hB,
    fun p hp => ?_⟩
  filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 (p, 0) ⟨hp, rfl⟩] with q hq
  have h1 : X q = R q + Z q := by simp [Z, hq]
  rw [h1, hZA, ← hAB]
  ext <;> simp [R]

/-- **Radial fields are linear in suitable coordinates**, near a compact set. -/
theorem exists_isLinearisationAt {K : Set P} (hK : IsCompact K) (hX : ∀ p ∈ K, IsRadialAt X p) :
    ∃ e, ∀ p ∈ K, IsLinearisationAt X e p := by
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_eq_of_isRadialAt hK hX
  obtain ⟨χ, hχ, -, hχ1, C, hC, -, hχC⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc.prod (hK.prod isCompact_singleton) : IsCompact (Icc (0 : ℝ) 1 ×ˢ K ×ˢ {(0 : Y)}))
    isOpen_univ (subset_univ _)
  -- the regular equation, cut off
  let F (z : ℝ × P × Y) : ℝ × P × Y :=
    (1, A (z.2.1, z.1 • z.2.2) z.2.2, B (z.2.1, z.1 • z.2.2) z.2.2 z.2.2)
  have hl : ContDiff ℝ ∞ fun z : ℝ × P × Y => (z.2.1, z.1 • z.2.2) := by fun_prop
  have hy : ContDiff ℝ ∞ fun z : ℝ × P × Y => z.2.2 := by fun_prop
  have hF : ContDiff ℝ ∞ F := contDiff_const.prodMk
    (((hA.comp hl).clm_apply hy).prodMk (((hB.comp hl).clm_apply hy).clm_apply hy))
  have hVs : HasCompactSupport (χ • F) := HasCompactSupport.intro hC fun z hz => by simp [hχC z hz]
  obtain ⟨L, -, hL, -⟩ := SmoothFlow.exists_lipschitzWith_bound ((hχ.smul hF).of_le (by simp)) hVs
  obtain ⟨Θ, hΘ, hΘ0, hΘd, -⟩ := SmoothFlow.exists_contDiff_flow (hχ.smul hF) hVs
  let γ (q : P × Y) (t : ℝ) : ℝ × P × Y := Θ t (0, q)
  have hγ : Continuous fun z : (P × Y) × ℝ => γ z.1 z.2 :=
    hΘ.continuous.comp (f := fun z : (P × Y) × ℝ => (z.2, (0 : ℝ), z.1)) (by fun_prop)
  have huniq {f : ℝ → ℝ × P × Y} {q : P × Y} (h0 : f 0 = (0, q))
      (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (F (f t)) t ∧ χ (f t) = 1) :
      ∀ t ∈ Icc (0 : ℝ) 1, γ q t = f t :=
    ODE_solution_unique (v := fun _ => χ • F) (fun _ => hL)
      (fun t _ => (hΘd t _).continuousAt.continuousWithinAt)
      (fun t _ => (hΘd t _).hasDerivWithinAt)
      (fun t ht => (hf t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => by
        have h := hf t ⟨ht.1, ht.2.le⟩
        exact (h.1.congr_deriv (by simp [h.2])).hasDerivWithinAt) ((hΘ0 _).trans h0.symm)
  -- dilations carry solutions to solutions
  have key (p : P) (hp : p ∈ K) : ∀ᶠ q in 𝓝 (p, (0 : Y)), ∀ v ∈ Icc (0 : ℝ) 1,
      (γ (q.1, v • q.2) 1).2 = ((γ q v).2.1, v • (γ q v).2.2) ∧
        HasDerivAt (γ q) (F (v, (γ q v).2)) v := by
    have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᶠ z in 𝓝 (t, p, (0 : Y)), χ z = 1 :=
      eventually_nhdsSet_iff_forall.1 hχ1 _ ⟨ht, hp, rfl⟩
    have h2 := huniq (f := fun t => (t, p, (0 : Y))) rfl fun t ht =>
      ⟨((hasDerivAt_id t).prodMk (hasDerivAt_const t (p, (0 : Y)))).congr_deriv
        (by simp [F, ← Prod.zero_eq_mk]),
        (h1 t ht).self_of_nhds⟩
    have h3 : ∀ᶠ q in 𝓝 (p, (0 : Y)), ∀ t ∈ Icc (0 : ℝ) 1, χ (γ q t) = 1 :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        (hγ.tendsto' ((p, 0), t) _ (h2 t ht)).eventually (h1 t ht)
    have h4 : ∀ᶠ q in 𝓝 (p, (0 : Y)), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        χ (z.1, (γ q (z.1 * z.2)).2.1, z.2 • (γ q (z.1 * z.2)).2.2) = 1 :=
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z hz => by
        have h5 : Continuous fun w : (P × Y) × ℝ × ℝ => γ w.1 (w.2.1 * w.2.2) :=
          hγ.comp (f := fun w : (P × Y) × ℝ × ℝ => (w.1, w.2.1 * w.2.2)) (by fun_prop)
        have h6 : Continuous fun w : (P × Y) × ℝ × ℝ =>
          (w.2.1, (γ w.1 (w.2.1 * w.2.2)).2.1, w.2.2 • (γ w.1 (w.2.1 * w.2.2)).2.2) := by fun_prop
        refine (h6.tendsto' ((p, 0), z) (z.1, p, 0) ?_).eventually (h1 _ hz.1)
        simp [h2 _ ⟨mul_nonneg hz.1.1 hz.2.1, mul_le_one₀ hz.1.2 hz.2.1 hz.2.2⟩]
    filter_upwards [h3, h4] with q h5 h6
    have h7 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (γ q) (F (γ q t)) t :=
      (hΘd t _).congr_deriv (by simp [γ, show χ (Θ t (0, q)) = 1 from h5 t ht])
    have h8 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (γ q t).1 = t := by
      have h9 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t => (γ q t).1 - t) 0 t :=
        (((ContinuousLinearMap.fst ℝ ℝ (P × Y)).hasFDerivAt.comp_hasDerivAt t (h7 t ht)).sub
          (hasDerivAt_id t)).congr_deriv (by simp [F])
      have h10 := constant_of_has_deriv_right_zero (a := 0) (b := 1)
        (fun t ht => (h9 t ht).continuousAt.continuousWithinAt)
        (fun t ht => (h9 t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) t ht
      simpa [γ, hΘ0, sub_eq_zero] using h10
    have h9 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ q t = (t, (γ q t).2) := Prod.ext (h8 t ht) rfl
    refine fun v hv => ⟨?_, h9 v hv ▸ h7 v hv⟩
    have h10 := huniq (f := fun t => (t, (γ q (t * v)).2.1, v • (γ q (t * v)).2.2))
      (q := (q.1, v • q.2)) ?_ ?_ 1 ⟨zero_le_one, le_rfl⟩
    · rw [h10, one_mul]
    · simp [γ, hΘ0]
    · intro t ht
      refine ⟨?_, h6 (t, v) ⟨ht, hv⟩⟩
      have htv : t * v ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hv.1, mul_le_one₀ ht.2 hv.1 hv.2⟩
      have h11 := (h7 _ htv).scomp t ((hasDerivAt_id t).mul_const v)
      have h12 := ((ContinuousLinearMap.snd ℝ ℝ (P × Y)).hasFDerivAt.comp_hasDerivAt t h11)
      refine ((hasDerivAt_id t).prodMk
        (((ContinuousLinearMap.fst ℝ P Y).hasFDerivAt.comp_hasDerivAt t h12).prodMk
          (((ContinuousLinearMap.snd ℝ P Y).hasFDerivAt.comp_hasDerivAt t h12).const_smul
            v))).congr_deriv ?_
      simp [F, h8 _ htv, mul_smul]
  let e (q : P × Y) : P × Y := (γ q 1).2
  have he : ContDiff ℝ ∞ e :=
    (hΘ.comp (f := fun q : P × Y => ((1 : ℝ), (0 : ℝ), q)) (by fun_prop)).snd
  have hγ0 (q : P × Y) : (γ q 0).2 = q := by simp [γ, hΘ0]
  have key' (p : P) (hp : p ∈ K) : ∀ᶠ q in 𝓝 (p, (0 : Y)), e (q.1, 0) = (q.1, 0) ∧
      fderiv ℝ e q (0, q.2) = (A (e q) (e q).2, (e q).2 + B (e q) (e q).2 (e q).2) ∧
        (fderiv ℝ e (q.1, 0) (0, q.2)).2 = q.2 := by
    filter_upwards [key p hp] with q hq
    have h1 (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : fderiv ℝ e (q.1, v • q.2) (0, q.2) =
        ((F (v, (γ q v).2)).2.1, v • (F (v, (γ q v).2)).2.2 + (γ q v).2.2) := by
      have h2 := (he.differentiable (by simp) (q.1, v • q.2)).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_const v q.1).prodMk ((hasDerivAt_id v).smul_const q.2))
      have h3 := (ContinuousLinearMap.snd ℝ ℝ (P × Y)).hasFDerivAt.comp_hasDerivAt v (hq v hv).2
      have h4 := ((ContinuousLinearMap.fst ℝ P Y).hasFDerivAt.comp_hasDerivAt v h3).prodMk
        ((hasDerivAt_id v).smul ((ContinuousLinearMap.snd ℝ P Y).hasFDerivAt.comp_hasDerivAt v h3))
      have h5 := (uniqueDiffOn_Icc zero_lt_one v hv).eq_deriv _ h2.hasDerivWithinAt
        (h4.hasDerivWithinAt.congr (fun v hv => (hq v hv).1) (hq v hv).1)
      simpa using h5
    refine ⟨?_, ?_, ?_⟩
    · simpa [hγ0] using (hq 0 ⟨le_rfl, zero_le_one⟩).1
    · have h2 := h1 1 ⟨zero_le_one, le_rfl⟩
      simpa [F, add_comm] using h2
    · have h2 := h1 0 ⟨le_rfl, zero_le_one⟩
      simpa [hγ0] using congrArg Prod.snd h2
  refine ⟨e, fun p hp => ?_⟩
  have h1 := (key' p hp).self_of_nhds.1
  refine ⟨?_, ?_⟩
  · filter_upwards [key' p hp, (he.continuous.tendsto' _ _ h1).eventually (hAB p hp)] with q h2 h3
    exact ⟨he.contDiffAt, h2.2.1.trans h3.symm⟩
  · have h2 : Tendsto (fun s => (s, (0 : Y))) (𝓝 p) (𝓝 (p, 0)) :=
      (Continuous.prodMk_left (0 : Y)).tendsto p
    filter_upwards [h2.eventually (key' p hp).eventually_nhds] with s h3
    refine ⟨h3.self_of_nhds.1, fun y => ?_⟩
    have h4 : Continuous fun r : ℝ => (s, r • y) := by fun_prop
    obtain ⟨r, h5, hr⟩ := (((h4.tendsto' 0 (s, 0) (by simp)).eventually h3).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
    have h6 : (fderiv ℝ e (s, 0) (0, r • y)).2 = r • y := h5.2.2
    rw [show ((0 : P), r • y) = r • ((0 : P), y) by simp, map_smul] at h6
    exact smul_right_injective Y hr.ne' h6

/-- A linearisation keeps the rays to which the field is tangent. -/
theorem IsLinearisationAt.eventually_mem_ray_iff {d : Y} (h : IsLinearisationAt X e p)
    (hX : IsRadialAt X p) (hd : d ≠ 0)
    (ht : ∀ᶠ q in 𝓝 (p, (0 : Y)), (∃ c : ℝ, 0 ≤ c ∧ q.2 = c • d) → ∃ c : ℝ, (X q).2 = c • d) :
    ∀ᶠ q in 𝓝 (p, (0 : Y)), (∃ c : ℝ, 0 ≤ c ∧ (e q).2 = c • d) ↔ ∃ c : ℝ, 0 ≤ c ∧ q.2 = c • d := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hd
  -- the field on the half-space
  let i : P × ℝ →L[ℝ] P × Y :=
    (ContinuousLinearMap.fst ℝ P ℝ).prod ((ContinuousLinearMap.snd ℝ P ℝ).smulRight d)
  let j : P × Y →L[ℝ] P × ℝ :=
    (ContinuousLinearMap.fst ℝ P Y).prod (ℓ.comp (ContinuousLinearMap.snd ℝ P Y))
  have hi (s : P) (c : ℝ) : i (s, c) = (s, c • d) := rfl
  have hij {w : P × Y} {c : ℝ} (hw : w.2 = c • d) : i (j w) = w ∧ (j w).2 = c := by
    have h1 : (j w).2 = c := (congrArg ℓ hw).trans (by simp [hℓ])
    exact ⟨Prod.ext rfl ((congrArg (· • d) h1).trans hw.symm), h1⟩
  have hi0 : Tendsto i (𝓝 (p, 0)) (𝓝 (p, 0)) := i.continuous.tendsto' _ _ (by simp [hi])
  have hi1 : Tendsto (fun s => (s, (0 : Y))) (𝓝 p) (𝓝 (p, 0)) :=
    (Continuous.prodMk_left (0 : Y)).tendsto p
  have hr : IsRadialAt (j ∘ X ∘ i) p := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hi0.eventually hX.1] with z hz
      exact j.contDiff.contDiffAt.comp z (hz.comp z i.contDiff.contDiffAt)
    · filter_upwards [hX.2, hi1.eventually hX.1] with s h1 h2
      refine ⟨by simp [hi, h1.1], fun c => ?_⟩
      have h3 : HasFDerivAt (X ∘ i) _ (s, (0 : ℝ)) := HasFDerivAt.comp (g := X) (s, (0 : ℝ))
        (by rw [hi, zero_smul]; exact (h2.differentiableAt (by simp)).hasFDerivAt) i.hasFDerivAt
      rw [(j.hasFDerivAt.comp (s, (0 : ℝ)) h3).fderiv]
      have h4 : (fderiv ℝ X (s, 0) (0, c • d)).2 = c • d := h1.2 _
      simp [i, j, h4, hℓ]
  obtain ⟨e₁, he₁⟩ := exists_isLinearisationAt (isCompact_singleton (x := p)) (by simpa using hr)
  replace he₁ := he₁ p rfl
  obtain ⟨k, hk, hk', hk0⟩ := h.exists_inverse
  obtain ⟨k₁, hk₁, hk₁', -⟩ := he₁.exists_inverse
  have het : Tendsto e (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    have h1 := h.1.self_of_nhds.1.continuousAt.tendsto
    rwa [h.2.self_of_nhds.1] at h1
  have he₁t : Tendsto e₁ (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    have h1 := he₁.1.self_of_nhds.1.continuousAt.tendsto
    rwa [he₁.2.self_of_nhds.1] at h1
  have hs : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), 0 ≤ (e₁ z).2 ↔ 0 ≤ z.2 := by
    have h1 := (he₁.1.self_of_nhds.1.hasStrictFDerivAt (by simp)).isLittleO.def
      (c := 1 / 2) (by norm_num)
    have h2 : Continuous fun z : P × ℝ => (z, z.1, (0 : ℝ)) := by fun_prop
    filter_upwards [(h2.tendsto' (p, 0) ((p, 0), p, 0) rfl).eventually h1,
      (continuous_fst.tendsto (p, (0 : ℝ))).eventually he₁.2] with z h3 h4
    have h5 := (norm_snd_le _).trans h3
    rw [Prod.snd_sub, Prod.snd_sub, (he₁.eventually_fderiv_apply.self_of_nhds _).1, h4.1] at h5
    have h6 : |(e₁ z).2 - z.2| ≤ 1 / 2 * |z.2| := by simpa [Prod.norm_def] using h5
    constructor
    · intro h7
      by_contra! h8
      rw [abs_of_neg h8] at h6
      linarith [le_abs_self ((e₁ z).2 - z.2)]
    · intro h7
      rw [abs_of_nonneg h7] at h6
      linarith [neg_abs_le ((e₁ z).2 - z.2)]
  have key : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), 0 ≤ z.2 → e (i z) = i (e₁ z) := by
    have hie : Tendsto (fun z => i (e₁ z)) (𝓝 (p, 0)) (𝓝 (p, 0)) := hi0.comp he₁t
    filter_upwards [eventually_forall_smul he₁.1, eventually_forall_smul (hie.eventually hk'),
      eventually_forall_smul (hie.eventually ht), eventually_forall_smul hs,
      (continuous_fst.tendsto (p, (0 : ℝ))).eventually hk0,
      (continuous_fst.tendsto (p, (0 : ℝ))).eventually he₁.2] with z h1 h2 h3 h4 h5 h6 hz
    have h7 := eq_of_smul_deriv (h := fun u => k (i (e₁ (z.1, u • z.2)))) (h' := fun u =>
      fderiv ℝ k (i (e₁ (z.1, u • z.2))) (i (fderiv ℝ e₁ (z.1, u • z.2) (0, z.2)))) ?_ ?_
    · have h8 := (h2 1 ⟨zero_le_one, one_le_two⟩).2.1
      have h9 : i (z.1, 0) = (z.1, 0) := by rw [hi, zero_smul]
      have h10 : (i (fderiv ℝ e₁ (z.1, 0) (0, z.2))).2 = z.2 • d := congrArg (· • d) (h6.2 z.2)
      simp only [one_smul, zero_smul, h6.1, h9, h5.1, h5.2, h10] at h7 h8
      rw [← h8, h7]
      rfl
    · intro u hu
      have hu' : u ∈ Icc (0 : ℝ) 2 := ⟨hu.1, hu.2.le⟩
      have h8 := ((h1 u hu').1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_const u z.1).prodMk ((hasDerivAt_id u).smul_const z.2))
      exact (((h2 u hu').1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
        (i.hasFDerivAt.comp_hasDerivAt u h8)).congr_deriv (by simp)
    · intro u hu
      have hu' : u ∈ Icc (0 : ℝ) 2 := ⟨hu.1, hu.2.le⟩
      obtain ⟨c, hc⟩ := h3 u hu' ⟨_, (h4 u hu').2 (mul_nonneg hu.1 hz), rfl⟩
      rw [← map_smul, ← map_smul, ← map_smul, Prod.smul_mk, smul_zero, (h1 u hu').2,
        ← (h2 u hu').2.2]
      exact congrArg _ (hij hc).1
  have hj0 : Tendsto j (𝓝 (p, 0)) (𝓝 (p, 0)) := j.continuous.tendsto' _ _ (by simp [j])
  have hk₁t : Tendsto k₁ (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    have h1 := hk₁'.self_of_nhds.1.continuousAt.tendsto
    rwa [← he₁.2.self_of_nhds.1, hk₁.self_of_nhds, he₁.2.self_of_nhds.1] at h1
  have hjt : Tendsto (fun q => j (e q)) (𝓝 (p, 0)) (𝓝 (p, 0)) := hj0.comp het
  have hkt : Tendsto (fun q => k₁ (j (e q))) (𝓝 (p, 0)) (𝓝 (p, 0)) := hk₁t.comp hjt
  have hit : Tendsto (fun q => i (k₁ (j (e q)))) (𝓝 (p, 0)) (𝓝 (p, 0)) := hi0.comp hkt
  filter_upwards [hj0.eventually key, hj0.eventually hs, hk, hjt.eventually hk₁',
    hkt.eventually key, hkt.eventually hs, hit.eventually hk] with q h1 h2 h3 h4 h5 h6 h7
  constructor
  · rintro ⟨c, hc, hec⟩
    have h8 := (hij hec).2
    rw [← h8, ← h4.2.1] at hc
    have h9 := h6.1 hc
    have h10 := h5 h9
    rw [h4.2.1, (hij hec).1] at h10
    rw [h10, h3] at h7
    exact ⟨_, h9, congrArg Prod.snd h7⟩
  · rintro ⟨c, hc, hqc⟩
    have h8 := (hij hqc).2
    rw [← h8] at hc
    refine ⟨_, h2.2 hc, ?_⟩
    rw [← (hij hqc).1, h1 hc]
    simp only [(hij hqc).1]
    rfl

end

end FoamBifolds
