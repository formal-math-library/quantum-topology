/-
One step of the flattening of a one-form.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Squeeze
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Insert

/-!
# One step of the flattening

Let `l` be a one-form whose differential vanishes in the direction of the tube `φ`, and let `l'` be
near to `l`, such that the differential of `l'` is that of `l` times a non-negative function off a
compact subset of the open set `W`.  If the ends of the tube lie in `W`, then `l'` can be changed a
little such that its differential vanishes also near the middle of the tube.

## Main definitions

* `FurtherProofs.TautFoliation.IsThinned l W l'`

## Main results

* `FurtherProofs.TautFoliation.IsThinned.exists_squeeze`
-/

open Canon Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A smooth cut-off function on the line which decreases away from zero. -/
theorem exists_lineCutoff {δ : ℝ} (hδ : 0 < δ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ s in 𝓝 0, χ s = 1) ∧ (∀ s, δ ≤ |s| → χ s = 0) ∧
      ∀ s, s * deriv χ s ≤ 0 := by
  refine ⟨fun s => Real.smoothTransition (2 - 2 * (s / δ) ^ 2), ?_, fun s => ?_, ?_, fun s hs => ?_,
    fun s => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · have h1 : ContinuousAt (fun s : ℝ => 2 - 2 * (s / δ) ^ 2) 0 := by fun_prop
    filter_upwards [h1.eventually (lt_mem_nhds (a := 1) (by norm_num))] with s hs
    exact Real.smoothTransition.one_of_one_le hs.le
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : 1 ≤ |s / δ| := by rwa [abs_div, abs_of_pos hδ, one_le_div hδ]
    have h2 : 1 ≤ (s / δ) ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ h1
    linarith
  · have h1 : HasDerivAt (fun s : ℝ => 2 - 2 * (s / δ) ^ 2) (-(4 * s / δ ^ 2)) s := by
      refine (((((hasDerivAt_id s).div_const δ).pow 2).const_mul 2).const_sub 2).congr_deriv ?_
      simp
      field_simp
      ring
    have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (2 - 2 * (s / δ) ^ 2) |>.hasDerivAt.comp s h1
    have h3 : deriv (fun s : ℝ => Real.smoothTransition (2 - 2 * (s / δ) ^ 2)) s = _ := h2.deriv
    rw [h3]
    have h4 : 0 ≤ deriv Real.smoothTransition (2 - 2 * (s / δ) ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h5 : s * (deriv Real.smoothTransition (2 - 2 * (s / δ) ^ 2) * -(4 * s / δ ^ 2)) =
        -(deriv Real.smoothTransition (2 - 2 * (s / δ) ^ 2) * (4 * s ^ 2 / δ ^ 2)) := by ring
    rw [h5, neg_nonpos]
    positivity

variable {M : Type*} [TopologicalSpace M]

/-- A small move to the side does not lead from a closed set out of a neighbourhood. -/
theorem exists_forall_side {φ : Space → M} (hφ : Continuous φ) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    {C C' : Set M} (hC : IsClosed C) (hC' : IsOpen C') (h : C ⊆ C') :
    ∃ δ > 0, ∀ q ∈ S, ∀ s s' : ℝ, |s| ≤ δ → |s'| ≤ δ → φ !₂[q.1, s', q.2] ∈ C →
      φ !₂[q.1, s, q.2] ∈ C' := by
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ q ∈ S, φ !₂[q.1, p.2, q.2] ∈ C → φ !₂[q.1, p.1, q.2] ∈ C' := by
    refine hS.eventually_forall_of_forall_eventually fun q _ => ?_
    have h2 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => φ !₂[z.2.1, z.1.1, z.2.2] :=
      hφ.comp (by fun_prop)
    have h3 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => φ !₂[z.2.1, z.1.2, z.2.2] :=
      hφ.comp (by fun_prop)
    by_cases hq : φ !₂[q.1, 0, q.2] ∈ C
    · exact (h2.continuousAt.eventually (hC'.mem_nhds (h hq))).mono fun z hz _ => hz
    · exact (h3.continuousAt (x := (0, q)).eventually (hC.isOpen_compl.mem_nhds hq)).mono
        fun z hz hz' => absurd hz' hz
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, half_pos hε, fun q hq s s' hs hs' => h2 (y := (s, s')) ?_ q hq⟩
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (max_le hs hs').trans_lt (half_lt_self hε)

/-- On a compact set an injective derivative bounds the vectors. -/
theorem exists_forall_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    (hf : ContDiff ℝ ∞ f) {B : Set Space} (hB : IsCompact B)
    (hi : ∀ y ∈ B, Function.Injective (fderiv ℝ f y)) :
    ∃ C > 0, ∀ y ∈ B, ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ f y v‖ := by
  have h1 : Continuous fun p : Space × Space => ‖fderiv ℝ f p.1 p.2‖ :=
    (((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd).norm
  rcases (B ×ˢ Metric.sphere (0 : Space) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun y hy v => ?_⟩
    by_contra! hv
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv
    refine h.le (⟨hy, ?_⟩ : (y, ‖v‖⁻¹ • v) ∈ B ×ˢ Metric.sphere (0 : Space) 1)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa)]
  · obtain ⟨p, hp, hmin⟩ := (hB.prod (isCompact_sphere _ _)).exists_isMinOn h h1.continuousOn
    have hm : 0 < ‖fderiv ℝ f p.1 p.2‖ := norm_pos_iff.2 fun h0 => by
      have h2 := hi p.1 hp.1 (h0.trans (map_zero _).symm)
      have h3 := mem_sphere_zero_iff_norm.1 hp.2
      rw [h2, norm_zero] at h3
      exact zero_ne_one h3
    refine ⟨‖fderiv ℝ f p.1 p.2‖⁻¹, inv_pos.2 hm, fun y hy v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have h2 : ‖fderiv ℝ f p.1 p.2‖ ≤ ‖fderiv ℝ f y (‖v‖⁻¹ • v)‖ :=
      hmin (a := (y, ‖v‖⁻¹ • v)) ⟨hy, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa)]⟩
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div,
      le_div_iff₀ (norm_pos_iff.2 hv)] at h2
    rwa [inv_mul_eq_div, le_div_iff₀' hm]

/-- The derivatives of a product of a function of the first and third coordinate with one of the
second. -/
theorem fderiv_cutoff {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (y : Space) :
    fderiv ℝ (fun y : Space => k (y 0, y 2) * χ (y 1)) y (EuclideanSpace.single 1 1) =
        k (y 0, y 2) * deriv χ (y 1) ∧
      fderiv ℝ (fun y : Space => k (y 0, y 2) * χ (y 1)) y (EuclideanSpace.single 2 1) =
        fderiv ℝ k (y 0, y 2) (0, 1) * χ (y 1) := by
  have h1 : ContDiff ℝ ∞ fun y : Space => k (y 0, y 2) * χ (y 1) :=
    (hk.comp (by fun_prop)).mul (hχ.comp (by fun_prop))
  have h2 := (h1.differentiable (by simp) y).hasFDerivAt
  constructor
  · have h3 : HasDerivAt (fun s : ℝ => k (y 0, y 2) * χ (y 1 + s))
        (k (y 0, y 2) * deriv χ (y 1)) 0 := by
      have h4 := (hχ.differentiable (by simp) (y 1)).hasDerivAt
      have h5 := HasDerivAt.comp (0 : ℝ) (h₂ := χ) (h := fun s : ℝ => y 1 + s)
        (by rw [add_zero]; exact h4) ((hasDerivAt_id (0 : ℝ)).const_add (y 1))
      exact (h5.congr_deriv (mul_one _)).const_mul _
    refine (h2.hasLineDerivAt _).unique (HasDerivAt.congr_of_eventuallyEq h3
      (.of_forall fun s => ?_))
    simp
  · have h3 : HasDerivAt (fun s : ℝ => k (y 0, y 2 + s) * χ (y 1))
        (fderiv ℝ k (y 0, y 2) (0, 1) * χ (y 1)) 0 := by
      have h4 : HasDerivAt (fun s : ℝ => k ((y 0, y 2) + s • (0, 1))) _ 0 :=
        (hk.differentiable (by simp) (y 0, y 2)).hasFDerivAt.hasLineDerivAt (0, 1)
      refine HasDerivAt.mul_const (h4.congr_of_eventuallyEq (.of_forall fun s => ?_)) _
      simp
    refine (h2.hasLineDerivAt _).unique (HasDerivAt.congr_of_eventuallyEq h3
      (.of_forall fun s => ?_))
    simp

variable [ChartedSpace Space M]

/-- Two-forms that are proportional in a chart are proportional. -/
theorem eq_smul_of_reading {Φ : OpenPartialHomeomorph Space M} (hΦ : Φ.MDifferentiable (𝓡 3) (𝓡 3))
    {σ σ' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {y : Space} (hy : y ∈ Φ.source) {u : ℝ}
    (h : ∀ v w : Space, reading Φ σ y ![v, w] = u * reading Φ σ' y ![v, w]) :
    σ (Φ y) = u • σ' (Φ y) := by
  ext m
  choose m' hm' using fun i => (hΦ.mfderiv_bijective hy).surjective (m i)
  have h2 : (fun i => mfderiv (𝓡 3) (𝓡 3) Φ y ((![m' 0, m' 1] : Fin 2 → Space) i)) = m := by
    funext j
    fin_cases j
    exacts [hm' 0, hm' 1]
  have h1 := h (m' 0) (m' 1)
  rw [reading_apply, reading_apply, h2] at h1
  exact h1

variable [IsManifold (𝓡 3) ∞ M]

/-- Off a compact subset of `W` the differential of `l'` is that of `l` times a non-negative
function. -/
structure IsThinned (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (W : Set M)
    (l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  isSmoothForm : Manifold.IsSmoothForm (𝓡 3) l'
  exists_eq_smul : ∃ K ⊆ W, IsCompact K ∧ ∀ p ∉ K, ∃ u : ℝ, 0 ≤ u ∧
    Manifold.extDeriv (𝓡 3) l' p = u • Manifold.extDeriv (𝓡 3) l p

/-- **One step of the flattening.** -/
theorem IsThinned.exists_squeeze [T2Space M] [CompactSpace M]
    {l l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {W : Set M} (h : IsThinned l W l')
    (hW : IsOpen W) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : M → E}
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hei : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    {Φ : OpenPartialHomeomorph Space M} (hΦ : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target)
    (hv : ∀ y v, reading Φ (Manifold.extDeriv (𝓡 3) l) y ![EuclideanSpace.single 2 1, v] = 0)
    {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hk1 : ∀ q, k q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    (hkΦ : ∀ q ∈ tsupport k, ∀ s ∈ Icc (-r) r, !₂[q.1, s, q.2] ∈ Φ.source)
    (hpos : ∀ q ∈ tsupport k, ∀ s ∈ Icc (-r) r,
      0 < density Φ (Manifold.extDeriv (𝓡 3) l) !₂[q.1, s, q.2])
    (hkW : ∀ q ∈ tsupport fun q => fderiv ℝ k q (0, 1), ∀ s ∈ Icc (-r) r, Φ !₂[q.1, s, q.2] ∈ W)
    {F : Set M} (hF : IsClosed F) (hFl : ∀ p ∈ F, ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l' q = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l'' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsThinned l W l'' ∧
      (∀ x (v : Space), |l'' x ![v] - l' x ![v]| ≤
        ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) ∧
      (∀ p ∈ F, ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l'' q = 0) ∧
      ∀ q, (∀ᶠ q' in 𝓝 q, k q' = 1) → Φ !₂[q.1, 0, q.2] ∉ W →
        ∀ᶠ p in 𝓝 (Φ !₂[q.1, 0, q.2]), Manifold.extDeriv (𝓡 3) l'' p = 0 := by
  obtain ⟨hl', K, hKW, hK, hKl⟩ := h
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Space M
  obtain ⟨K₁, hK₁, hKK₁, hK₁W⟩ := exists_compact_between hK hW hKW
  have hval : ∀ y : Space, (!₂[y 0, y 1, y 2] : Space) = y := fun y => by
    ext l
    fin_cases l <;> rfl
  -- the points near which `l'` is flat
  set O : Set M := {p | ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l' q = 0} with hO
  have hOo : IsOpen O := isOpen_setOfPred_eventually_nhds
  obtain ⟨F₁, hF₁, hFF₁, hF₁O⟩ := normal_exists_closure_subset hF hOo hFl
  set S := tsupport k
  have hS : IsCompact S := hkc
  obtain ⟨δ₁, hδ₁, hside₁⟩ := exists_forall_side hΦ.continuous hS hK.isClosed isOpen_interior hKK₁
  obtain ⟨δ₂, hδ₂, hside₂⟩ := exists_forall_side hΦ.continuous hS hOo.isClosed_compl
    isClosed_closure.isOpen_compl (compl_subset_compl.2 hF₁O)
  -- the tube
  set B : Set Space := (fun p : (ℝ × ℝ) × ℝ => !₂[p.1.1, p.2, p.1.2]) '' (S ×ˢ Icc (-r) r)
  have hB : IsCompact B := (hS.prod isCompact_Icc).image (by fun_prop)
  have hBΦ : B ⊆ Φ.source := by
    rintro _ ⟨p, hp, rfl⟩
    exact hkΦ p.1 hp.1 p.2 hp.2
  have hmd : Φ.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨hΦ.contMDiffOn.mdifferentiableOn (by simp), hΦ'.mdifferentiableOn (by simp)⟩
  have hvert : ∀ y, Φ y ∉ K → IsVerticalAt Φ (Manifold.extDeriv (𝓡 3) l') y := fun y hy => by
    filter_upwards [hΦ.continuous.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds hy)]
      with z hz v
    obtain ⟨u, -, hu⟩ := hKl _ hz
    have h1 := hv z v
    rw [reading_apply] at h1 ⊢
    rw [hu]
    exact (congrArg (u * ·) h1).trans (mul_zero u)
  -- the bounds
  have hf : ContDiff ℝ ∞ (e ∘ Φ) := (he.comp hΦ).contDiff
  have hfd : ∀ y (v : Space), fderiv ℝ (e ∘ Φ) y v =
      differential (𝓡 3) 𝓘(ℝ, E) e (Φ y) (mfderiv (𝓡 3) (𝓡 3) Φ y v) := fun y v => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (he.mdifferentiableAt (by simp))
      (hΦ.mdifferentiableAt (by simp))]
    rfl
  obtain ⟨C₂, hC₂, hC₂f⟩ := exists_forall_norm_le hf hB fun y hy v w hvw => by
    rw [hfd, hfd] at hvw
    exact (hmd.mfderiv_bijective (hBΦ hy)).injective (hei _ hvw)
  set ρ : Space → ℝ := density Φ (Manifold.extDeriv (𝓡 3) l') with hρdef
  have hρ : ContDiff ℝ ∞ ρ := contDiff_density hΦ hl'
  obtain ⟨C₁, hC₁⟩ := hB.exists_bound_of_continuousOn hρ.continuous.continuousOn
  -- the cut-off function
  obtain ⟨δ, hδ, hδ₁', hδ₂', hδr, hδε⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ r ∧
      |C₁| * δ * C₂ ≤ ε := by
    refine ⟨min (min δ₁ δ₂) (min r (ε / ((|C₁| + 1) * C₂))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h1 := (min_le_right (min δ₁ δ₂) (min r (ε / ((|C₁| + 1) * C₂)))).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    refine le_trans ?_ h1
    have h2 : 0 ≤ min (min δ₁ δ₂) (min r (ε / ((|C₁| + 1) * C₂))) := by positivity
    nlinarith [mul_nonneg h2 hC₂.le]
  obtain ⟨χ, hχ, hχ1, hχ0, hχδ, hχs⟩ := exists_lineCutoff hδ
  set c : Space → ℝ := fun y => k (y 0, y 2) * χ (y 1) with hcdef
  have hc : ContDiff ℝ ∞ c := (hk.comp (by fun_prop)).mul (hχ.comp (by fun_prop))
  have hcT : ∀ y ∈ tsupport c, (y 0, y 2) ∈ S ∧ |y 1| ≤ δ := by
    have h1 : IsClosed {y : Space | (y 0, y 2) ∈ S ∧ |y 1| ≤ δ} :=
      ((isClosed_tsupport k).preimage (f := fun y : Space => (y 0, y 2)) (by fun_prop)).inter
        (isClosed_le (f := fun y : Space => |y 1|) (by fun_prop) continuous_const)
    refine closure_minimal (fun y hy => ?_) h1
    refine ⟨subset_tsupport _ (left_ne_zero_of_mul hy), ?_⟩
    by_contra! h
    exact right_ne_zero_of_mul hy (hχδ _ h.le)
  have hTB : ∀ q ∈ S, ∀ s, |s| ≤ δ → !₂[q.1, s, q.2] ∈ B := fun q hq s hs =>
    ⟨(q, s), ⟨hq, abs_le.1 (hs.trans hδr)⟩, rfl⟩
  have hcB : tsupport c ⊆ B := fun y hy => hval y ▸ hTB _ (hcT y hy).1 _ (hcT y hy).2
  have hcc : HasCompactSupport c := hB.of_isClosed_subset (isClosed_tsupport c) hcB
  obtain ⟨l'', hl'', hoff, hon⟩ :=
    TautFoliation.exists_squeeze hΦ hl' rfl hΦ' hc hcc (hcB.trans hBΦ)
  have habs : ∀ {a r' : ℝ}, r' ∈ uIcc 0 a → |a| ≤ δ → |r'| ≤ δ := fun {a r'} hr' ha => by
    have h1 := abs_sub_left_of_mem_uIcc hr'
    rw [sub_zero, sub_zero] at h1
    exact h1.trans ha
  -- a side step does not lead into `K`
  have hsegK : ∀ {y : Space} {r' : ℝ}, (y 0, y 2) ∈ S → |y 1| ≤ δ → Φ y ∉ K₁ → r' ∈ uIcc 0 (y 1) →
      Φ !₂[y 0, r', y 2] ∉ K := fun {y r'} h1 h2 h3 h4 h5 => h3 (interior_subset (by
    have h6 := hside₁ _ h1 (y 1) r' (h2.trans hδ₁') ((habs h4 h2).trans hδ₁') h5
    rwa [hval] at h6))
  refine ⟨l'', ⟨hl'', K₁ ∪ (fun p : (ℝ × ℝ) × ℝ => Φ !₂[p.1.1, p.2, p.1.2]) ''
    ((tsupport fun q => fderiv ℝ k q (0, 1)) ×ˢ Icc (-r) r), ?_, ?_, fun p hp => ?_⟩,
    fun x v => ?_, fun p hp => ?_, fun q hq hqW => ?_⟩
  · rintro _ (h | ⟨p, hp, rfl⟩)
    exacts [hK₁W h, hkW p.1 hp.1 p.2 hp.2]
  · exact hK₁.union (((hkc.fderiv_apply (𝕜 := ℝ) (0, 1)).isCompact.prod isCompact_Icc).image
      (hΦ.continuous.comp (by fun_prop)))
  · by_cases hpc : p ∈ Φ '' tsupport c
    swap
    · obtain ⟨u, hu, h⟩ := hKl p fun h => hp (.inl (interior_subset (hKK₁ h)))
      exact ⟨u, hu, (hoff p hpc).2.trans h⟩
    obtain ⟨y, hy, rfl⟩ := hpc
    obtain ⟨h1, h2⟩ := hcT y hy
    have h3 : (y 0, y 2) ∉ tsupport fun q => fderiv ℝ k q (0, 1) := fun h =>
      hp (.inr ⟨((y 0, y 2), y 1), ⟨h, abs_le.1 (h2.trans hδr)⟩, congrArg Φ (hval y)⟩)
    have h4 : ∀ r' ∈ uIcc 0 (y 1), Φ !₂[y 0, r', y 2] ∉ K := fun r' =>
      hsegK h1 h2 fun h => hp (.inl h)
    have h5 := (hon y (hBΦ (hcB hy))).2 (by
      rw [(fderiv_cutoff hk hχ y).2, image_eq_zero_of_notMem_tsupport h3, zero_mul, zero_mul])
      fun r' hr' => hvert _ (h4 r' hr')
    have h6 : ∀ r' ∈ uIcc 0 (y 1), 0 ≤ ρ !₂[y 0, r', y 2] := fun r' hr' => by
      obtain ⟨u, hu, h⟩ := hKl _ (h4 r' hr')
      have h7 := hpos _ h1 r' (abs_le.1 ((habs hr' h2).trans hδr))
      rw [density, reading_apply] at h7
      rw [hρdef, density, reading_apply, h]
      exact mul_nonneg hu h7.le
    have h7 := hpos _ h1 (y 1) (abs_le.1 (h2.trans hδr))
    rw [hval] at h7
    have h8 : 0 ≤ ρ y := hval y ▸ h6 (y 1) right_mem_uIcc
    have h9 : c y ≤ 1 := mul_le_one₀ (hk1 _).2 (hχ1 _).1 (hχ1 _).2
    have h10 : fderiv ℝ c y (EuclideanSpace.single 1 1) * sideIntegral ρ y ≤ 0 := by
      rw [(fderiv_cutoff hk hχ y).1]
      rcases eq_or_ne (y 1) 0 with h | h
      · simp [sideIntegral, h]
      · refine le_of_mul_le_mul_right ?_ (sq_pos_of_ne_zero h)
        have h11 := mul_nonneg (hk1 (y 0, y 2)).1 (mul_nonneg_of_nonpos_of_nonpos (hχs (y 1))
          (neg_nonpos.2 (mul_sideIntegral_nonneg h6)))
        linarith
    refine ⟨(ρ y * (1 - c y) - fderiv ℝ c y (EuclideanSpace.single 1 1) * sideIntegral ρ y) /
      density Φ (Manifold.extDeriv (𝓡 3) l) y, div_nonneg ?_ h7.le,
        eq_smul_of_reading hmd (hBΦ (hcB hy)) fun v w => ?_⟩
    · linarith [mul_nonneg h8 (sub_nonneg.2 h9)]
    · rw [h5, apply_eq_mul_of_vertical (hv y) v w, ← density]
      field_simp
      ring
  · by_cases hx : x ∈ Φ '' tsupport c
    swap
    · rw [(hoff x hx).1, sub_self, abs_zero]
      positivity
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := hcT y hy
    obtain ⟨v, rfl⟩ : ∃ v' : Space, mfderiv (𝓡 3) (𝓡 3) Φ y v' = v :=
      (hmd.mfderiv_bijective (hBΦ (hcB hy))).surjective v
    have h3 := (hon y (hBΦ (hcB hy))).1 v
    have h4 : (fun i => mfderiv (𝓡 3) (𝓡 3) Φ y ((![v] : Fin 1 → Space) i)) =
        ![mfderiv (𝓡 3) (𝓡 3) Φ y v] := by
      funext j
      fin_cases j
      rfl
    rw [reading_apply, reading_apply, h4] at h3
    have h5 : |sideIntegral ρ y| ≤ |C₁| * δ := (abs_sideIntegral_le fun r' hr' =>
      (hC₁ _ (hTB _ h1 r' (habs hr' h2))).trans (le_abs_self _)).trans (by gcongr)
    have h6 : |c y| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hk1 _).1 (hχ1 _).1)]
      exact mul_le_one₀ (hk1 _).2 (hχ1 _).1 (hχ1 _).2
    have h7 := (PiLp.norm_apply_le v 0).trans (hC₂f y (hcB hy) v)
    rw [hfd, Real.norm_eq_abs] at h7
    rw [h3, add_sub_cancel_left, abs_mul, abs_mul]
    calc |c y| * |sideIntegral ρ y| * |v 0|
        ≤ 1 * (|C₁| * δ) * (C₂ * ‖differential (𝓡 3) 𝓘(ℝ, E) e (Φ y)
          (mfderiv (𝓡 3) (𝓡 3) Φ y v)‖) := by gcongr
      _ = |C₁| * δ * C₂ * ‖differential (𝓡 3) 𝓘(ℝ, E) e (Φ y)
          (mfderiv (𝓡 3) (𝓡 3) Φ y v)‖ := by ring
      _ ≤ _ := by gcongr
  · filter_upwards [hF₁.mem_nhds (hFF₁ hp)] with x hxF
    by_cases hx : x ∈ Φ '' tsupport c
    swap
    · rw [(hoff x hx).2]
      exact (hF₁O (subset_closure hxF)).self_of_nhds
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := hcT y hy
    have h3 : ∀ r' ∈ uIcc 0 (y 1), Φ !₂[y 0, r', y 2] ∈ O := fun r' hr' => by
      by_contra h
      have h4 := hside₂ _ h1 (y 1) r' (h2.trans hδ₂') ((habs hr' h2).trans hδ₂') h
      rw [hval] at h4
      exact h4 (subset_closure hxF)
    have h4 : sideIntegral ρ y = 0 := by
      have h5 := abs_sideIntegral_le (ρ := ρ) (y := y) (C := 0) fun r' hr' => by
        rw [hρdef, density, reading_apply, (h3 r' hr').self_of_nhds]
        simp
      rwa [zero_mul, abs_nonpos_iff] at h5
    have h5 := (hon y (hBΦ (hcB hy))).2 (by rw [← hρdef, h4, mul_zero]) fun r' hr' => by
      filter_upwards [hΦ.continuous.continuousAt.eventually (h3 r' hr')] with z hz v
      rw [reading_apply, hz]
      rfl
    rw [← zero_smul ℝ (Manifold.extDeriv (𝓡 3) l (Φ y))]
    refine eq_smul_of_reading hmd (hBΦ (hcB hy)) fun v w => ?_
    have h6 := (h3 (y 1) right_mem_uIcc).self_of_nhds
    rw [hval] at h6
    rw [h5, ← hρdef, h4, hρdef, density, reading_apply, h6]
    simp
  · set y₀ : Space := !₂[q.1, 0, q.2]
    have hqS : q ∈ S := subset_tsupport _ (by simp [hq.self_of_nhds])
    have hy₀ : y₀ ∈ Φ.source := hBΦ (hTB q hqS 0 (by simpa using hδ.le))
    rw [← Φ.map_nhds_eq hy₀, eventually_map]
    have h1 : ContinuousAt (fun y : Space => (y 0, y 2)) y₀ := by fun_prop
    have h2 : ContinuousAt (fun y : Space => y 1) y₀ := by fun_prop
    have h3 : ∀ᶠ y : Space in 𝓝 y₀, |y 1| < δ :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [y₀] using hδ)
    have h4 := hΦ.continuous.continuousAt.eventually (hK₁.isClosed.isOpen_compl.mem_nhds
      fun h => hqW (hK₁W h))
    filter_upwards [h1.eventually (eventually_eventually_nhds.2 hq),
      h2.eventually (eventually_eventually_nhds.2 hχ0), h3, h4, Φ.open_source.mem_nhds hy₀]
      with y h1 h2 h3 h4 h5
    have h6 : (y 0, y 2) ∈ S :=
      subset_tsupport _ (by simp [h1.self_of_nhds])
    have h7 : fderiv ℝ k (y 0, y 2) (0, 1) = 0 := by
      rw [EventuallyEq.fderiv_eq (f := fun _ => 1) h1, fderiv_fun_const]
      rfl
    have h8 : deriv χ (y 1) = 0 := by
      rw [EventuallyEq.deriv_eq (f := fun _ => 1) h2, deriv_const]
    have h9 : c y = 1 := by
      rw [hcdef]
      simp only
      rw [h1.self_of_nhds, h2.self_of_nhds, one_mul]
    rw [← zero_smul ℝ (Manifold.extDeriv (𝓡 3) l (Φ y))]
    refine eq_smul_of_reading hmd h5 fun v w => ?_
    rw [(hon y h5).2 (by rw [(fderiv_cutoff hk hχ y).2, h7, zero_mul, zero_mul])
      fun r' hr' => hvert _ (hsegK h6 h3.le h4 hr'), (fderiv_cutoff hk hχ y).1, h8, h9]
    simp

end FurtherProofs.TautFoliation

end
