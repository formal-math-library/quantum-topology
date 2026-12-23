import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Coordinates
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Tube
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchStep
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox

/-!
# Pushing the stable set of a linear zero

In a linear chart of index `j` at a critical point `b` a small change of a pseudo-gradient,
supported above a height `m < f b`, makes every orbit that tends to `b` pass, below `m`, through a
point of the chart with a prescribed small tube invariant.  The change works for every
pseudo-gradient linear in the chart at once.

## Main results

* `flow_eq_tubeCurve`: the flow of a corrected field follows the bent orbit;
* `exists_stableSet_push`: the push, which shifts the invariant by the given vector.
-/

noncomputable section

open Set Filter Metric Function Real Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace HandleCalculus.GeneralPosition

variable {n j : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X W : M → EuclideanSpace ℝ (Fin n)} {ψ : ℝ → M → M} {b : M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [IsManifold (𝓡 n) ∞ M] in
/-- In a linear chart the field reads as the linear field. -/
theorem differential_eq_linField (hc : IsLinearChart X b j e) {x : M} (hx : x ∈ e.source) :
    differential (𝓡 n) (𝓡 n) e x (X x) = linField j (e x) := by
  ext l
  rw [hc.differential_apply x hx l, linField_apply]

variable [T2Space M]

/-- The flow of a corrected field follows the bent orbit through its point, and near it adds a
growing unstable vector. -/
theorem flow_eq_tubeCurve (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M))
    (hψ : IsFlowOf ψ W) {r x₀ x₁ x₂ δ : ℝ} {s v : EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr : coordBox r ⊆ e.target) (h01 : x₀ < x₁) (h0 : 0 < x₀) (h12 : x₁ ≤ x₂)
    (h2r : 2 * x₂ ≤ r) (hδ : 0 < δ) (hs : stablePart j s = s) (hs1 : ‖s‖ = 1)
    (hv : stablePart j v = 0) (hc : stablePart j c = 0)
    {T : ℝ} (hvδ : ‖v‖ / x₀ + exp (T + 1) * ‖c‖ ≤ δ / 2)
    (hvr : ‖v‖ / x₀ + exp (T + 1) * ‖c‖ ≤ r)
    (hWw : ∀ z ∈ e.source, differential (𝓡 n) (𝓡 n) e z (W z) = linField j (e z) + w (e z))
    (hw : ∀ y, w y = tubePush j x₀ x₁ hδ v y) (hT : 0 ≤ T) (hT₀ : x₂ * exp (-T) ≤ x₀) :
    ψ T (e.symm (x₂ • s + x₂⁻¹ • v + c)) = e.symm ((x₂ * exp (-T)) • s + exp T • c) := by
  have hx2 : 0 < x₂ := by linarith
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hle : ∀ t ≤ T + 1, exp t * ‖c‖ ≤ exp (T + 1) * ‖c‖ := fun t ht =>
    mul_le_mul_of_nonneg_right (exp_le_exp.2 ht) (norm_nonneg _)
  set γ := fun t => tubeCurve x₀ x₁ x₂ s v t + exp t • c
  have hmem : ∀ t ∈ Icc (-log 2) (T + 1), γ t ∈ coordBox r := fun t ht l => by
    refine (abs_apply_le (j := j) _ l).trans (max_le ?_ ?_)
    · rw [map_add, map_smul, hc, smul_zero, add_zero, stablePart_tubeCurve hs hv, norm_smul, hs1,
        mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hx2 (exp_pos _))]
      have : exp (-t) ≤ 2 :=
        (exp_le_exp.2 (by linarith [ht.1] : -t ≤ log 2)).trans_eq (exp_log two_pos)
      nlinarith
    · rw [map_add, map_smul, unstablePart_eq_self hc, unstablePart_tubeCurve hs hv]
      refine ((norm_add_le _ _).trans
        (add_le_add (norm_ramp_div_smul_le h01 h0 hx2 t) ?_)).trans hvr
      rw [norm_smul, Real.norm_eq_abs, abs_exp]
      exact hle t ht.2
  have hint : IsMIntegralCurveOn (I := 𝓡 n) (fun t => e.symm (γ t))
      (fun z => W z) (Ioo (-log 2) (T + 1)) := by
    refine isMIntegralCurveOn_symm_comp he (W := fun y => linField j y + w y)
      (fun t ht => hr (hmem t (Ioo_subset_Icc_self ht))) (fun t ht => ?_) fun t ht => ?_
    · have hm := hr (hmem t (Ioo_subset_Icc_self ht))
      rw [hWw _ (e.map_target hm), e.right_inv hm]
    · rw [hw]
      exact (hasDerivAt_tubeCurve_add hs hs1 hv hc h01 h0 hx2 hδ t
        ((add_le_add le_rfl (hle t ht.2.le)).trans hvδ)).hasDerivWithinAt
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 n) (t₀ := 0)
    ⟨by linarith, by linarith⟩ (hW.of_le (by simp))
    ((hψ.isIntegralCurve (e.symm (x₂ • s + x₂⁻¹ • v + c))).isMIntegralCurveOn _) hint
    (by simp only [γ]; rw [hψ.map_zero, tubeCurve_zero h01 h12, exp_zero, one_smul])
    (show T ∈ Ioo (-log 2) (T + 1) from ⟨by linarith, by linarith⟩)
  refine h.trans (congrArg e.symm ?_)
  simp only [γ]
  rw [tubeCurve_of_le h01 hT₀]

/-- A small change of the field in the chart, above the height `m` of `f`, after which every
orbit into `b` passes below `m` through a point of a sphere with the tube invariant `β`; an orbit
through a nearby point reaches the linear region with the invariant less `β`.  For each of
finitely many functions it keeps all their pseudo-gradients linear in the chart.  The change is
linear in `β`. -/
theorem exists_stableSet_push (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hc : IsLinearChart X b j e) {r m : ℝ} (hr0 : 0 < r) (hrt : coordBox r ⊆ e.target)
    (hm1 : ∀ y, unstablePart j y = 0 → ‖y‖ = r / 4 → f (e.symm y) < m) (hm2 : m < f b)
    {κ : Type*} [Finite κ] {G : κ → M → ℝ} (hG : ∀ l, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (G l))
    (hGc : ∀ l, ∃ Z, IsPseudoGradient (G l) Z ∧ IsLinearChart Z b j e) :
    ∃ η, 0 < η ∧ ∃ K : Set M, IsCompact K ∧ K ⊆ e.source ∧ b ∉ K ∧ (∀ z ∈ K, m < f z) ∧
      ∃ Q : EuclideanSpace ℝ {l : Fin n // j ≤ (l : ℕ)} →ₗ[ℝ] M → EuclideanSpace ℝ (Fin n),
        (∀ β, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
          fun x => (⟨x, Q β x⟩ : TangentBundle (𝓡 n) M)) ∧
        (∀ β, ∀ z ∉ K, Q β z = 0) ∧
        ∀ β, ‖β‖ < η →
          (∀ l Z, IsPseudoGradient (G l) Z → IsLinearChart Z b j e →
            IsPseudoGradient (G l) fun x => Z x + Q β x) ∧
          (∀ (Z W : M → EuclideanSpace ℝ (Fin n)) (ψ : ℝ → M → M), IsLinearChart Z b j e →
            ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) →
            IsFlowOf ψ W → (∀ z ∈ e.source, W z = Z z + Q β z) →
            ∀ x, x ≠ b → Tendsto (fun t => ψ t x) atTop (𝓝 b) →
              ∃ T y, y ∈ coordBox (r / 2) ∧ ‖stablePart j y‖ = r / 4 ∧
                coordProj _ (tubeInvariant j y) = β ∧ ψ T x = e.symm y ∧ f (e.symm y) < m) ∧
          ∃ T₀, ∀ T ≥ T₀, ∀ y₀, ‖stablePart j y₀‖ = r / 4 →
            coordProj _ (tubeInvariant j y₀) = β →
            ∀ᶠ y in 𝓝 y₀, ∀ (Z W : M → EuclideanSpace ℝ (Fin n)) (ψ : ℝ → M → M),
              IsLinearChart Z b j e →
              ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) →
              IsFlowOf ψ W → (∀ z ∈ e.source, W z = Z z + Q β z) →
              ∃ y' ∈ coordBox r, ψ T (e.symm y) = e.symm y' ∧
                stablePart j y' = exp (-T) • stablePart j y ∧
                tubeInvariant j y' = tubeInvariant j y - coordIncl _ β := by
  set E := EuclideanSpace ℝ (Fin n)
  have hz0 : (0 : E) ∈ e.target := hc.map_center ▸ e.map_source hc.mem_source
  have hsymm0 : e.symm 0 = b := by rw [← hc.map_center, e.left_inv hc.mem_source]
  set x₂ := r / 4 with hx₂
  have hx₂0 : 0 < x₂ := by linarith
  obtain ⟨r₁, hr₁, hr₁m⟩ := exists_coordBox_subset
    (((hf.continuous.continuousAt).comp (e.continuousAt_symm hz0)).preimage_mem_nhds
      (Ioi_mem_nhds (show m < (f ∘ e.symm) 0 by simpa [hsymm0] using hm2)))
  set x₁ := min r₁ (x₂ / 2)
  set x₀ := x₁ / 2 with hx₀
  have hx₁0 : 0 < x₁ := lt_min hr₁ (half_pos hx₂0)
  have hx₁h : x₁ ≤ x₂ / 2 := min_le_right _ _
  have hx₁2 : x₁ ≤ x₂ := by linarith
  have hx₀0 : 0 < x₀ := half_pos hx₁0
  have hx01 : x₀ < x₁ := half_lt_self hx₁0
  have hδ : 0 < x₁ := hx₁0
  set B : Set E := tubeShell j x₀ x₁ x₁ with hB
  have hBbox : B ⊆ coordBox x₁ := fun y hy l =>
    (abs_apply_le (j := j) y l).trans (max_le hy.1.2 hy.2)
  have hBr : B ⊆ coordBox r := fun y hy l => (hBbox hy l).trans (by linarith)
  have hKt : B ⊆ e.target := hBr.trans hrt
  have hBm : ∀ y ∈ B, m < f (e.symm y) := fun y hy =>
    hr₁m fun l => (hBbox hy l).trans (min_le_left _ _)
  have hBc : IsCompact B := isCompact_tubeShell
  have hbB : b ∉ e.symm '' B := fun ⟨y, hy, hh⟩ => by
    have h0 : y = 0 := by rw [← e.right_inv (hKt hy), hh, hc.map_center]
    have := hy.1.1
    rw [h0, map_zero, norm_zero] at this
    linarith
  have hBs : e.symm '' B ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hKt hy)
  have hcrit : ∀ l, ∀ z ∈ e.symm '' B, ¬IsCriticalPoint (𝓡 n) (G l) z := fun l z hz hzc => by
    obtain ⟨Z, hZ, hcZ⟩ := hGc l
    exact hbB ((hcZ.eq_zero_iff (hBs hz)).1 (hZ.eq_zero z hzc) ▸ hz)
  have hgs : ∀ l, ContDiffOn ℝ ∞ (G l ∘ e.symm) e.target := fun l =>
    ((hG l).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas)).contDiffOn
  have hdf : ∀ l, ∀ z ∈ e.source, ∀ v, differential (𝓡 n) 𝓘(ℝ, ℝ) (G l) z v =
      fderiv ℝ (G l ∘ e.symm) (e z) (differential (𝓡 n) (𝓡 n) e z v) := fun l z hz =>
    differential_apply_of_eq_comp hc.mem_atlas hz
      (((hgs l).differentiableOn (by simp)).differentiableAt
        (e.open_target.mem_nhds (e.map_source hz)))
      fun y hy => congrArg (G l) (e.left_inv hy).symm
  obtain ⟨C, hC0, hC⟩ := exists_norm_tubePush_le (n := n) hx01
  -- the points with small invariant over the sphere of radius `x₂` lie below `m`
  set S : Set E := {y | unstablePart j y = 0 ∧ ‖y‖ = x₂}
  have hSc : IsCompact S := (isCompact_sphere (0 : E) x₂).of_isClosed_subset
    ((isClosed_eq (unstablePart j).continuous continuous_const).inter
      (isClosed_eq continuous_norm continuous_const))
    fun y hy => mem_sphere_zero_iff_norm.2 hy.2
  have hlow : ∀ᶠ v in 𝓝 (0 : E), ∀ y ∈ S, f (e.symm (y + x₂⁻¹ • v)) < m := by
    refine hSc.eventually_forall_of_forall_eventually
      (P := fun v y => f (e.symm (y + x₂⁻¹ • v)) < m) fun y hy => ?_
    have hyr : y ∈ coordBox r := fun l =>
      (PiLp.norm_apply_le y l).trans (by rw [hy.2, hx₂]; linarith)
    have hcont : ContinuousAt (fun q : E × E => f (e.symm (q.2 + x₂⁻¹ • q.1))) (0, y) :=
      (hf.continuous.continuousAt).comp ((e.continuousAt_symm (by simpa using hrt hyr)).comp
        (continuous_snd.add (continuous_fst.const_smul x₂⁻¹)).continuousAt)
    exact hcont.eventually (gt_mem_nhds (by simpa using hm1 y hy.1 hy.2))
  obtain ⟨η₁, hη₁, hη₁m⟩ := Metric.eventually_nhds_iff.1 hlow
  -- the change is small against the rate of each function on the support
  have hrate : ∀ l, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ v : E, ‖v‖ ≤ η → ∀ y ∈ B,
      |fderiv ℝ (G l ∘ e.symm) y (tubePush j x₀ x₁ hδ v y)| <
        fderiv ℝ (G l ∘ e.symm) y (linField j y) := fun l => by
    have hg' : ContinuousOn (fderiv ℝ (G l ∘ e.symm)) B :=
      ((hgs l).continuousOn_fderiv_of_isOpen e.open_target (by simp)).mono fun y hy => hKt hy
    obtain ⟨c, hc0, hc'⟩ : ∃ c, 0 < c ∧ ∀ y ∈ B,
        c ≤ fderiv ℝ (G l ∘ e.symm) y (linField j y) := by
      refine hBc.exists_forall_le' (hg'.clm_apply (contDiff_linField j).continuous.continuousOn)
        fun y hy => ?_
      obtain ⟨Z, hZ, hcZ⟩ := hGc l
      have := hZ.pos _ (hcrit l _ (mem_image_of_mem _ hy))
      rwa [hdf l _ (e.map_target (hKt hy)), differential_eq_linField hcZ (e.map_target (hKt hy)),
        e.right_inv (hKt hy)] at this
    obtain ⟨L, hL⟩ := hBc.exists_bound_of_continuousOn hg'
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), max L 0 * C * η < c :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
        |>.eventually (eventually_lt_nhds hc0)
    refine hev.mono fun η hη v hv y hy => ?_
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hη (hc' y hy))
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul ((hL y hy).trans (le_max_left _ _)) ((hC j hδ v y).trans ?_)
      (norm_nonneg _) (le_max_right _ _)
    gcongr
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η, 0 < η ∧ η < η₁ ∧ η / x₀ ≤ x₁ / 4 ∧
      ∀ l, ∀ v : E, ‖v‖ ≤ η → ∀ y ∈ B,
        |fderiv ℝ (G l ∘ e.symm) y (tubePush j x₀ x₁ hδ v y)| <
          fderiv ℝ (G l ∘ e.symm) y (linField j y) := by
    have hev₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < η₁ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη₁)
    have hev₂ : ∀ᶠ η in 𝓝[>] (0 : ℝ), η / x₀ ≤ x₁ / 4 :=
      ((continuous_id.div_const x₀).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
        |>.eventually (eventually_le_nhds (by positivity))
    exact (eventually_mem_nhdsWithin.and (hev₁.and (hev₂.and (eventually_all.2 hrate)))).exists
  have hw0' : ∀ v, ∀ y ∉ B, tubePush j x₀ x₁ hδ v y = 0 := fun v y hy => tubePush_eq_zero hx01 hδ hy
  let Q : EuclideanSpace ℝ {l : Fin n // j ≤ (l : ℕ)} →ₗ[ℝ] M → E :=
    { toFun := fun β => chartPush e (tubePush j x₀ x₁ hδ (coordIncl _ β))
      map_add' := fun β β' => by
        funext x
        simp only [Pi.add_apply, chartPush, tubePush, map_add, smul_add]
        split_ifs <;> simp
      map_smul' := fun t β => by
        funext x
        simp only [Pi.smul_apply, RingHom.id_apply, chartPush, tubePush, map_smul]
        split_ifs
        · exact smul_comm _ _ _
        · rw [smul_zero] }
  refine ⟨η, hη0, e.symm '' B, hBc.image_of_continuousOn (e.continuousOn_symm.mono hKt), hBs, hbB,
    fun z ⟨y, hy, hyz⟩ => hyz ▸ hBm y hy, Q,
    fun β => contMDiff_chartPush hc.mem_atlas (contDiff_tubePush hx₀0 hx01 hδ) hKt hBc (hw0' _),
    fun β z hz => chartPush_eq_zero (hw0' _) hz, fun β hβ => ?_⟩
  set v : E := coordIncl _ β with hv_def
  have hv : stablePart j v = 0 := by
    ext l
    by_cases h : (l : ℕ) < j
    · simp [hv_def, h, not_le.2 h]
    · simp [h]
  have hvn : ‖v‖ = ‖β‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => j ≤ (l : ℕ))]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun l : Fin n => ¬j ≤ (l : ℕ))
      fun l hl => by simp [hv_def, (Finset.mem_filter.1 hl).2], add_zero,
      Finset.sum_subtype _ (p := fun l : Fin n => j ≤ (l : ℕ)) (by simp)]
    exact Finset.sum_congr rfl fun l _ => by simp [hv_def, l.2]
  have hvx4 : ‖v‖ / x₀ ≤ x₁ / 4 := by
    rw [hvn]
    exact le_trans (by gcongr) hη2
  have hvx : ‖v‖ / x₀ ≤ x₁ / 2 := hvx4.trans (by linarith)
  set w := tubePush j x₀ x₁ hδ v
  have hw0 : ∀ y ∉ B, w y = 0 := fun y hy => tubePush_eq_zero hx01 hδ hy
  have hQ0 : ∀ z ∉ e.symm '' B, chartPush e w z = 0 := fun z hz => chartPush_eq_zero hw0 hz
  have hQs := contMDiff_chartPush hc.mem_atlas (contDiff_tubePush hx₀0 hx01 hδ) hKt hBc hw0
  rw [show Q β = chartPush e w from rfl]
  refine ⟨fun l Z hZ hcZ => ?_, ?_⟩
  · refine ⟨hZ.contMDiff_field.add_section hQs, fun p hp => ?_, fun z hz => ?_⟩
    · rw [hZ.eq_zero p hp, hQ0 p fun h => hcrit l p h hp, add_zero]
    · rw [map_add]
      by_cases hzB : z ∈ e.symm '' B
      · obtain ⟨y, hy, rfl⟩ := hzB
        have hys := e.map_target (hKt hy)
        rw [hdf l _ hys, hdf l _ hys, differential_chartPush hc.mem_atlas w hys,
          differential_eq_linField hcZ hys, e.right_inv (hKt hy)]
        have hsmall : |fderiv ℝ (G l ∘ e.symm) y (w y)| <
            fderiv ℝ (G l ∘ e.symm) y (linField j y) :=
          hη3 l v (by rw [hvn]; exact hβ.le) y hy
        linarith [neg_abs_le (fderiv ℝ (G l ∘ e.symm) y (w y))]
      · rw [hQ0 z hzB, map_zero, add_zero]
        exact hZ.pos z hz
  have hWw : ∀ {Z W : M → E}, IsLinearChart Z b j e →
      (∀ z ∈ e.source, W z = Z z + chartPush e w z) → ∀ z ∈ e.source,
      differential (𝓡 n) (𝓡 n) e z (W z) = linField j (e z) + w (e z) :=
    fun {Z W} hcZ hWe z hz => by
      rw [hWe z hz, map_add, differential_eq_linField hcZ hz,
        differential_chartPush hc.mem_atlas w hz]
  refine ⟨fun Z W ψ hcZ hW hψ hWe x hxb hx => ?_, log (r / x₀), fun T hT₀ y₀ hy₀ hyβ => ?_⟩
  swap
  · have hlr : x₀ ≤ r := by linarith
    have hT : 0 ≤ T := (log_nonneg ((one_le_div hx₀0).2 hlr)).trans hT₀
    have hTr : r * exp (-T) ≤ x₀ := by
      have h1 : r / x₀ ≤ exp T := (le_exp_log _).trans (exp_le_exp.2 hT₀)
      rw [div_le_iff₀ hx₀0] at h1
      rw [exp_neg, mul_inv_le_iff₀ (exp_pos T)]
      linarith
    have hyu : ‖stablePart j y₀‖ • unstablePart j y₀ = v := by
      rw [hv_def, ← hyβ, coordIncl_coordProj fun l hl => by simp [tubeInvariant, not_le.1 hl]]
      rfl
    set c : E → E := fun y => unstablePart j y - ‖stablePart j y‖⁻¹ • v
    have hc0 : c y₀ = 0 := by
      simp only [c]
      rw [← hyu, smul_smul, inv_mul_cancel₀ (by rw [hy₀]; positivity), one_smul, sub_self]
    have hnorm : ContinuousAt (fun y => ‖stablePart j y‖) y₀ :=
      (continuous_norm.comp (stablePart j).continuous).continuousAt
    have hcc : ContinuousAt c y₀ := (unstablePart j).continuous.continuousAt.sub
      ((hnorm.inv₀ (by rw [hy₀]; positivity)).smul continuousAt_const)
    have hsmall : ∀ᶠ y in 𝓝 y₀, exp (T + 1) * ‖c y‖ ≤ x₁ / 4 := by
      refine (continuousAt_const.mul hcc.norm).eventually (eventually_le_nhds ?_)
      simp only [Pi.mul_apply, hc0, norm_zero, mul_zero]
      positivity
    filter_upwards [hsmall, hnorm.eventually
      (Ioo_mem_nhds (a := x₂ / 2) (b := 2 * x₂) (by simp only [hy₀]; linarith)
        (by simp only [hy₀]; linarith))] with y hy' ⟨hy1, hy2⟩
    intro Z W ψ hcZ hW hψ hWe
    have hy : exp (T + 1) * ‖c y‖ ≤ x₁ / 4 := hy'
    set x' := ‖stablePart j y‖
    have hx' : 0 < x' := by linarith
    set s := x'⁻¹ • stablePart j y
    have hs : stablePart j s = s := by rw [map_smul, stablePart_stablePart]
    have hs1 : ‖s‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hx')
    have hcs : stablePart j (c y) = 0 := by simp [c, stablePart_unstablePart, hv]
    have he : x' • s + x'⁻¹ • v + c y = y := by
      simp only [s, c]
      rw [smul_inv_smul₀ hx'.ne', add_assoc, add_sub_cancel]
      exact stablePart_add_unstablePart y
    have hflow := flow_eq_tubeCurve (x₂ := x') hc.mem_atlas hW hψ hrt hx01 hx₀0 (by linarith)
      (by linarith) hδ hs hs1 hv hcs (T := T) (by linarith) (by linarith) (hWw hcZ hWe)
      (fun _ => rfl) hT
      ((mul_le_mul_of_nonneg_right (by linarith : x' ≤ r) (exp_pos _).le).trans hTr)
    rw [he] at hflow
    have hst : stablePart j ((x' * exp (-T)) • s + exp T • c y) = exp (-T) • stablePart j y := by
      have h0 : stablePart j (exp T • c y) = 0 := by rw [map_smul, hcs, smul_zero]
      rw [map_add, h0, add_zero, map_smul, hs]
      simp only [s]
      rw [smul_smul]
      congr 1
      field_simp
    have hs' : unstablePart j s = 0 := hs ▸ unstablePart_stablePart s
    have hun : unstablePart j ((x' * exp (-T)) • s + exp T • c y) = exp T • c y := by
      rw [map_add, map_smul, hs', smul_zero, zero_add,
        unstablePart_eq_self (by rw [map_smul, hcs, smul_zero])]
    refine ⟨_, fun l => (abs_apply_le (j := j) _ l).trans (max_le ?_ ?_), hflow, hst, ?_⟩
    · rw [hst, norm_smul, Real.norm_eq_abs, abs_exp]
      nlinarith [exp_pos (-T), exp_le_one_iff.2 (neg_nonpos.2 hT)]
    · rw [hun, norm_smul, Real.norm_eq_abs, abs_exp]
      have := mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith : T ≤ T + 1))
        (norm_nonneg (c y))
      linarith
    · have hexp : exp (-T) * x' * exp T = x' := by
        rw [mul_right_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul]
      rw [tubeInvariant, hun, hst, norm_smul, Real.norm_eq_abs, abs_exp, smul_smul, hexp,
        tubeInvariant]
      simp only [c]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hx'.ne', one_smul]
  have hBM : IsClosed (e.symm '' B) :=
    (hBc.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  have hsrc := e.restr_source' (e.symm '' B)ᶜ hBM.isOpen_compl
  have hc₂ : IsLinearChart W b j (e.restr (e.symm '' B)ᶜ) := by
    refine ⟨restr_mem_maximalAtlas _ hc.mem_atlas hBM.isOpen_compl, ?_, hc.map_center,
      fun z hz l => ?_⟩
    · rw [hsrc]
      exact ⟨hc.mem_source, hbB⟩
    · rw [hsrc] at hz
      change differential (𝓡 n) (𝓡 n) e z (W z) l = morseSign j l * e z l
      rw [hWe z hz.1, hQ0 z hz.2, add_zero, hcZ.differential_apply z hz.1 l]
  obtain ⟨ρ, hρ0, hρ⟩ := exists_coordBox_subset (ball_mem_nhds (0 : E) hx₀0)
  have hρB : ∀ y ∈ coordBox ρ, y ∉ B := fun y hy hyB => by
    have h1 : ‖stablePart j y‖ ≤ ‖y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => ?_)
      by_cases h : (l : ℕ) < j <;> simp [h, sq_nonneg]
    linarith [hyB.1.1, mem_ball_zero_iff.1 (hρ hy)]
  set ρ' := min ρ r
  have hρt : coordBox ρ' ⊆ (e.restr (e.symm '' B)ᶜ).target := fun y hy => by
    have hyr : y ∈ coordBox r := fun l => (hy l).trans (min_le_right _ _)
    refine ⟨hrt hyr, ?_⟩
    change e.symm y ∈ interior (e.symm '' B)ᶜ
    rw [hBM.isOpen_compl.interior_eq]
    rintro ⟨y', hy', e'⟩
    exact hρB y (fun l => (hy l).trans (min_le_left _ _))
      (e.symm.injOn (hKt hy') (hrt hyr) e' ▸ hy')
  obtain ⟨t₁, ht₁, ht₁r, ht₁0⟩ :=
    (hc₂.tendsto_atTop_iff hψ hW (lt_min hρ0 hr0) hρt).1 hx
  rw [hsrc] at ht₁
  set y₁ := e (ψ t₁ x)
  have hy₁s : stablePart j y₁ = y₁ := by
    ext l
    by_cases h : (l : ℕ) < j
    · simp [h]
    · simpa [h] using (ht₁0 l (by simp [morseSign, h])).symm
  have hy₁0 : y₁ ≠ 0 := fun h0 => hxb <| by
    have hp : ψ t₁ x = b := e.injOn ht₁.1 hc.mem_source (by rw [hc.map_center]; exact h0)
    have := congrArg (ψ (-t₁)) hp
    rwa [hψ.neg_apply, hc₂.flow_center hψ hW] at this
  have hn0 : 0 < ‖y₁‖ := norm_pos_iff.2 hy₁0
  have hn1 : ‖y₁‖ ≤ x₀ := (mem_ball_zero_iff.1 (hρ fun l => (ht₁r l).trans (min_le_left _ _))).le
  set s := ‖y₁‖⁻¹ • y₁
  have hs : stablePart j s = s := by simp [s, map_smul, hy₁s]
  have hs1 : ‖s‖ = 1 := norm_smul_inv_norm hy₁0
  set T := log (x₂ / ‖y₁‖)
  have hT : 0 ≤ T := log_nonneg (by rw [one_le_div hn0]; linarith)
  have hT' : x₂ * exp (-T) = ‖y₁‖ := by
    rw [exp_neg, exp_log (div_pos hx₂0 hn0), inv_div]
    field_simp
  have hflow := flow_eq_tubeCurve hc.mem_atlas hW hψ hrt hx01 hx₀0 hx₁2 (by linarith) hδ hs hs1 hv
    (c := 0) (T := T) (map_zero _) (by simpa using hvx)
    (by simpa using hvx.trans (show x₁ / 2 ≤ r by linarith)) (hWw hcZ hWe) (fun _ => rfl) hT
    (hT'.le.trans hn1)
  simp only [smul_zero, add_zero] at hflow
  set y := x₂ • s + x₂⁻¹ • v
  have hback : ψ (-T + t₁) x = e.symm y := by
    rw [hψ.map_add, ← e.left_inv ht₁.1]
    have : ψ T (e.symm y) = e.symm y₁ := by
      rw [hflow, hT', smul_inv_smul₀ hn0.ne']
    rw [← this, hψ.neg_apply]
  have hys : stablePart j y = x₂ • s := by simp [y, map_add, map_smul, hs, hv]
  have hyu : unstablePart j y = x₂⁻¹ • v := by
    have : unstablePart j s = 0 := hs ▸ unstablePart_stablePart s
    simp [y, map_add, map_smul, this, unstablePart_eq_self hv]
  refine ⟨-T + t₁, y, fun l => (abs_apply_le (j := j) y l).trans (max_le ?_ ?_), ?_, ?_, hback, ?_⟩
  · rw [hys, norm_smul, hs1, mul_one, Real.norm_eq_abs, abs_of_pos hx₂0, hx₂]
    linarith
  · rw [hyu, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hx₂0, ← div_eq_inv_mul]
    refine le_trans ?_ (hvx.trans (by linarith))
    gcongr
    linarith
  · rw [hys, norm_smul, hs1, mul_one, Real.norm_eq_abs, abs_of_pos hx₂0]
  · rw [tubeInvariant, hys, hyu, norm_smul, hs1, mul_one, Real.norm_eq_abs, abs_of_pos hx₂0,
      smul_smul, mul_inv_cancel₀ hx₂0.ne', one_smul, hv_def, coordProj_coordIncl]
  · refine hη₁m (y := v) (by rw [dist_zero_right, hvn]; linarith) (x₂ • s) ⟨?_, ?_⟩
    · have : unstablePart j s = 0 := hs ▸ unstablePart_stablePart s
      simp [map_smul, this]
    · rw [norm_smul, hs1, mul_one, Real.norm_eq_abs, abs_of_pos hx₂0]

end HandleCalculus.GeneralPosition

end
