/-
A birth between ordered functions moved into a thin range of values.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.Levels
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Move

/-!
# Births with a short range of values

A birth inserted in an ordered function so that the result is ordered can be shrunk, through
ordered functions, to one whose chart meets only values near one number: the centre of the two
new values, or the threshold between them.  A change of the value with prescribed germ at that
number then makes any increasing function affine on the values of the chart.

## Main results

* `HandleCalculus.exists_deriv_pos_eq_germ`: increasing functions with prescribed germ;
* `HandleCalculus.Ends.IsOrdered.exists_small_birth`: the shrunk birth.
-/

noncomputable section

open Set Filter Function Metric Canon
open HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus

/-- A germ at `θ` tangent to the identity extends to a function of positive derivative which is
the identity at distance `η` from `θ`. -/
theorem exists_deriv_pos_eq_germ {G : ℝ → ℝ} {θ η : ℝ} (hη : 0 < η)
    (hG : ∀ᶠ t in 𝓝 θ, ContDiffAt ℝ ∞ G t) (h0 : G θ = θ) (h1 : deriv G θ = 1) :
    ∃ (L : ℝ → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ L ∧ (∀ t, 0 < deriv L t) ∧
      (∀ t, η ≤ |t - θ| → L t = t) ∧ ∀ t, |t - θ| < r → L t = G t := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨K, hK⟩ := (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support
    β.hasCompactSupport.deriv
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set d : ℝ → ℝ := fun t => G t - t
  have hd : ∀ᶠ t in 𝓝 θ, ContDiffAt ℝ ∞ d t := hG.mono fun t ht => ht.sub contDiffAt_id
  have hd0 : deriv d θ = 0 := by
    have := (hG.self_of_nhds.differentiableAt (by simp)).hasDerivAt.sub (hasDerivAt_id θ)
    rw [h1, sub_self] at this
    exact this.deriv
  set ε : ℝ := (2 * K + 2)⁻¹
  have hε : 0 < ε := by positivity
  have hcd : ContinuousAt (deriv d) θ :=
    ((hd.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      (continuousAt_const (y := (1 : ℝ))))
  have hsmall : ∀ᶠ t in 𝓝 θ, |deriv d t| ≤ ε := by
    have : Tendsto (fun t => |deriv d t|) (𝓝 θ) (𝓝 0) := by
      simpa [hd0] using hcd.tendsto.abs
    exact this.eventually (eventually_le_nhds hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hd.and hsmall)
  obtain ⟨r, hr, hrη, hrδ⟩ : ∃ r > 0, 2 * r ≤ η ∧ 2 * r < δ :=
    ⟨min η δ / 4, by positivity, by linarith [min_le_left η δ],
      by linarith [min_le_right η δ]⟩
  set χ : ℝ → ℝ := fun t => β ((t - θ) / r)
  have hχ : ContDiff ℝ ∞ χ := hβ.comp ((contDiff_id.sub contDiff_const).div_const r)
  have hχ0 : ∀ t, 2 * r ≤ |t - θ| → χ t = 0 := fun t ht => by
    refine β.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hr, le_div_iff₀ hr]
    exact ht
  have hd_le : ∀ t, |t - θ| < δ → |d t| ≤ ε * |t - θ| := fun t ht => by
    have h := (convex_ball θ δ).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hball (mem_ball.1 hs)).1.differentiableAt (by simp))
      (fun s hs => (Real.norm_eq_abs _).trans_le (hball (mem_ball.1 hs)).2)
      (mem_ball_self hδ) (show t ∈ ball θ δ by rwa [mem_ball, Real.dist_eq])
    simpa [d, h0] using h
  refine ⟨fun t => t + χ t * d t, r, hr, ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => contDiffAt_id.add ?_
    by_cases ht : |t - θ| < δ
    · exact hχ.contDiffAt.mul (hball ((Real.dist_eq t θ).trans_lt ht)).1
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_id.sub continuous_const).abs.tendsto t).eventually
        (eventually_gt_nhds (show 2 * r < |t - θ| by linarith))] with s hs
      rw [hχ0 s hs.le, zero_mul]
  · by_cases ht : |t - θ| < δ
    · have hχd : HasDerivAt χ (deriv β ((t - θ) / r) * (1 / r)) t :=
        (hβ.differentiable (by simp) _).hasDerivAt.comp t
          (((hasDerivAt_id t).sub_const θ).div_const r)
      have hdd := ((hball ((Real.dist_eq t θ).trans_lt ht)).1.differentiableAt (by simp)).hasDerivAt
      rw [((hasDerivAt_id' t).fun_add (hχd.fun_mul hdd)).deriv]
      have hχ1 : |χ t * deriv d t| ≤ ε := by
        rw [abs_mul, abs_of_nonneg β.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans
          (hball ((Real.dist_eq t θ).trans_lt ht)).2
      have hb : |deriv β ((t - θ) / r) * (1 / r) * d t| ≤ 2 * (K * ε) := by
        rcases le_or_gt (2 * r) |t - θ| with h2 | h2
        · have hz : deriv β ((t - θ) / r) = 0 := by
            have : IsLocalMin β ((t - θ) / r) := Eventually.of_forall fun s => by
              rw [show β ((t - θ) / r) = 0 from hχ0 t h2]
              exact β.nonneg
            exact this.deriv_eq_zero
          rw [hz, zero_mul, zero_mul, abs_zero]
          positivity
        · have h1 : |d t| * (1 / r) ≤ 2 * ε := by
            rw [mul_one_div, div_le_iff₀ hr]
            nlinarith [hd_le t ht]
          calc |deriv β ((t - θ) / r) * (1 / r) * d t|
              = |deriv β ((t - θ) / r)| * (|d t| * (1 / r)) := by
                rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 / r by positivity)]; ring
            _ ≤ K * (2 * ε) := mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hK _)) h1
                (by positivity) hK0
            _ = 2 * (K * ε) := by ring
      have he : ε + 2 * (K * ε) < 1 := by
        have : ε * (2 * K + 2) = 1 := inv_mul_cancel₀ (by positivity)
        linarith
      rw [abs_le] at hχ1 hb
      linarith
    · have hev : (fun s => s + χ s * d s) =ᶠ[𝓝 t] id := by
        filter_upwards [((continuous_id.sub continuous_const).abs.tendsto t).eventually
          (eventually_gt_nhds (show 2 * r < |t - θ| by linarith))] with s hs
        rw [hχ0 s hs.le, zero_mul, add_zero, id]
      rw [hev.deriv_eq, deriv_id]
      exact one_pos
  · simp only [hχ0 t (hrη.trans ht), zero_mul, add_zero]
  · have : χ t = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hr,
        div_le_iff₀ hr]
      simpa [β] using ht.le)
    simp [this, d]

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  {f : M → ℝ} {x : M}

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- The index is read off a linear change to a standard form. -/
theorem morseIndexB_eq_of_chartHessian {i : ℕ} (hi : i ≤ n + 1)
    {A : Space n ≃L[ℝ] Space n}
    (hA : ∀ v, chartHessian (𝓡 (n + 1)) f x v v = 2 * morseForm i (A v)) :
    Manifold.morseIndexB (𝓡 (n + 1)) f x = i := by
  rw [Manifold.morseIndex_eq_sigNeg f BoundarylessManifold.isInteriorPoint, chartHessianB_eq]
  have hQ : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (chartHessian (𝓡 (n + 1)) f x).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ fun l : Fin (n + 1) => 2 * (morseSign i l : ℝ)) := by
    refine ⟨⟨A.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)), fun v => ?_⟩⟩
    rw [LinearMap.BilinMap.toQuadraticMap_apply]
    change _ = chartHessian (𝓡 (n + 1)) f x v v
    rw [hA, QuadraticMap.weightedSumSquares_apply, morseForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [sq, mul_assoc]
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
  have : {l : Fin (n + 1) | 2 * (morseSign i l : ℝ) < 0} = range (Fin.castLE hi) := by
    rw [Fin.range_castLE]
    ext l
    by_cases hl : (l : ℕ) < i <;> simp [morseSign, hl]
  rw [this, ← image_univ, ncard_image_of_injective _ (Fin.castLE_injective hi), ncard_univ,
    Nat.card_fin]

/-- The value of the birth model at its two critical points. -/
theorem height_axisPoint (s : Fin n → ℝ) {u : ℝ} (hu : u ^ 2 = 1) :
    height s 0 (axisPoint n u) = -(2 / 3) * u := by
  have hn : ‖axisPoint n u‖ ^ 2 ≤ 1024 := by
    rw [norm_sq_eq]
    simp [transSq, hu]
  simp [height, coeff, cutoff_eq_one hn, transForm]
  linear_combination (u / 3) * hu

/-- Where a function is the model of a birth its critical points are the two of the model, with
the indices of the model. -/
theorem exists_axisPoint_of_isCriticalPoint {s : Fin n → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) {e : OpenPartialHomeomorph M (Space n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M) {A B : ℝ} (hA : 0 < A)
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hev : ∀ y ∈ e.source, f y = A * height s 0 (e y) + B) (hx : x ∈ e.source)
    (hc : Manifold.IsCriticalPoint (𝓡 (n + 1)) f x) :
    ∃ u : ℝ, u ^ 2 = 1 ∧ e x = axisPoint n u ∧
      Manifold.morseIndexB (𝓡 (n + 1)) f x =
        Manifold.morseIndexB (𝓡 (n + 1)) (height s 0) (axisPoint n u) := by
  have h0 := (fderiv_comp_symm_eq_zero_iff he hf hx).1 hc
  have hd : Differentiable ℝ (height s 0) := (contDiff_height s 0).differentiable (by simp)
  have hev' : f ∘ e.symm =ᶠ[𝓝 (e x)] fun z => A * height s 0 z + B :=
    eventually_of_mem (e.open_target.mem_nhds (e.map_source hx)) fun z hz => by
      simp [hev _ (e.map_target hz), e.right_inv hz]
  rw [hev'.fderiv_eq, fderiv_add_const, fderiv_const_mul (hd _), smul_eq_zero] at h0
  have h0' := h0.resolve_left hA.ne'
  obtain ⟨u, hu, hxu⟩ : ∃ u : ℝ, u ^ 2 = 1 ∧ e x = axisPoint n u := by
    by_contra! hne
    have := fderiv_height_field_pos hs (m := 0) ⟨le_rfl, zero_le_one⟩
      (hne 1 (one_pow 2)) (hne (-1) (by norm_num))
    simp [h0'] at this
  refine ⟨u, hu, hxu, ?_⟩
  have hl : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e x :=
    ⟨{ toPartialEquiv := e.toPartialEquiv
       open_source := e.open_source
       open_target := e.open_target
       contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
       contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }, hx, fun _ _ => rfl⟩
  have hh : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (height s 0) (e x) :=
    (contDiff_height s 0).contMDiff _
  have hcx : Manifold.IsCriticalPoint (𝓡 (n + 1)) (height s 0) (e x) :=
    Manifold.isCriticalPoint_iff_fderiv.2 ⟨hd _, h0'⟩
  have hhe : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 2 (height s 0 ∘ e) x :=
    (hh.comp x hl.contMDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
  have hce : Manifold.IsCriticalPoint (𝓡 (n + 1)) (height s 0 ∘ e) x :=
    (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hl
      (hh.mdifferentiableAt (by simp))).2 hcx
  have haff : ∀ z : ℝ, HasDerivAt (fun z => A * z + B) A z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul A).add_const B
  have hfe : f =ᶠ[𝓝 x] (fun z => A * z + B) ∘ (height s 0 ∘ e) :=
    eventually_of_mem (e.open_source.mem_nhds hx) hev
  have h1 : Tendsto (extChartAt (𝓡 (n + 1)) x).symm
      (𝓝[range (𝓡 (n + 1))] (extChartAt (𝓡 (n + 1)) x x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range (I := 𝓡 (n + 1)) x).le
  have h2 : f ∘ (extChartAt (𝓡 (n + 1)) x).symm =ᶠ[𝓝[range (𝓡 (n + 1))]
      (extChartAt (𝓡 (n + 1)) x x)] ((fun z => A * z + B) ∘ (height s 0 ∘ e)) ∘
        (extChartAt (𝓡 (n + 1)) x).symm := h1.eventually hfe
  rw [show Manifold.morseIndexB (𝓡 (n + 1)) f x =
      Manifold.morseIndexB (𝓡 (n + 1)) ((fun z => A * z + B) ∘ (height s 0 ∘ e)) x by
    simp only [Manifold.morseIndexB, Manifold.chartHessianB,
      h2.fderivWithin.fderivWithin_eq_of_mem (mem_range_self _)],
    Manifold.morseIndexB_postcomp (g := fun z => A * z + B) hhe
      ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt
      ((haff _).deriv.symm ▸ hA) hce,
    Manifold.morseIndex_comp_of_isLocalDiffeomorphAt hl hh hcx
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint, hxu]

namespace Ends

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N] [T2Space N] {E : Ends 4 N}

/-- **Shrinking.**  A birth between ordered functions can be moved, through ordered functions, to
one with all values on the chart near one number. -/
theorem IsOrdered.exists_small_birth {f f' : N → ℝ} (hf : E.IsOrdered f) (hf' : E.IsOrdered f')
    {j : ℕ} {a c : ℝ} {ψ : OpenPartialHomeomorph N (Space 3)} (h : IsBirth f f' j a c ψ) :
    ∃ θ : ℝ, ∀ ε > 0, ∃ (f'' : N → ℝ) (a' c' : ℝ) (ψ' : OpenPartialHomeomorph N (Space 3))
      (C : Set N), (∃ H, E.IsTameFamily H ∧ (∀ t, E.IsOrdered (H t)) ∧ H 0 = f' ∧ H 1 = f'') ∧
        E.IsOrdered f'' ∧ IsBirth f f'' j a' c' ψ' ∧ IsCompact C ∧ ψ'.source ⊆ C ∧
        ∀ x ∈ ψ'.source, |f x - θ| < ε ∧ |f'' x - θ| < ε := by
  obtain ⟨hfm, hfl⟩ := isOrdered_iff.1 hf
  obtain ⟨hf'm, hf'l⟩ := isOrdered_iff.1 hf'
  have hfs := hfm.isMorse.1
  have hf's := hf'm.isMorse.1
  have hj : j ≤ 3 := h.le
  have ha := h.scale_pos
  -- the two new values
  have hnew : ∀ u : ℝ, u ^ 2 = 1 →
      ((Manifold.morseIndexB (𝓡 4) (BirthModel.height (morseSign j) 0) (axisPoint 3 u) =
        if u = 1 then j else j + 1) ∧
      ((if u = 1 then j else j + 1) ≤ 1 → c - 2 / 3 * a * u < 0) ∧
      ((if u = 1 then j else j + 1) = 2 → 0 < c - 2 / 3 * a * u ∧ c - 2 / 3 * a * u < 1) ∧
      (3 ≤ (if u = 1 then j else j + 1) → 1 < c - 2 / 3 * a * u)) := fun u hu => by
    have ht := h.axisPoint_mem_target hu
    obtain ⟨hc, A, hA⟩ := h.exists_chartHessian_eq hf's (sq_eq_one_iff.1 hu)
    have hi : (if u = 1 then j else j + 1) ≤ 4 := by split_ifs <;> omega
    have hidx := morseIndexB_eq_of_chartHessian hi hA
    obtain ⟨u', -, hxu, hu'i⟩ := exists_axisPoint_of_isCriticalPoint (morseSign_sq j) h.mem_atlas
      ha hf's h.eq_height (ψ.map_target ht) hc
    rw [ψ.right_inv ht] at hxu
    rw [← hxu] at hu'i
    have hv : f' (ψ.symm (axisPoint 3 u)) = c - 2 / 3 * a * u := by
      rw [h.eq_height _ (ψ.map_target ht), ψ.right_inv ht, height_axisPoint _ hu]
      ring
    have hl := hf'l _ hc
    rw [hidx, hv] at hl
    exact ⟨hu'i.symm.trans hidx, hl⟩
  -- the centre
  obtain ⟨θ, hθc, hθl⟩ : ∃ θ : ℝ, |θ - c| ≤ 2 / 3 * a ∧
      ∀ i, i = j ∨ i = j + 1 →
        (i ≤ 1 → θ ≤ 0) ∧ (i = 2 → 0 ≤ θ ∧ θ ≤ 1) ∧ (3 ≤ i → 1 ≤ θ) := by
    obtain ⟨-, hlo⟩ := hnew 1 (one_pow 2)
    obtain ⟨-, hhi⟩ := hnew (-1) (by norm_num)
    simp only [if_true, if_neg (by norm_num : ¬(-1 : ℝ) = 1), mul_one, mul_neg, sub_neg_eq_add]
      at hlo hhi
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp at hlo hhi
    · exact ⟨c, by simp [ha.le], fun i hi => ⟨fun _ => by linarith, fun e => by omega,
        fun e => by omega⟩⟩
    · exact ⟨0, abs_le.2 ⟨by linarith, by linarith⟩, fun i hi => ⟨fun _ => le_rfl,
        fun _ => ⟨le_rfl, zero_le_one⟩, fun e => by omega⟩⟩
    · exact ⟨1, abs_le.2 ⟨by linarith, by linarith⟩, fun i hi => ⟨fun e => by omega,
        fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => le_rfl⟩⟩
    · exact ⟨c, by simp [ha.le], fun i hi => ⟨fun e => by omega, fun e => by omega,
        fun _ => by linarith⟩⟩
  refine ⟨θ, fun ε hε => ?_⟩
  set q : Space 3 := EuclideanSpace.single 0 ((θ - c) / a)
  have hq : q ∈ shrinkBox := by
    refine ⟨?_, by simp [q, transSq]⟩
    have : |(θ - c) / a| ≤ 2 / 3 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact hθc
    simpa [q] using this.trans (by norm_num)
  set S := flatCoord (n := 3) (morseSign j) with hS
  have hqt : S.symm q ∈ ψ.target := h.closedBall_subset (mem_closedBall_zero_iff.2
    (norm_le_of_flatCoord_mem_shrinkBox (morseSign_sq j)
      (by rw [← hS, S.apply_symm_apply]; exact hq)))
  set p := ψ.symm (S.symm q)
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 4) (M := N)
  obtain ⟨C, hC, hpC⟩ := exists_compact_mem_nhds p
  have hfp : f p = θ := by
    rw [h.eq_flat p (ψ.map_target hqt), ψ.right_inv hqt, ← flatCoord_apply_zero (s := morseSign j),
      ← hS, S.apply_symm_apply]
    simp [q]
    field_simp
    ring
  set O : Set N := interior C ∩ {x | |f x - θ| < ε}
  have hO : IsOpen O := isOpen_interior.inter
    (isOpen_lt (hfs.continuous.sub continuous_const).abs continuous_const)
  have hpO : p ∈ O := ⟨mem_interior_iff_mem_nhds.2 hpC, by simp [hfp, hε]⟩
  have hW : ψ.target ∩ ψ.symm ⁻¹' O ∈ 𝓝 (S.symm q) :=
    (ψ.isOpen_inter_preimage_symm hO).mem_nhds ⟨hqt, hpO⟩
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : Space 3) 128,
      contract (morseSign j) q k z ∈ ψ.target ∩ ψ.symm ⁻¹' O ∧
        |k * (a * BirthModel.height (morseSign j) 0 z + c - θ)| < ε :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun k z => contract (morseSign j) q k z ∈ ψ.target ∩ ψ.symm ⁻¹' O ∧
        |k * (a * BirthModel.height (morseSign j) 0 z + c - θ)| < ε) fun z _ => by
      have hc : Continuous fun w : ℝ × Space 3 => contract (morseSign j) q w.1 w.2 := by
        unfold contract; fun_prop
      have hc' : Continuous fun w : ℝ × Space 3 =>
          |w.1 * (a * BirthModel.height (morseSign j) 0 w.2 + c - θ)| := by
        have := (contDiff_height (morseSign (n := 3) j) 0).continuous
        fun_prop
      refine ((hc.tendsto (0, z)).eventually ?_).and ((hc'.tendsto (0, z)).eventually
        (eventually_lt_nhds (by simpa using hε)))
      have e : contract (morseSign j) q ((0 : ℝ), z).1 ((0 : ℝ), z).2 = S.symm q := by
        simp [contract, ← hS]
      rw [e]
      exact hW
  obtain ⟨k₁, ⟨hk₁W, hk₁h⟩, (hk₁ : 0 < k₁)⟩ :=
    (((hev.and (eventually_le_nhds one_half_pos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set k : ℝ → ℝ := fun t => 1 - Real.smoothTransition t * (1 - k₁)
  have hk0 : ∀ t, 0 < k t := fun t => by
    simp only [k]
    nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
  have hk1 : ∀ t, k t ≤ 1 := fun t => by
    simp only [k]
    nlinarith [Real.smoothTransition.nonneg t]
  set F : ℝ → N → ℝ :=
    fun t x => f x + ψ.source.indicator (fun x => bump (morseSign j) a q (k t) (ψ x)) x
  obtain ⟨hF, hout⟩ := contMDiff_shrinkFamily (morseSign_sq j) h.mem_atlas h.closedBall_subset
    hfs hq (show ContDiff ℝ ∞ k from
      contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)) hk0 hk1 (a := a)
  have heq : ∀ t, ∀ x ∈ ψ.source, F t x =
      a * k t * BirthModel.height (morseSign j) 0 (dilate (morseSign j) q (k t) (ψ x)) +
        (θ + k t * (c - θ)) := fun t x hx => by
    simp only [F, indicator_of_mem hx, bump, flat_dilate, h.eq_flat x hx]
    simp only [q, PiLp.single_apply, if_true]
    field_simp [(hk0 t).ne', ha.ne']
    ring
  have hatlas : ∀ {e : OpenPartialHomeomorph N (Space 3)} {r : ℝ} (hr : r ≠ 0),
      e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ N →
      e.transHomeomorph (dilation (morseSign j) q hr) ∈ IsManifold.maximalAtlas (𝓡 4) ∞ N :=
    fun {e r} hr he => transHomeomorph_mem_maximalAtlas_of_contDiff he _
      ((contDiff_flatCoord_symm (morseSign j)).comp
        (((contDiff_flatCoord (morseSign j)).sub contDiff_const).const_smul r⁻¹))
      ((contDiff_flatCoord_symm (morseSign j)).comp
        (((contDiff_flatCoord (morseSign j)).const_smul r).add contDiff_const))
  have hFs : ∀ t, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (F t) := fun t =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hFev : ∀ t, ∀ x ∉ ψ.source, F t =ᶠ[𝓝 x] f := fun t x hx =>
    (hout t x hx).mono fun x' hx' => by simp [F, hx']
  have hm : ∀ t, IsMorseFunction (𝓡 4) (F t) := fun t =>
    isMorseFunction_of_height (morseSign_sq j) (mul_pos ha (hk0 t)).ne'
      (hatlas (hk0 t).ne' h.mem_atlas) (hFs t) hfm.isMorse (fun x hx => heq t x hx) (hFev t)
  set K : Set N := ψ.symm '' closedBall 0 128
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (ψ.continuousOn_symm.mono h.closedBall_subset)
  have hFK : ∀ t, ∀ x ∉ K, F t x = f x := fun t x hx => by
    simp only [F, add_eq_left, indicator_apply_eq_zero]
    intro hxs
    by_contra hb
    exact hx ⟨ψ x, mem_closedBall_zero_iff.2 (norm_le_of_flatCoord_mem_shrinkBox (morseSign_sq j)
      (flatCoord_mem_of_bump_ne_zero (morseSign_sq j) hq (hk0 t) (hk1 t) hb).2), ψ.left_inv hxs⟩
  have hfam : E.IsTameFamily fun _ : ℝ => f :=
    ⟨hfs.comp contMDiff_snd, fun _ => hfm.isTame, fun _ => tendsto_snd.eventually hfm.isTame.pos⟩
  have hH : E.IsTameFamily F := hfam.congr hF hK hFK
  have hord : ∀ t, E.IsOrdered (F t) := fun t => by
    refine isOrdered_iff.2 ⟨hH.isMorse (hm t), fun x hx => ?_⟩
    by_cases hxs : x ∈ ψ.source
    · obtain ⟨u, hu, hxu, hxi⟩ := exists_axisPoint_of_isCriticalPoint (morseSign_sq j)
        (hatlas (hk0 t).ne' h.mem_atlas) (mul_pos ha (hk0 t)) (hFs t) (fun y hy => heq t y hy)
        hxs hx
      obtain ⟨hi, hl1, hl2, hl3⟩ := hnew u hu
      rw [hxi, hi, heq t x hxs]
      change dilate (morseSign j) q (k t) (ψ x) = axisPoint 3 u at hxu
      rw [hxu, height_axisPoint _ hu]
      set i := if u = 1 then j else j + 1 with hidef
      obtain ⟨g1, g2, g3⟩ := hθl i (by simp only [hidef]; split_ifs <;> simp)
      have hk0' := hk0 t
      have hk1' := hk1 t
      exact ⟨fun e => by nlinarith [g1 e, hl1 e],
        fun e => ⟨by nlinarith [(g2 e).1, (hl2 e).1], by nlinarith [(g2 e).2, (hl2 e).2]⟩,
        fun e => by nlinarith [g3 e, hl3 e]⟩
    · exact hfl.congr_at hx (hFev t x hxs)
  have hF0 : F 0 = f' := funext fun x => by
    by_cases hx : x ∈ ψ.source
    · rw [heq 0 x hx, h.eq_height x hx]
      simp [k, Real.smoothTransition.zero, dilate_one]
    · simp [F, hx, h.eq_outside x hx]
  have hkone : k 1 = k₁ := by simp [k, Real.smoothTransition.one]
  set ψ' := (ψ.restr O).transHomeomorph
    (dilation (morseSign j) q (k := k₁) (ne_of_gt hk₁))
  have hsrc : ψ'.source = ψ.source ∩ O := ψ.restr_source' _ hO
  refine ⟨F 1, a * k₁, θ + k₁ * (c - θ), ψ', C, ⟨F, hH, hord, hF0, rfl⟩, hord 1,
    ⟨hj, mul_pos ha hk₁, hatlas _ (restr_mem_maximalAtlas _ h.mem_atlas hO), fun z hz => ?_,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, hC,
    hsrc.subset.trans (inter_subset_right.trans (inter_subset_left.trans interior_subset)),
    fun x hx => ?_⟩
  · change contract (morseSign j) q k₁ z ∈ (ψ.restr O).target
    simpa [hO.interior_eq] using (hk₁W z hz).1
  · rw [hsrc] at hx
    change f x = a * k₁ * flat (morseSign j) (dilate (morseSign j) q k₁ (ψ x)) +
      (θ + k₁ * (c - θ))
    rw [flat_dilate, h.eq_flat x hx.1]
    simp only [q, PiLp.single_apply, if_true]
    field_simp [(ne_of_gt hk₁ : k₁ ≠ 0), ha.ne']
    ring
  · rw [hsrc] at hx
    rw [heq 1 x hx.1, hkone]
    rfl
  · rw [hsrc] at hx
    simp only [F, hkone, add_eq_left, indicator_apply_eq_zero]
    intro hxs
    by_contra hb
    have h46 := (flatCoord_mem_of_bump_ne_zero (morseSign_sq j) hq hk₁ (by linarith) hb).1
    have := (hk₁W _ (mem_closedBall_zero_iff.2 (h46.trans (by norm_num)))).1.2
    rw [contract, dilate, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hk₁),
      one_smul, sub_add_cancel, Homeomorph.symm_apply_apply, mem_preimage, ψ.left_inv hxs] at this
    exact hx ⟨hxs, this⟩
  · rw [hsrc] at hx
    refine ⟨hx.2.2, ?_⟩
    rw [heq 1 x hx.1, hkone]
    rcases le_or_gt ‖dilate (morseSign j) q k₁ (ψ x)‖ 128 with hz | hz
    · refine lt_of_eq_of_lt (congrArg _ ?_) (hk₁W _ (mem_closedBall_zero_iff.2 hz)).2
      ring
    · rw [height_zero_eq_flat _ (by nlinarith), flat_dilate]
      refine lt_of_eq_of_lt (congrArg _ ?_) hx.2.2
      rw [h.eq_flat x hx.1]
      simp only [q, PiLp.single_apply, if_true]
      field_simp [(ne_of_gt hk₁ : k₁ ≠ 0), ha.ne']
      ring

end Ends

end HandleCalculus

end
