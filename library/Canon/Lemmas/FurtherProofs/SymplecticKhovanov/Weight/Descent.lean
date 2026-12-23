/-
A discrete gradient flow on a submanifold.
-/
import Canon.Lemmas.Analysis.NearestPointProjection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.MorseFunction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Motions

/-!
# Descent along a Morse function

For a Morse function `f` on a submanifold `V` there is a diffeomorphism that preserves `V` and
lowers the values of `f` off the critical points. It replaces the flow of the gradient. Near a
critical point of index `i` it is linear in a chart, so that the points that stay near the
critical point lie on a disc of codimension `i`.

## Main definitions

* `SymplecticKhovanov.HasStableDisc k V h p`: the points that stay near `p` under `h` lie on a disc
  of dimension `k`.

## Main results

* `SymplecticKhovanov.IsMorseOn.exists_descent`: the diffeomorphism.
* `SymplecticKhovanov.exists_discs`: the points that do not come down lie on countably many discs.
-/

open Set Filter Function Module Topology HigherBord
open scoped ContDiff NNReal

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V O P : Set E} {f : E → ℝ}
  {i : E → ℕ} {d k : ℕ} {x p : E}

/-- The tangent space in a chart. -/
theorem span_tangentConeAt_param (C : GraphChart d V x) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.ball 0 C.radius) : Submodule.span ℝ (tangentConeAt ℝ V (C.param u)) =
      LinearMap.range (fderiv ℝ C.param u : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) := by
  have h1 := (span_tangentConeAt_image (V := Metric.ball 0 C.radius) (g := C.param)
    (g' := fun y => C.proj (y - x)) C.contDiff_param
    (C.proj.contDiff.comp (contDiff_id.sub contDiff_const)) (fun u _ => C.proj_param u) hu).1
  rw [tangentConeAt_of_mem_nhds (Metric.isOpen_ball.mem_nhds hu), Submodule.span_univ,
    ← C.inter_nhd,
    tangentConeAt_inter_nhds (C.isOpen_nhd.mem_nhds (C.param_mem hu).2)] at h1
  rw [h1, LinearMap.range_eq_map]

/-- A motion in a chart in a direction in which `f` decreases. -/
theorem exists_lowering [FiniteDimensional ℝ E] (C : GraphChart d V x) (hf : ContDiff ℝ ∞ f)
    (hO : O ∈ 𝓝 x) {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hW : ContDiff ℝ ∞ W)
    (h : ∀ᶠ z in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin d)), W z.2 ≠ 0 →
      fderiv ℝ (f ∘ C.param) (z.2 + z.1 • W z.2) (W z.2) < 0) :
    ∃ s : ℝ, 0 < s ∧ ∃ h h', IsMotion V O h h' ∧
      (∀ y ∈ V, f (h y) ≤ f y ∧ (f (h y) = f y → h y = y)) ∧
        ∀ᶠ y in 𝓝 x, y ∈ V → h y = C.param (C.proj (y - x) + s • W (C.proj (y - x))) := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hd : ∀ t u, 0 < t → t < δ → ‖u‖ < δ → W u ≠ 0 →
      f (C.param (u + t • W u)) < f (C.param u) := by
    intro t u ht htδ hu hWu
    have h1 : ∀ r, HasDerivAt (fun r : ℝ => f (C.param (u + r • W u)))
        (fderiv ℝ (f ∘ C.param) (u + r • W u) (W u)) r := fun r => by
      have h2 : HasDerivAt (fun r : ℝ => u + r • W u) (W u) r := by
        simpa using ((hasDerivAt_id r).smul_const (W u)).const_add u
      exact (((hf.comp C.contDiff_param).differentiable (by simp)
        (u + r • W u)).hasFDerivAt).comp_hasDerivAt r h2
    obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope _ _ ht
      (fun r _ => (h1 r).continuousAt.continuousWithinAt) fun r _ => h1 r
    have h3 := h (r, u) (by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_of_pos hr.1]
      exact ⟨hr.2.trans htδ, hu⟩) hWu
    rw [hr', sub_zero, zero_smul, add_zero, div_lt_iff₀ ht, zero_mul] at h3
    exact sub_neg.1 h3
  have h1 : ∀ᶠ y in 𝓝 x, ‖C.proj (y - x)‖ < δ := by
    refine Tendsto.eventually_lt_const hδ (Continuous.tendsto' (by fun_prop) x 0 ?_)
    rw [sub_self, map_zero, norm_zero]
  obtain ⟨b, hb⟩ := exists_chartBump C (inter_mem hO h1)
  have h2 := eventually_isMotion C (w := fun z : ℝ × _ => z.1 • W z.2) hb
    (contDiff_fst.smul (hW.comp contDiff_snd)) fun u => zero_smul _ _
  obtain ⟨s, ⟨h', hs⟩, hs0, hsδ⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT hδ)).exists
  refine ⟨s, hs0, _, h', hs.mono inter_subset_left, fun y hy => ?_, ?_⟩
  · by_cases hyb : y ∈ Metric.ball x b.rOut
    · have h3 := hb y (Metric.ball_subset_closedBall hyb)
      obtain ⟨h4, h5⟩ := C.param_proj hy h3.2.1
      have hb0 : 0 < b y := b.pos_of_mem_ball hyb
      set u := C.proj (y - x) with hu
      by_cases hWu : W u = 0
      · have h6 : chartMove C b (fun u => s • W u) y = y := by
          rw [← h5, chartMove_param, hWu, smul_zero, smul_zero, add_zero]
        simp only [h6, le_refl, implies_true, and_self]
      · have h6 : f (chartMove C b (fun u => s • W u) y) < f y := by
          conv_lhs => rw [← h5]
          rw [chartMove_param, h5, smul_smul]
          conv_rhs => rw [← h5]
          exact hd _ u (mul_pos hb0 hs0) ((mul_le_of_le_one_left hs0.le b.le_one).trans_lt hsδ)
            h3.1.2 hWu
        exact ⟨h6.le, fun h7 => absurd h7 h6.ne⟩
    · have h6 := chartMove_of_eq_zero C (fun u => s • W u) (b := b) (y := y)
        (b.zero_of_le_dist (not_lt.1 hyb))
      simp only [h6, le_refl, implies_true, and_self]
  · filter_upwards [b.eventuallyEq_one, Metric.ball_mem_nhds x b.rOut_pos] with y hy hyb hyV
    have h3 := hb y (Metric.ball_subset_closedBall hyb)
    obtain ⟨h4, h5⟩ := C.param_proj hyV h3.2.1
    conv_lhs => rw [← h5]
    rw [chartMove_param, h5, hy, Pi.one_apply, one_smul]

/-- Near a point that is not critical. -/
theorem IsMorseOn.exists_lowering_of_notMem [FiniteDimensional ℝ E] (hf : IsMorseOn V f P i)
    (C : GraphChart d V x) (hx : x ∉ P) (hO : O ∈ 𝓝 x) :
    ∃ h h', IsMotion V O h h' ∧ (∀ y ∈ V, f (h y) ≤ f y ∧ (f (h y) = f y → h y = y)) ∧
      ∀ᶠ y in 𝓝 x, y ∈ V → h y ≠ y := by
  have hxV := C.mem
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 C.radius :=
    Metric.mem_ball_self C.radius_pos
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (f ∘ C.param) 0 w < 0 := by
    have h1 := mt (hf.mem_of_forall x hxV) hx
    push Not at h1
    obtain ⟨v, hv, hv0⟩ := h1
    have h2 : v ∈ Submodule.span ℝ (tangentConeAt ℝ V (C.param 0)) := by
      rw [C.param_zero]
      exact Submodule.subset_span hv
    rw [span_tangentConeAt_param C h0] at h2
    obtain ⟨w, rfl⟩ := h2
    have h3 : fderiv ℝ (f ∘ C.param) 0 w ≠ 0 := by
      rw [fderiv_comp 0 (hf.contDiff.differentiable (by simp) _)
        (C.contDiff_param.differentiable (by simp) 0), C.param_zero]
      exact hv0
    rcases h3.lt_or_gt with h4 | h4
    · exact ⟨w, h4⟩
    · exact ⟨-w, by rw [map_neg]; linarith⟩
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  obtain ⟨s, hs, h, h', hh, hl, hn⟩ := exists_lowering C hf.contDiff hO
    (W := fun _ => w) contDiff_const (by
      have h1 : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (f ∘ C.param) (z.2 + z.1 • w) w :=
        (((hf.contDiff.comp C.contDiff_param).continuous_fderiv (by simp)).comp
          (by fun_prop)).clm_apply continuous_const
      filter_upwards [(h1.tendsto' 0 _ (by simp)).eventually_lt_const hw] with z hz _ using hz)
  refine ⟨h, h', hh, hl, ?_⟩
  filter_upwards [hn] with y hy hyV h1
  have h2 := congrArg (fun z => C.proj (z - x)) (hy hyV)
  simp only [C.proj_param] at h2
  rw [h1, left_eq_add, smul_eq_zero] at h2
  exact h2.elim hs.ne' hw0

/-- The points of `V` that the iterates of `h` keep near `p` lie on a smooth disc of dimension
`k`. -/
def HasStableDisc (k : ℕ) (V : Set E) (h : E → E) (p : E) : Prop :=
  ∃ U ∈ 𝓝 p, ∃ σ : EuclideanSpace ℝ (Fin k) → E, ContDiff ℝ ∞ σ ∧
    ∀ y ∈ V, (∀ n, h^[n] y ∈ U) → y ∈ range σ

/-- The Hessian in a chart. -/
theorem IsMorseOn.exists_isCompl (hf : IsMorseOn V f P i) (C : GraphChart d V p) (hp : p ∈ P) :
    ∃ A N : Submodule ℝ (EuclideanSpace ℝ (Fin d)), IsCompl A N ∧ finrank ℝ N = i p ∧
      (∀ v ∈ A, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (f ∘ C.param)) 0 v v) ∧
        ∀ v ∈ N, v ≠ 0 → fderiv ℝ (fderiv ℝ (f ∘ C.param)) 0 v v < 0 := by
  obtain ⟨A, N, hAN, hN, hA, hN'⟩ := hf.hasIndex p hp
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 C.radius :=
    Metric.mem_ball_self C.radius_pos
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] E := fderiv ℝ C.param 0
  have hD : Injective D := fun v w h => by
    rw [← C.proj_fderiv_param 0 v, ← C.proj_fderiv_param 0 w]
    exact congrArg C.proj h
  have hT := span_tangentConeAt_param C h0
  rw [C.param_zero, ← hAN] at hT
  have hH : ∀ v, fderiv ℝ (fderiv ℝ (f ∘ C.param)) 0 v v = fderiv ℝ (fderiv ℝ f) p (D v) (D v) := by
    intro v
    have h1 : fderiv ℝ (f ∘ C.param) = fun u =>
        (fderiv ℝ f (C.param u)).comp (fderiv ℝ C.param u) := funext fun u =>
      fderiv_comp u (hf.contDiff.differentiable (by simp) _)
        (C.contDiff_param.differentiable (by simp) u)
    have h2 : HasFDerivAt (fun u => fderiv ℝ f (C.param u))
        ((fderiv ℝ (fderiv ℝ f) (C.param 0)).comp D) 0 :=
      ((hf.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
        (C.param 0)).hasFDerivAt.comp 0 (C.contDiff_param.differentiable (by simp) 0).hasFDerivAt
    rw [h1, (h2.clm_comp ((C.contDiff_param.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) 0).hasFDerivAt).fderiv]
    simp [C.param_zero, hf.fderiv_eq_zero p hp, D]
  have hle : N ≤ LinearMap.range (D : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) := hT ▸ le_sup_right
  refine ⟨A.comap (D : _ →ₗ[ℝ] E), N.comap (D : _ →ₗ[ℝ] E), ⟨?_, ?_⟩, ?_, fun v hv h => ?_,
    fun v hv h => ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    by_contra h
    have h1 : D v ≠ 0 := fun h1 => h (hD (h1.trans (map_zero D).symm))
    exact lt_asymm (hA _ hv h1) (hN' _ hv' h1)
  · rw [codisjoint_iff, eq_top_iff]
    rintro v -
    have h1 : D v ∈ A ⊔ N := hT ▸ LinearMap.mem_range_self _ v
    obtain ⟨a, ha, n, hn, han⟩ := Submodule.mem_sup.1 h1
    obtain ⟨w, rfl⟩ := hle hn
    have h2 : v = (v - w) + w := (sub_add_cancel v w).symm
    rw [h2]
    refine Submodule.add_mem_sup ?_ hn
    change D (v - w) ∈ A
    rw [map_sub, ← han]
    exact (add_sub_cancel_right a (D w)).symm ▸ ha
  · refine (Submodule.equivMapOfInjective (D : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) hD
      (N.comap (D : _ →ₗ[ℝ] E))).finrank_eq.trans ?_
    rw [Submodule.map_comap_eq_of_le hle, hN]
  · rw [hH]
    exact hA _ hv fun h1 => h (hD (h1.trans (map_zero D).symm))
  · rw [hH]
    exact hN' _ hv fun h1 => h (hD (h1.trans (map_zero D).symm))

/-- In the chart the function decreases along a linear field. -/
theorem IsMorseOn.exists_linear (hf : IsMorseOn V f P i) (C : GraphChart d V p) (hp : p ∈ P) :
    ∃ (A N : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hAN : IsCompl N A), finrank ℝ N = i p ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin d)), z.2 ≠ 0 →
        fderiv ℝ (f ∘ C.param) (z.2 + z.1 • (2 • N.projection A hAN z.2 - z.2))
          (2 • N.projection A hAN z.2 - z.2) < 0 := by
  obtain ⟨A, N, hAN, hN, hA, hN'⟩ := hf.exists_isCompl C hp
  refine ⟨A, N, hAN.symm, hN, ?_⟩
  set π := N.projection A hAN.symm with hπ
  set g := f ∘ C.param with hg
  have hgs : ContDiff ℝ ∞ g := hf.contDiff.comp C.contDiff_param
  set H := fderiv ℝ (fderiv ℝ g) 0 with hH
  have hsymm : ∀ v w, H v w = H w v := (hgs.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)).eq
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap (2 • π - LinearMap.id)
  have hL : ∀ u, L u = 2 • π u - u := fun _ => rfl
  obtain ⟨c, hc, hcH⟩ := exists_pos_mul_sq_norm_le (B := -(H.flip.comp L)) fun u hu => by
    change 0 < -(H u (L u))
    have h1 : π u ∈ N := Submodule.projection_apply_mem _ u
    have h2 : u - π u ∈ A := by
      rw [← Submodule.projection_apply_eq_zero_iff hAN.symm, map_sub,
        Submodule.projection_apply_of_mem_left hAN.symm h1, sub_self]
    have h3 : H u (L u) = H (π u) (π u) - H (u - π u) (u - π u) := by
      rw [hL]
      have h4 := hsymm u (π u)
      simp only [map_sub, map_nsmul, sub_apply]
      rw [h4]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [h3]
    by_cases h4 : π u = 0
    · rw [h4, map_zero, sub_zero]
      have := hA u (by simpa [h4] using h2) hu
      simpa using this
    · have h5 := hN' _ h1 h4
      by_cases h6 : u - π u = 0
      · rw [h6, map_zero, sub_zero]
        linarith
      · have h7 := hA _ h2 h6
        linarith
  have hcH' : ∀ u, H u (L u) ≤ -(c * ‖u‖ ^ 2) := fun u => by
    have h1 : c * ‖u‖ ^ 2 ≤ -(H u (L u)) := hcH u
    linarith
  have hg0 : fderiv ℝ g 0 = 0 := by
    rw [hg, fderiv_comp 0 (hf.contDiff.differentiable (by simp) _)
      (C.contDiff_param.differentiable (by simp) 0), C.param_zero, hf.fderiv_eq_zero p hp,
      ContinuousLinearMap.zero_comp]
  -- the derivative is nearly linear
  set M := ‖L‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg L
  set η := c / (4 * ((1 + M) * M + 1)) with hη
  have hη0 : 0 < η := by positivity
  have h1 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), ‖fderiv ℝ g v - H v‖ ≤ η * ‖v‖ := by
    have h2 := (((hgs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
      0).hasFDerivAt.isLittleO).def hη0
    filter_upwards [h2] with v hv
    simpa [hg0] using hv
  have h2 : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.2 + z.1 • L z.2) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h3 : ∀ᶠ z in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin d)), |z.1| < 1 ∧
      |z.1| * (‖H‖ * M ^ 2) < c / 4 := by
    have h4 : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin d) => |z.1|) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (h4.eventually_lt_const one_pos).and ((h4.mul_const (‖H‖ * M ^ 2)).eventually_lt_const
      (by rw [zero_mul]; positivity))
  filter_upwards [h2.eventually h1, h3] with z hz hz' hz0
  change fderiv ℝ g (z.2 + z.1 • L z.2) (L z.2) < 0
  set u := z.2 with hu
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hz0
  have h4 : fderiv ℝ g (u + z.1 • L u) (L u) =
      (fderiv ℝ g (u + z.1 • L u) - H (u + z.1 • L u)) (L u) + H u (L u) + z.1 * H (L u) (L u) := by
    simp
    ring
  have h5 : ‖L u‖ ≤ M * ‖u‖ := L.le_opNorm u
  have h6 : ‖u + z.1 • L u‖ ≤ (1 + M) * ‖u‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul]
    exact add_le_add_right ((mul_le_of_le_one_left (norm_nonneg _) hz'.1.le).trans h5) _
  have h7 : (fderiv ℝ g (u + z.1 • L u) - H (u + z.1 • L u)) (L u) ≤ c / 4 * ‖u‖ ^ 2 := by
    refine (Real.le_norm_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    calc _ ≤ η * ((1 + M) * ‖u‖) * (M * ‖u‖) := by gcongr; exact hz.trans (by gcongr)
      _ = η * ((1 + M) * M) * ‖u‖ ^ 2 := by ring
      _ ≤ c / 4 * ‖u‖ ^ 2 := by
        gcongr
        rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) four_pos]
        nlinarith
  have h8 : z.1 * H (L u) (L u) ≤ c / 4 * ‖u‖ ^ 2 := by
    refine (Real.le_norm_self _).trans ?_
    rw [norm_mul, Real.norm_eq_abs z.1]
    calc _ ≤ |z.1| * (‖H‖ * (M * ‖u‖) * (M * ‖u‖)) := by
          gcongr
          exact (H.le_opNorm₂ _ _).trans (by gcongr)
      _ = |z.1| * (‖H‖ * M ^ 2) * ‖u‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact hz'.2.le
  rw [h4]
  have h9 : 0 < c * ‖u‖ ^ 2 := by positivity
  linarith [hcH' u]

/-- A subspace is the image of a space of larger dimension. -/
theorem exists_le_range {F : Type*} [AddCommGroup F] [Module ℝ F] [Module.Finite ℝ F]
    (A : Submodule ℝ F) (h : finrank ℝ A ≤ k) :
    ∃ ι : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] F, A ≤ LinearMap.range ι := by
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.1
    (h.trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)).symm)
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  exact ⟨A.subtype ∘ₗ r, fun v hv => ⟨j ⟨v, hv⟩, congrArg A.subtype (DFunLike.congr_fun hr _)⟩⟩

/-- Near a critical point. -/
theorem IsMorseOn.exists_lowering_of_mem [FiniteDimensional ℝ E] (hf : IsMorseOn V f P i)
    (C : GraphChart d V p) (hp : p ∈ P) (hO : O ∈ 𝓝 p) :
    ∃ h h', IsMotion V O h h' ∧ (∀ y ∈ V, f (h y) ≤ f y ∧ (f (h y) = f y → h y = y)) ∧ h p = p ∧
      (∀ᶠ y in 𝓝 p, y ∈ V → h y = y → y = p) ∧ ∀ k, d ≤ i p + k → HasStableDisc k V h p := by
  obtain ⟨A, N, hAN, hN, hdec⟩ := hf.exists_linear C hp
  set π := N.projection A hAN with hπ
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap (2 • π - LinearMap.id)
  have hL : ∀ u, L u = 2 • π u - u := fun _ => rfl
  have hππ : ∀ u, π (π u) = π u := fun u =>
    Submodule.projection_apply_of_mem_left hAN (Submodule.projection_apply_mem _ u)
  have hπL : ∀ u, π (L u) = π u := fun u => by
    rw [hL, map_sub, map_nsmul, hππ, two_smul, add_sub_cancel_right]
  have hL0 : ∀ u, L u = 0 → u = 0 := fun u hu => by
    have h1 := hπL u
    rw [hu, map_zero] at h1
    rw [hL, ← h1, smul_zero, zero_sub, neg_eq_zero] at hu
    exact hu
  obtain ⟨s, hs, h, h', hh, hl, hn⟩ := exists_lowering C hf.contDiff hO L.contDiff
    (hdec.mono fun z hz hz0 => hz fun h0 => hz0 (by rw [h0, map_zero]))
  have hpV := hf.subset hp
  refine ⟨h, h', hh, hl, ?_, ?_, fun k hk => ?_⟩
  · rw [hn.self_of_nhds hpV, sub_self, map_zero, map_zero, smul_zero, add_zero, C.param_zero]
  · filter_upwards [hn, C.isOpen_nhd.mem_nhds C.mem_nhd] with y hy hyC hyV h1
    have h2 := congrArg (fun z => C.proj (z - p)) (hy hyV)
    simp only [C.proj_param] at h2
    rw [h1, left_eq_add, smul_eq_zero] at h2
    rw [← (C.param_proj hyV hyC).2, hL0 _ (h2.resolve_left hs.ne'), C.param_zero]
  · have h1 : finrank ℝ A ≤ k := by
      have h2 := Submodule.finrank_add_eq_of_isCompl hAN
      rw [finrank_euclideanSpace_fin, hN] at h2
      omega
    obtain ⟨ι, hι⟩ := exists_le_range A h1
    have h2 : ∀ᶠ y in 𝓝 p, ‖π (C.proj (y - p))‖ < 1 := by
      refine Tendsto.eventually_lt_const one_pos (Continuous.tendsto'
        ((LinearMap.continuous_of_finiteDimensional π).comp (by fun_prop)).norm p 0 ?_)
      simp
    refine ⟨_, (hn.and (h2.and (C.isOpen_nhd.mem_nhds C.mem_nhd))), C.param ∘ ι,
      C.contDiff_param.comp (LinearMap.toContinuousLinearMap ι).contDiff, fun y hy hU => ?_⟩
    have h3 : ∀ n, h^[n] y ∈ V := fun n => hh.mapsTo.iterate n hy
    have h4 : ∀ n, π (C.proj (h^[n] y - p)) = (1 + s) ^ n • π (C.proj (y - p)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply', (hU n).1 (h3 n), C.proj_param, map_add, map_smul, hπL, ih,
          pow_succ, mul_comm, mul_smul, add_smul, one_smul]
    have h5 : π (C.proj (y - p)) = 0 := by
      by_contra h0
      obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
        (lt_add_of_pos_right 1 hs)).atTop_mul_const
          (norm_pos_iff.2 h0)).eventually_ge_atTop 1).exists
      have h6 := (hU n).2.1
      rw [h4, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (by positivity)] at h6
      exact h6.not_ge hn
    have h6 : C.proj (y - p) ∈ A := (Submodule.projection_apply_eq_zero_iff hAN).1 h5
    obtain ⟨z, hz⟩ := hι h6
    exact ⟨z, by rw [comp_apply, hz]; exact (C.param_proj hy (hU 0).2.2).2⟩

theorem HasStableDisc.congr {h h₁ : E → E} (hh : HasStableDisc k V h p) (he : h₁ =ᶠ[𝓝 p] h) :
    HasStableDisc k V h₁ p := by
  obtain ⟨U, hU, σ, hσ, hs⟩ := hh
  refine ⟨_, inter_mem hU he, σ, hσ, fun y hy h1 => hs y hy fun n => ?_⟩
  have h2 : h^[n] y = h₁^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, (h1 n).2]
  rw [h2]
  exact (h1 n).1

/-- **Descent.** A diffeomorphism lowers the values of `f` at the points of a compact set that are
not critical. -/
theorem IsMorseOn.exists_descent [FiniteDimensional ℝ E] (hf : IsMorseOn V f P i)
    (hV : IsSubmanifold d V) {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ h h', IsMotion V univ h h' ∧ (∀ y ∈ V, f (h y) ≤ f y) ∧ (∀ y ∈ K, f (h y) = f y → y ∈ P) ∧
      ∀ p ∈ P, h p = p ∧ ∀ k, d ≤ i p + k → HasStableDisc k V h p := by
  classical
  have h1 : ∀ x ∈ V, ∃ h h', IsMotion V (P \ {x})ᶜ h h' ∧
      (∀ y ∈ V, f (h y) ≤ f y ∧ (f (h y) = f y → h y = y)) ∧
      (∀ᶠ y in 𝓝 x, y ∈ V → h y = y → y ∈ P) ∧
      (x ∈ P → h x = x ∧ ∀ k, d ≤ i x + k → HasStableDisc k V h x) := by
    intro x hx
    obtain ⟨C⟩ := hV.exists_graphChart hx
    have hO : (P \ {x})ᶜ ∈ 𝓝 x :=
      (hf.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    by_cases hxP : x ∈ P
    · obtain ⟨h, h', hh, hl, h0, hn, hd⟩ := hf.exists_lowering_of_mem C hxP hO
      exact ⟨h, h', hh, hl, hn.mono fun y hy hyV h1 => hy hyV h1 ▸ hxP, fun _ => ⟨h0, hd⟩⟩
    · obtain ⟨h, h', hh, hl, hn⟩ := hf.exists_lowering_of_notMem C hxP hO
      exact ⟨h, h', hh, hl, hn.mono fun y hy hyV h1 => absurd h1 (hy hyV), fun h => absurd h hxP⟩
  choose! h h' hh hl hn hP using h1
  -- finitely many of them
  have hT : ∀ T : Finset E, (T : Set E) ⊆ V → ∃ k k', IsMotion V univ k k' ∧
      (∀ y ∈ V, f (k y) ≤ f y ∧ (f (k y) = f y → k y = y ∧ ∀ x ∈ T, h x y = y)) ∧
        ∀ p ∈ P, k =ᶠ[𝓝 p] if p ∈ T then h p else id := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨id, id, isMotion_id.mono (empty_subset _),
        fun y _ => ⟨le_rfl, fun _ => by simp⟩, fun p _ => by simp⟩
    | insert x T hxT ih =>
      intro hT
      rw [Finset.coe_insert, insert_subset_iff] at hT
      obtain ⟨k, k', hk, hkl, hkP⟩ := ih hT.2
      refine ⟨h x ∘ k, k' ∘ h' x, ((hh x hT.1).comp hk).mono (subset_univ _), fun y hy => ?_,
        fun p hp => ?_⟩
      · obtain ⟨h1, h2⟩ := hl x hT.1 (k y) (hk.mapsTo hy)
        obtain ⟨h3, h4⟩ := hkl y hy
        refine ⟨h1.trans h3, fun h5 => ?_⟩
        rw [comp_apply] at h5
        obtain ⟨h6, h7⟩ := h4 (le_antisymm h3 (h5 ▸ h1))
        rw [h6] at h5
        have h8 := (hl x hT.1 y hy).2 h5
        rw [comp_apply, h6]
        refine ⟨h8, fun z hz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        exacts [h8, h7 z hz]
      · by_cases hpx : p = x
        · subst hpx
          have h1 := hkP p hp
          rw [if_neg hxT] at h1
          rw [if_pos (Finset.mem_insert_self _ _)]
          exact h1.fun_comp (h p)
        · have h1 : ∀ᶠ y in 𝓝 p, h x y = y := by
            obtain ⟨L, hL, hLc, hL'⟩ := (hh x hT.1).exists_isCompact
            have h2 : p ∉ L := fun h3 => hL h3 ⟨hp, hpx⟩
            exact eventually_of_mem (hLc.isClosed.isOpen_compl.mem_nhds h2) hL'
          have h2 : k p = p := by
            rw [(hkP p hp).self_of_nhds]
            split_ifs
            exacts [(hP p (hf.subset hp) hp).1, rfl]
          have h3 : Tendsto k (𝓝 p) (𝓝 p) := hk.contDiff.continuous.tendsto' p p h2
          have h4 : h x ∘ k =ᶠ[𝓝 p] k := h3.eventually h1
          have h5 : p ∈ insert x T ↔ p ∈ T := by simp [hpx]
          simp only [h5]
          exact h4.trans (hkP p hp)
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover (fun x => {y | y ∈ V → h x y = y → y ∈ P})
    fun x hx => hn x (hKV hx)
  obtain ⟨k, k', hk, hkl, hkP⟩ := hT (t ∪ hf.finite.toFinset) (by
    rw [Finset.coe_union, hf.finite.coe_toFinset]
    exact union_subset (fun x hx => hKV (ht x hx)) hf.subset)
  refine ⟨k, k', hk, fun y hy => (hkl y hy).1, fun y hy h1 => ?_, fun p hp => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hKt hy)
    exact hxy (hKV hy) (((hkl y (hKV hy)).2 h1).2 x (Finset.mem_union_left _ hx))
  · have h1 := hkP p hp
    rw [if_pos (Finset.mem_union_right _ (hf.finite.mem_toFinset.2 hp))] at h1
    obtain ⟨h2, h3⟩ := hP p (hf.subset hp) hp
    exact ⟨h1.self_of_nhds.trans h2, fun k hk => (h3 k hk).congr h1⟩

/-- **The points that do not come down** lie on countably many discs. -/
theorem exists_discs [FiniteDimensional ℝ E] {h h' : E → E} (hh : IsMotion V univ h h')
    (hf : Continuous f) (hP : P.Finite) {K : Set E} (hK : IsCompact K) {c c₁ : ℝ}
    (hK' : ∀ y ∈ V, f y ≤ c₁ → y ∈ K) (hle : ∀ y ∈ V, f (h y) ≤ f y)
    (hlt : ∀ y ∈ K, f (h y) = f y → y ∈ P) (hKV : K ⊆ V) (hfix : ∀ p ∈ P, h p = p)
    (hd : ∀ p ∈ P, c ≤ f p → HasStableDisc k V h p) :
    ∃ σ : P × ℕ → EuclideanSpace ℝ (Fin k) → E, (∀ j, ContDiff ℝ ∞ (σ j)) ∧
      ∀ y ∈ V, f y ≤ c₁ → (∀ n, c ≤ f (h^[n] y)) → ∃ j, y ∈ range (σ j) := by
  have h1 : ∀ p ∈ P, ∃ U ∈ 𝓝 p, ∃ σ : EuclideanSpace ℝ (Fin k) → E, ContDiff ℝ ∞ σ ∧
      ∀ y ∈ V, (∀ n, h^[n] y ∈ U ∧ c ≤ f (h^[n] y)) → y ∈ range σ := by
    intro p hp
    by_cases hc : c ≤ f p
    · obtain ⟨U, hU, σ, hσ, h1⟩ := hd p hp hc
      exact ⟨U, hU, σ, hσ, fun y hy h2 => h1 y hy fun n => (h2 n).1⟩
    · exact ⟨{y | f y < c}, hf.continuousAt.eventually_lt_const (not_le.1 hc), fun _ => p,
        contDiff_const, fun y _ h2 => absurd (h2 0).2 (not_le.2 (h2 0).1)⟩
  choose! U hU σ hσ hUσ using h1
  obtain ⟨D, hD, hdisj⟩ := hP.t2_separation
  have hhc := hh.contDiff.continuous
  let W : E → Set E := fun p => interior (U p ∩ (D p ∩ h ⁻¹' D p))
  have hW : ∀ p ∈ P, p ∈ W p := fun p hp => mem_interior_iff_mem_nhds.2 (inter_mem (hU p hp)
    (inter_mem ((hD p).2.mem_nhds (hD p).1) (hhc.continuousAt.preimage_mem_nhds (by
      rw [hfix p hp]
      exact (hD p).2.mem_nhds (hD p).1))))
  have hWU : ∀ p, W p ⊆ U p ∩ (D p ∩ h ⁻¹' D p) := fun p => interior_subset
  have hZ : IsCompact (K \ ⋃ p ∈ P, W p) :=
    hK.diff (isOpen_biUnion fun p _ => isOpen_interior)
  obtain ⟨κ, hκ, hZκ⟩ := hZ.exists_forall_le' (f := fun y => f y - f (h y)) (a := 0)
    (hf.sub (hf.comp hhc)).continuousOn fun y hy => sub_pos.2 (lt_of_le_of_ne (hle y (hKV hy.1))
      fun h2 => hy.2 (mem_biUnion (hlt y hy.1 h2) (hW y (hlt y hy.1 h2))))
  refine ⟨fun j => h'^[j.2] ∘ σ j.1, fun j => (hh.iterate j.2).contDiff_inv.comp (hσ j.1 j.1.2),
    fun y hy hy1 hyc => ?_⟩
  have hV : ∀ n, h^[n] y ∈ V := fun n => hh.mapsTo.iterate n hy
  have hanti : Antitone fun n => f (h^[n] y) := antitone_nat_of_succ_le fun n => by
    rw [iterate_succ_apply']
    exact hle _ (hV n)
  have hlim := tendsto_atTop_ciInf hanti ⟨c, by rintro _ ⟨n, rfl⟩; exact hyc n⟩
  have hlim' := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hlim'
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hlim'.eventually_lt_const hκ)
  have hmW : ∀ n ≥ m, ∃ p ∈ P, h^[n] y ∈ W p := fun n hn => by
    by_contra h2
    push Not at h2
    have h3 := hZκ _ ⟨hK' _ (hV n) ((hanti (Nat.zero_le n)).trans hy1), fun h4 => by
      obtain ⟨p, hp, h5⟩ := mem_iUnion₂.1 h4
      exact h2 p hp h5⟩
    have h4 := hm n hn
    simp only [comp_apply, iterate_succ_apply'] at h4
    exact h4.not_ge h3
  obtain ⟨p, hp, hpW⟩ := hmW m le_rfl
  have h2 : ∀ n, h^[m + n] y ∈ W p := by
    intro n
    induction n with
    | zero => exact hpW
    | succ n ih =>
      obtain ⟨q, hq, hqW⟩ := hmW (m + (n + 1)) (Nat.le_add_right _ _)
      have h3 : h^[m + (n + 1)] y ∈ D p := by
        rw [← add_assoc, iterate_succ_apply']
        exact (hWU p ih).2.2
      have h4 : q = p := by
        by_contra h5
        exact (hdisj hq hp h5).notMem_of_mem_left (hWU q hqW).2.1 h3
      exact h4 ▸ hqW
  obtain ⟨z, hz⟩ := hUσ p hp (h^[m] y) (hV m) fun n => by
    rw [← iterate_add_apply, add_comm]
    exact ⟨(hWU p (h2 n)).1, hyc _⟩
  exact ⟨(⟨p, hp⟩, m), z, (congrArg h'^[m] hz).trans ((hh.iterate m).leftInverse y)⟩

end SymplecticKhovanov
