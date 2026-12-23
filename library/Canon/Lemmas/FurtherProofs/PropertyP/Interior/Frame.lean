/-
Interior sup bounds for differential inequalities of Dirac type on framed four-manifolds.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartNorm
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Sup

/-!
# Interior sup bounds on framed manifolds

Let `K` be a compact subset of an open set `O` of a four-manifold with frame `e`, and `γ` a symbol
of Dirac type.  If `‖∑ i, γ i (e i v)‖ ≤ B ‖v‖ + f` on `O`, then `v` is bounded on `K` by `f` and
the norm of `v` in `L^q`, for every finite `q ≥ 1`.  If
`‖∑ i, γ i (e i v)‖ ≤ B (1 + ‖v‖ + ‖v‖ ^ 2)` on `O` and the norm of `v` in `L^4` is small, then `v`
is small on `K`.

## Main results

* `FurtherProofs.PropertyP.exists_coordinateBall`: a function near a point, read in coordinates.
* `FurtherProofs.PropertyP.IsDiracSymbol.exists_enorm_le_eLpNorm`: the linear inequality.
* `FurtherProofs.PropertyP.IsDiracSymbol.exists_norm_le_of_eLpNorm_le`: the quadratic
  inequality.
-/

open MeasureTheory Module Filter Topology Metric Set Manifold
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

/-- Fields of class `C¹` which are independent at the points of a compact set are bounded there. -/
theorem exists_isFieldBound {X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hX : ∀ j, ContDiff ℝ 1 (X j)) {K : Set (EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K)
    (hl : ∀ x ∈ K, LinearIndependent ℝ fun j => X j x) :
    ∃ (c : ℝ) (Λ : ℝ≥0), 0 < c ∧ c ≤ 1 ∧ IsFieldBound c Λ X K := by
  have h1 : ∀ j, ∃ C : ℝ, ∀ x ∈ K, ‖fderiv ℝ (X j) x‖ ≤ C := fun j =>
    hK.exists_bound_of_continuousOn ((hX j).continuous_fderiv one_ne_zero).continuousOn
  choose C hC using h1
  set g : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun z => ∑ j, z.2 j • X j z.1
  have hg : Continuous g := continuous_finsetSum _ fun j _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd).smul
      ((hX j).continuous.comp continuous_fst)
  have hS : IsCompact (K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    hK.prod (isCompact_sphere _ _)
  obtain ⟨m, hm, hm'⟩ := hS.exists_forall_le' hg.norm.continuousOn (a := 0) fun z hz => by
    refine norm_pos_iff.2 fun h => ?_
    have h2 := Fintype.linearIndependent_iff.1 (hl z.1 hz.1) (fun j => z.2 j) h
    have h3 : z.2 = 0 := PiLp.ext h2
    have h4 := hz.2
    rw [h3] at h4
    simp at h4
  obtain ⟨N, hN⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  have key : ∀ x ∈ K, ∀ y : EuclideanSpace ℝ (Fin 4), y ≠ 0 →
      ‖∑ j, y j • X j x‖ = ‖y‖ * ‖g (x, ‖y‖⁻¹ • y)‖ ∧
        (x, ‖y‖⁻¹ • y) ∈ K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x hx y hy => by
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    refine ⟨?_, hx, by simp [norm_smul, hy']⟩
    have : g (x, ‖y‖⁻¹ • y) = ‖y‖⁻¹ • ∑ j, y j • X j x := by
      simp [g, Finset.smul_sum, smul_smul]
    rw [this, norm_smul, norm_inv, norm_norm, mul_inv_cancel_left₀ hy']
  set c : ℝ := min 1 (min m (max N 1)⁻¹)
  have hN1 : 0 < max N 1 := lt_max_of_lt_right one_pos
  have hc : 0 < c := lt_min one_pos (lt_min hm (inv_pos.2 hN1))
  refine ⟨c, ∑ j, (C j).toNNReal, hc, min_le_left _ _, hX, fun j x hx => ?_, fun x hx y => ?_,
    fun x hx y => ?_⟩
  · refine (hC j x hx).trans ((Real.le_coe_toNNReal _).trans ?_)
    exact NNReal.coe_le_coe.2 (Finset.single_le_sum (f := fun j => (C j).toNNReal)
      (fun _ _ => zero_le) (Finset.mem_univ j))
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · obtain ⟨h2, h3⟩ := key x hx y hy
      rw [h2, mul_comm]
      have h4 : c ≤ m := (min_le_right _ _).trans (min_le_left _ _)
      exact mul_le_mul_of_nonneg_left (h4.trans (hm' _ h3)) (norm_nonneg _)
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · obtain ⟨h2, h3⟩ := key x hx y hy
      rw [h2, mul_comm]
      have h4 : max N 1 ≤ c⁻¹ := by
        rw [← inv_inv (max N 1)]
        exact inv_anti₀ hc ((min_le_right _ _).trans (min_le_right _ _))
      exact mul_le_mul_of_nonneg_right (((hN _ h3).trans (le_max_left _ _)).trans h4)
        (norm_nonneg _)

/-- A function of class `C¹` on an open set, cut off by a function with support in it. -/
private theorem contDiff_smul_of_tsupport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) {U : Set E}
    (hU : IsOpen U) (hs : tsupport χ ⊆ U) {f : E → F} (hf : ContDiffOn ℝ 1 f U) :
    ContDiff ℝ 1 fun y => χ y • f y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hs hy)))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- **Coordinates about a point** `p` of an open set `O`: a map `ψ` from a ball onto a neighbourhood
of `p`, and fields `X j` on the ball which are the frame in these coordinates.  A function on `O`
of class `C¹` is read in them as a function `w` of class `C¹` on the whole space. -/
theorem exists_coordinateBall (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (he : IsLocalFrameOn I E ∞ e univ) {O : Set M} (hO : IsOpen O)
    {p : M} (hp : p ∈ O) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    ∃ (a : EuclideanSpace ℝ (Fin 4)) (R c : ℝ) (Λ C : ℝ≥0)
      (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (ψ : EuclideanSpace ℝ (Fin 4) → M),
      0 < R ∧ R ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ IsFieldBound c Λ X (ball a R) ∧
      ψ '' closedBall a (R / 2) ∈ 𝓝 p ∧ MapsTo ψ (ball a R) O ∧
      ∀ v : M → V, ContMDiffOn I 𝓘(ℝ, V) 1 v O → ∃ w : EuclideanSpace ℝ (Fin 4) → V,
        ContDiff ℝ 1 w ∧
        eLpNorm w q (volume.restrict (ball a R)) ≤
          C * eLpNorm v q ((frameVolume e).restrict O) ∧
        ∀ y ∈ ball a R, w y = v (ψ y) ∧
          ∀ j, fderiv ℝ w y (X j y) = frameDeriv e j v (ψ y) := by
  set φ := extChartAt I p
  have hs := mem_extChartAt_source (I := I) p
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) p
  obtain ⟨b, -⟩ := exists_basis_chartVectorField he p (φ.map_source hs)
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (by rw [finrank_eq_card_basis b, finrank_euclideanSpace])
  have hTO : IsOpen (φ.target ∩ φ.symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage hT hO
  set a := L (φ p)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hTO.preimage L.symm.continuous) a
    (by
      show L.symm (L (φ p)) ∈ φ.target ∩ φ.symm ⁻¹' O
      rw [L.symm_apply_apply]
      exact ⟨φ.map_source hs, by rw [mem_preimage, φ.left_inv hs]; exact hp⟩)
  set R : ℝ := min 1 (r / 3)
  have hR : 0 < R := lt_min one_pos (by positivity)
  have hRr : 2 * R < r := by
    have : R ≤ r / 3 := min_le_right _ _
    linarith
  let χ : ContDiffBump a := ⟨R, 2 * R, hR, by linarith⟩
  have hχ1 : ∀ y ∈ closedBall a R, χ y = 1 := fun y hy => χ.one_of_mem_closedBall hy
  have hχs : tsupport χ ⊆ ball a r := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball hRr
  have hχc : ContDiff ℝ 1 χ := χ.contDiff
  -- the fields
  set X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun j y =>
    χ y • L (chartVectorField (e j) p (L.symm y))
  have hX : ∀ j, ContDiff ℝ 1 (X j) := fun j =>
    contDiff_smul_of_tsupport hχc isOpen_ball hχs
      ((L.contDiff.comp_contDiffOn ((contDiffOn_chartVectorField
        (contMDiff_totalSpace_of_isLocalFrameOn he j) p).comp L.symm.contDiff.contDiffOn
          fun y hy => (hball hy).1)).of_le (by simp))
  have hX1 : ∀ y ∈ closedBall a R, ∀ j, X j y = L (chartVectorField (e j) p (L.symm y)) :=
    fun y hy j => by simp only [X, hχ1 y hy, one_smul]
  have hRball : closedBall a R ⊆ ball a r := closedBall_subset_ball (by linarith)
  obtain ⟨c, Λ, hc, hc1, hb⟩ := exists_isFieldBound hX (isCompact_closedBall a R) fun y hy => by
    obtain ⟨b', hb', -⟩ := exists_basis_chartVectorField he p (hball (hRball hy)).1
    have h1 : (fun j => X j y) = L ∘ b' := funext fun j => by
      rw [hX1 y hy, Function.comp_apply, hb']
    rw [h1]
    exact b'.linearIndependent.map' L.toLinearEquiv.toLinearMap L.toLinearEquiv.ker
  -- the volume
  set ψ : EuclideanSpace ℝ (Fin 4) → M := φ.symm ∘ L.symm
  have hψ : ContinuousOn ψ (ball a r) := (continuousOn_extChartAt_symm p).comp
    L.symm.continuous.continuousOn fun y hy => (hball hy).1
  set S : Set M := ψ '' closedBall a R
  have hS : IsCompact S := (isCompact_closedBall a R).image_of_continuousOn (hψ.mono hRball)
  have hSO : S ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hball (hRball hy)).2
  have hSs : S ⊆ (chartAt H p).source := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source I]
    exact φ.map_target (hball (hRball hy)).1
  obtain ⟨C, hC⟩ := SobolevEmbedding.exists_eLpNorm_chartExtend (V := V) he p hS hSs hq
  set μ := (finBasis ℝ E).addHaar
  have hν : ((volume : Measure (EuclideanSpace ℝ (Fin 4))).map L.symm).IsAddHaarMeasure :=
    L.symm.isAddHaarMeasure_map volume
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (volume : Measure (EuclideanSpace ℝ (Fin 4))).map L.symm = k • μ :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ μ⟩
  refine ⟨a, R, c, Λ, k ^ q.toReal⁻¹ * C, X, ψ, hR, min_le_left _ _, hc, hc1,
    ⟨hb.contDiff, fun j y hy => hb.norm_fderiv_le j y (ball_subset_closedBall hy),
      fun y hy => hb.le_norm_sum y (ball_subset_closedBall hy),
      fun y hy => hb.norm_sum_le y (ball_subset_closedBall hy)⟩, ?_, fun y hy =>
    (hball (hRball (ball_subset_closedBall hy))).2, fun v hv => ?_⟩
  · have hN : φ.source ∩ (fun x => L (φ x)) ⁻¹' closedBall a (R / 2) ∈ 𝓝 p :=
      inter_mem (extChartAt_source_mem_nhds p)
        ((L.continuous.continuousAt.comp (continuousAt_extChartAt (I := I) p)).preimage_mem_nhds
          (closedBall_mem_nhds _ (by positivity)))
    filter_upwards [hN] with x hx
    exact ⟨L (φ x), hx.2, by simp [ψ, φ.left_inv hx.1]⟩
  · have hvψ : ContDiffOn ℝ 1 (v ∘ ψ) (ball a r) :=
      (contMDiffOn_iff_contDiffOn.1 (hv.comp (((contMDiffOn_extChartAt_symm (n := ∞) p).of_le
        (by simp)).mono inter_subset_left) inter_subset_right)).comp
        L.symm.contDiff.contDiffOn hball
    refine ⟨fun y => χ y • v (ψ y), contDiff_smul_of_tsupport hχc isOpen_ball hχs hvψ, ?_,
      fun y hy => ⟨?_, fun j => ?_⟩⟩
    · have hvS : AEStronglyMeasurable (S.indicator v) (frameVolume e) :=
        (aestronglyMeasurable_indicator_iff hS.measurableSet).2
          ((hv.continuousOn.mono hSO).aestronglyMeasurable_of_isCompact hS hS.measurableSet)
      obtain ⟨h1, h2, -⟩ := hC (S.indicator v) hvS fun x hx => indicator_of_notMem hx _
      set Q := SobolevEmbedding.chartExtend I p (S.indicator v)
      calc eLpNorm (fun y => χ y • v (ψ y)) q (volume.restrict (ball a R))
          = eLpNorm (Q ∘ L.symm) q (volume.restrict (ball a R)) := by
            refine eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ ?_))
            intro y hy
            have hy' := ball_subset_closedBall hy
            have h3 : S.indicator v (ψ y) = v (ψ y) := indicator_of_mem (mem_image_of_mem ψ hy') v
            simp only [Function.comp_apply, Q]
            rw [SobolevEmbedding.chartExtend_apply p _ (hball (hRball hy')).1, hχ1 y hy', one_smul]
            exact h3.symm
        _ ≤ eLpNorm (Q ∘ L.symm) q volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm Q q (k • μ) := by
            rw [← hk, eLpNorm_map_measure _ L.symm.continuous.aemeasurable]
            rw [hk]
            exact h1.smul_measure _
        _ = (k ^ q.toReal⁻¹ : ℝ≥0) * eLpNorm Q q μ := eLpNorm_smul_measure_of_ne_top' hq k Q
        _ ≤ (k ^ q.toReal⁻¹ : ℝ≥0) * (C * eLpNorm v q ((frameVolume e).restrict O)) := by
            gcongr
            refine h2.trans ?_
            gcongr
            rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet]
            exact eLpNorm_mono_measure _ (Measure.restrict_mono hSO le_rfl)
        _ = _ := by rw [ENNReal.coe_mul, mul_assoc]
    · show χ y • v (ψ y) = v (ψ y)
      rw [hχ1 y (ball_subset_closedBall hy), one_smul]
    · have hy' := ball_subset_closedBall hy
      have h1 : (fun y => χ y • v (ψ y)) =ᶠ[𝓝 y] (v ∘ φ.symm) ∘ L.symm := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        rw [hχ1 z (ball_subset_closedBall hz), one_smul]
        rfl
      rw [h1.fderiv_eq, L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply, hX1 y hy',
        ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
      exact fderiv_comp_extChartAt_symm_chartVectorField (e j) p (hball (hRball hy')).1
        ((hv.contMDiffAt (hO.mem_nhds (hball (hRball hy')).2)).mdifferentiableAt (by simp))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}

/-- **The interior bound for the linear inequality** on a framed manifold. -/
theorem IsDiracSymbol.exists_enorm_le_eLpNorm (h : IsDiracSymbol γ)
    (he : IsLocalFrameOn I E ∞ e univ) {K O : Set M} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) {B : ℝ} (hB : 0 ≤ B) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ v : M → V, ContMDiffOn I 𝓘(ℝ, V) 1 v O → ∀ f : ℝ≥0,
      (∀ x ∈ O, ‖∑ i, γ i (frameDeriv e i v x)‖ ≤ B * ‖v x‖ + f) →
      ∀ x ∈ K, ‖v x‖ₑ ≤ C * (f + eLpNorm v q ((frameVolume e).restrict O)) := by
  refine hK.induction_on (p := fun S => ∃ C : ℝ≥0, ∀ v : M → V, ContMDiffOn I 𝓘(ℝ, V) 1 v O →
      ∀ f : ℝ≥0, (∀ x ∈ O, ‖∑ i, γ i (frameDeriv e i v x)‖ ≤ B * ‖v x‖ + f) →
      ∀ x ∈ S, ‖v x‖ₑ ≤ C * (f + eLpNorm v q ((frameVolume e).restrict O)))
    ⟨0, fun _ _ _ _ _ hx => hx.elim⟩
    (fun S T hST ⟨C, hC⟩ => ⟨C, fun v hv f hf x hx => hC v hv f hf x (hST hx)⟩)
    (fun S T ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun v hv f hf x hx => ?_⟩) fun p hp => ?_
  · rcases hx with hx | hx
    · exact (hC v hv f hf x hx).trans (by gcongr; exact le_max_left _ _)
    · exact (hC' v hv f hf x hx).trans (by gcongr; exact le_max_right _ _)
  · obtain ⟨a, R, c, Λ, C, X, ψ, hR, hR1, hc, hc1, hX, hN, hψ, hw⟩ :=
      exists_coordinateBall V he hO (hKO hp) hq
    obtain ⟨C₀, hC₀, hC⟩ := h.exists_norm_le_integral hc hc1 Λ hR hR1 hB
    set t : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal
    have ht : 0 ≤ t := by
      have : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hq1
      simpa [t] using inv_le_one_of_one_le₀ this
    set m : ℝ≥0∞ := volume (ball a R) ^ t
    have hm : (m.toNNReal : ℝ≥0∞) = m :=
      ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg ht measure_ball_lt_top.ne)
    set D : ℝ≥0 := max 1 (C * m.toNNReal)
    have hD : (1 : ℝ≥0∞) ≤ D := by exact_mod_cast le_max_left _ _
    have hD' : (C * m.toNNReal : ℝ≥0∞) ≤ D := by exact_mod_cast le_max_right _ _
    refine ⟨ψ '' closedBall a (R / 2), mem_nhdsWithin_of_mem_nhds hN,
      C₀.toNNReal * D, fun v hv f hf x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨w, hwc, hwq, hwv⟩ := hw v hv
    have hy' : y ∈ ball a R := closedBall_subset_ball (by linarith) hy
    have h1 := hC X w a hX hwc f f.2 (fun z hz => by
      rw [(hwv z hz).1]
      simp only [(hwv z hz).2]
      exact hf _ (hψ hz)) y hy
    have hwi : Integrable w (volume.restrict (ball a R)) :=
      (hwc.continuous.continuousOn.integrableOn_compact (isCompact_closedBall a R)).mono_set
        ball_subset_closedBall
    have h2 : ENNReal.ofReal (∫ z in ball a R, ‖w z‖) ≤
        C * m.toNNReal * eLpNorm v q ((frameVolume e).restrict O) := by
      rw [ofReal_integral_norm_eq_lintegral_enorm hwi, ← eLpNorm_one_eq_lintegral_enorm]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 hwi.aestronglyMeasurable).trans ?_
      rw [Measure.restrict_apply_univ, hm, mul_right_comm]
      exact mul_le_mul_left hwq _
    rw [← (hwv y hy').1, ← ofReal_norm, ENNReal.coe_mul, mul_assoc]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_add f.coe_nonneg (by positivity),
      ENNReal.ofReal_coe_nnreal, mul_add (D : ℝ≥0∞)]
    exact mul_le_mul_right (add_le_add (le_mul_of_one_le_left' hD)
      (h2.trans (mul_le_mul_left hD' _))) _

/-- **The interior bound for the quadratic inequality** on a framed manifold. -/
theorem IsDiracSymbol.exists_norm_le_of_eLpNorm_le (h : IsDiracSymbol γ)
    (he : IsLocalFrameOn I E ∞ e univ) {K O : Set M} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) {B : ℝ} (hB : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : M → V, ContMDiffOn I 𝓘(ℝ, V) 1 v O →
      (∀ x ∈ O, ‖∑ i, γ i (frameDeriv e i v x)‖ ≤ B * (1 + ‖v x‖ + ‖v x‖ ^ 2)) →
      eLpNorm v 4 ((frameVolume e).restrict O) ≤ ε → ∀ x ∈ K, ‖v x‖ ≤ δ := by
  refine hK.induction_on (p := fun S => ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : M → V,
      ContMDiffOn I 𝓘(ℝ, V) 1 v O →
      (∀ x ∈ O, ‖∑ i, γ i (frameDeriv e i v x)‖ ≤ B * (1 + ‖v x‖ + ‖v x‖ ^ 2)) →
      eLpNorm v 4 ((frameVolume e).restrict O) ≤ ε → ∀ x ∈ S, ‖v x‖ ≤ δ)
    ⟨1, one_pos, fun _ _ _ _ _ hx => hx.elim⟩
    (fun S T hST ⟨ε, hε, hC⟩ => ⟨ε, hε, fun v hv hf hvε x hx => hC v hv hf hvε x (hST hx)⟩)
    (fun S T ⟨ε, hε, hC⟩ ⟨ε', hε', hC'⟩ => ⟨min ε ε', lt_min hε hε', fun v hv hf hvε x hx => ?_⟩)
    fun p hp => ?_
  · rcases hx with hx | hx
    · exact hC v hv hf (hvε.trans (by exact_mod_cast min_le_left _ _)) x hx
    · exact hC' v hv hf (hvε.trans (by exact_mod_cast min_le_right _ _)) x hx
  · obtain ⟨a, R, c, Λ, C, X, ψ, hR, -, hc, hc1, hX, hN, hψ, hw⟩ :=
      exists_coordinateBall V he hO (hKO hp) (q := 4) (by simp)
    obtain ⟨ε₀, hε₀, hC⟩ := h.exists_norm_le_of_small hc hc1 Λ hR hB hδ
    set η : ℝ≥0 := min 1 ε₀.toNNReal
    have hη : 0 < η := lt_min one_pos (Real.toNNReal_pos.2 hε₀)
    have hη4 : (η : ℝ) ^ 4 ≤ ε₀ := by
      have h1 : (η : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
      have h2 : (η : ℝ) ≤ ε₀ := by
        rw [← Real.coe_toNNReal _ hε₀.le]
        exact_mod_cast min_le_right _ _
      exact (pow_le_of_le_one η.coe_nonneg h1 (by norm_num)).trans h2
    refine ⟨ψ '' closedBall a (R / 2), mem_nhdsWithin_of_mem_nhds hN, η / (C + 1), by positivity,
      fun v hv hf hvε x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨w, hwc, hwq, hwv⟩ := hw v hv
    have hy' : y ∈ ball a R := closedBall_subset_ball (by linarith) hy
    rw [← (hwv y hy').1]
    refine hC X w a hX hwc (fun z hz => ?_) ?_ y hy
    · rw [(hwv z hz).1]
      simp only [(hwv z hz).2]
      exact hf _ (hψ hz)
    · have h1 : eLpNorm w 4 (volume.restrict (ball a R)) ≤ η := by
        refine (hwq.trans (mul_le_mul_right hvε _)).trans ?_
        rw [← ENNReal.coe_mul]
        refine ENNReal.coe_le_coe.2 ?_
        rw [mul_div_assoc']
        refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
        rw [mul_comm]
        gcongr
        exact le_self_add
      have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := w) (μ := volume.restrict (ball a R))
        (p := 4) (by norm_num)
      have h4 : ((4 : ℝ≥0) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      simp only [h4, ENNReal.rpow_natCast] at h2
      have h3 : ∫⁻ z in ball a R, ENNReal.ofReal (‖w z‖ ^ 4) ≤ (η ^ 4 : ℝ≥0) := by
        simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [← h2, ENNReal.coe_pow]
        exact pow_le_pow_left' h1 4
      have h5 : ∫ z in ball a R, ‖w z‖ ^ 4 =
          (∫⁻ z in ball a R, ENNReal.ofReal (‖w z‖ ^ 4)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => by positivity)
          (hwc.continuous.norm.pow 4).aestronglyMeasurable
      rw [h5]
      refine (ENNReal.toReal_mono ENNReal.coe_ne_top h3).trans ?_
      rwa [ENNReal.coe_toReal, NNReal.coe_pow]

end FurtherProofs.PropertyP
