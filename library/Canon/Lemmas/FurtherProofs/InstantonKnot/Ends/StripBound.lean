/-
Bounds for one-forms on closed four-manifolds and on strips of a cylinder.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ChartBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union

/-!
# Bounds on strips

Let `a` be a one-form on a cylinder over a closed three-manifold, with values in a bundle with
curvature at most `K`.  If `a` and `(d*, d⁺) a` are bounded by `m` on a strip of width `r ≤ 1`, then
on its central slice `a` is at most a constant times `(r + r² K) m` plus `r⁻²` times its norm in
`L²` over the strip.  The same holds on closed four-manifolds.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.translate`: a bundle translated in time.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_norm_le_of_valueSymbol`: closed four-manifolds.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_norm_le_strip_near`,
  `FurtherProofs.InstantonKnot.MetricBundle.exists_norm_le_strip`: strips.
-/

open Set Metric MeasureTheory Module Manifold
open scoped Manifold ContDiff RealInnerProductSpace NNReal ENNReal Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (IsFrameChart IsFieldBound exists_isFrameChart)

/-- The model space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}

/-- The mean of a section over a ball in a chart. -/
private theorem integral_norm_le_of_chart {p : E₄ → T.piece k} {r : T.piece k → E₄} {R θ ρ : ℝ}
    (h : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ) (hρ : 0 < ρ) (hρR : ρ < R)
    {a : M → V} (ha : F.IsSmooth a) {S : Set M} (hpS : ∀ y ∈ ball (0 : E₄) ρ, (p y : M) ∈ S)
    (hi : IntegrableOn (fun x => ‖a x‖ ^ 2) S T.volume) : ∫ y in ball (0 : E₄) ρ, ‖a (p y)‖ ≤
      √(2 * volume.real (ball (0 : E₄) 1)) * ρ ^ 2 * √(∫ x in S, ‖a x‖ ^ 2 ∂T.volume) := by
  have hsub := ball_subset_ball (x := (0 : E₄)) hρR.le
  have hr : Continuous fun z : T.piece k => ‖a z‖ := by
    have h1 : Continuous fun z : T.piece k => F.read k a z := by
      refine ContMDiff.continuous (I := I) (I' := 𝓘(ℝ, V)) (n := ∞) fun z => ?_
      exact (ha.contMDiffAt z.2).comp z (contMDiff_subtype_val z)
    exact h1.norm.congr fun z => (F.turn k z).norm_map _
  have hc : ContinuousOn (fun y => ‖a (p y)‖) (closedBall 0 ρ) :=
    hr.comp_continuousOn (h.contMDiffOn.continuousOn.mono (closedBall_subset_ball hρR))
  have hint {g : E₄ → ℝ} (hg : ContinuousOn g (closedBall 0 ρ)) :
      Integrable g (volume.restrict (ball 0 ρ)) :=
    (hg.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
  have hi2 : Integrable (fun y => ‖a (p y)‖ ^ 2) (volume.restrict (ball 0 ρ)) := hint (hc.pow 2)
  have h1 : (∫ y in ball (0 : E₄) ρ, ‖a (p y)‖) ^ 2 ≤
      volume.real (ball (0 : E₄) ρ) * ∫ y in ball (0 : E₄) ρ, ‖a (p y)‖ ^ 2 := by
    simpa using DiracSystem.sq_integral_mul_le (ν := volume.restrict (ball (0 : E₄) ρ))
      (h := fun _ => 1) (f := fun y => ‖a (p y)‖) (fun _ => zero_le_one) (hint continuousOn_const)
      (by simpa only [one_mul] using hint hc) (by simpa only [one_mul] using hi2)
  have h2 : ∫ y in ball (0 : E₄) ρ, ‖a (p y)‖ ^ 2 ≤ 2 * ∫ x in S, ‖a x‖ ^ 2 ∂T.volume := by
    have h3 := (h.setLIntegral_image_le measurableSet_ball hsub
      (f := fun z => ENNReal.ofReal (‖a z‖ ^ 2)) (hr.measurable.pow_const 2).ennreal_ofReal).2
    have h4 : ∫⁻ z in p '' ball 0 ρ, ENNReal.ofReal (‖a z‖ ^ 2) ∂frameVolume (T.gaugeFrame k) ≤
        ∫⁻ x in S, ENNReal.ofReal (‖a x‖ ^ 2) ∂T.volume := by
      have he : MeasurableEmbedding (Subtype.val : T.piece k → M) :=
        .subtype_coe (T.isOpen_source k).measurableSet
      refine (lintegral_mono_set (t := Subtype.val ⁻¹' S) (image_subset_iff.2 hpS)).trans ?_
      rw [← he.lintegral_map (fun x => ENNReal.ofReal (‖a x‖ ^ 2)), ← he.restrict_map,
        T.map_frameVolume_gaugeFrame k]
      exact lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl
    have h5 : (0 : ℝ) ≤ ∫ x in S, ‖a x‖ ^ 2 ∂T.volume := integral_nonneg fun _ => sq_nonneg _
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul zero_le_two,
      ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    exact h3.trans (by simpa using mul_le_mul_right h4 2)
  refine (abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity)).2
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hρ, ENNReal.toReal_mul, ← measureReal_def,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

end Chart

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

/-- **The bound near a point**, by the values near it where a function `τ` takes close values. -/
theorem exists_norm_le_near (T : MetricFrame I M 4) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    {x₀ : M} {W : Set M} (hW : W ∈ 𝓝 x₀) : ∃ U ∈ 𝓝 x₀, ∃ C : ℝ, 0 < C ∧ ∀ (F : MetricBundle T V)
      (a : M → PiLp 2 fun _ : Fin 4 => V) (r K m : ℝ), F.forms.IsSmooth a → 0 < r → r ≤ 1 →
      ∀ x ∈ U, (∀ y ∈ W, |τ y - τ x| < r → (∀ i j, ‖F.curvatureMap i j y‖ ≤ K) ∧ ‖a y‖ ≤ m ∧
        ‖∑ i, valueSymbol V i (F.forms.deriv i a y)‖ ≤ m) →
      IntegrableOn (fun y => ‖a y‖ ^ 2) (W ∩ {y | |τ y - τ x| < r}) T.volume →
      ‖a x‖ ≤ C * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ *
        √(∫ y in W ∩ {y | |τ y - τ x| < r}, ‖a y‖ ^ 2 ∂T.volume)) := by
  set k := T.index x₀
  obtain ⟨p, q, R, h, hp0, hpW⟩ := exists_isFrameChart (T.isLocalFrameOn_gaugeFrame k)
    ⟨x₀, T.mem_source_index x₀⟩ (continuousAt_subtype_val.preimage_mem_nhds hW) one_pos
  have hR := h.pos
  obtain ⟨X, c, Λ, hc, hc1, hX, hXp⟩ := h.exists_fields
  have hsub : closedBall (0 : E₄) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hpM : ContMDiffOn 𝓘(ℝ, E₄) I ∞ (fun y => (p y : M)) (ball 0 R) :=
    contMDiff_subtype_val.comp_contMDiffOn h.contMDiffOn
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E₄) (R / 2)).exists_bound_of_continuousOn
    (f := fun y i j m => T.leviCivita k i j m (p y)) <| continuousOn_pi.2 fun i =>
      continuousOn_pi.2 fun j => continuousOn_pi.2 fun m y hy =>
        (ContinuousAt.comp_continuousWithinAt (f := fun y => (p y : M))
          (T.contMDiffAt_leviCivita (p y).2 i j m).continuousAt
            (hpM.continuousOn y (hsub hy))).mono hsub
  have h0 : (0 : E₄) ∈ closedBall (0 : E₄) (R / 2) := mem_closedBall_self (by positivity)
  obtain ⟨C, hC, hmain⟩ := exists_norm_le_of_chart (I := I) (M := M) V hc hc1 Λ
    ((norm_nonneg _).trans (hL 0 h0))
  obtain ⟨B, hB⟩ := ContDiffOn.exists_lipschitzOnWith (n := ∞)
    ((hτ.comp_contMDiffOn hpM).contDiffOn.mono hsub) (by simp)
      (convex_closedBall 0 (R / 2)) (isCompact_closedBall 0 (R / 2))
  set κ := min (R / 8) (1 / (B + 1))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ 1 := (min_le_right _ _).trans (div_le_one_of_le₀ (by simp) (by positivity))
  have hκR : κ ≤ R / 8 := min_le_left _ _
  have hκB : κ * (B + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hU : (fun y => (p y : M)) '' ball 0 (R / 4) ∈ 𝓝 x₀ := by
    refine IsOpen.mem_nhds ?_ ⟨0, mem_ball_self (by positivity), congrArg Subtype.val hp0⟩
    rw [← image_image]
    exact (T.isOpen_source k).isOpenMap_subtype_val _
      (h.mono (by positivity) (by linarith)).isOpen_image
  refine ⟨_, hU, C * (1 + √(2 * volume.real (ball (0 : E₄) 1)) * (κ ^ 2)⁻¹), by positivity,
    fun F a r K m ha hr hr1 x ⟨z, hz, hzx⟩ hm hi => ?_⟩
  have hz' : ‖z‖ < R / 4 := mem_ball_zero_iff.1 hz
  have hxW : x ∈ W := hzx ▸ hpW ⟨z, ball_subset_ball (by linarith) hz, rfl⟩
  have hm0 := hm x hxW (by simpa using hr)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hm0.1 0 0)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm0.2.1
  have hκr : κ * r ≤ κ := mul_le_of_le_one_right hκ.le hr1
  have hmem {w : E₄} (hw : w ∈ ball (0 : E₄) (κ * r)) : z + w ∈ closedBall (0 : E₄) (R / 2) := by
    rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall_zero_iff]
    linarith [norm_add_le z w]
  have ht {w : E₄} (hw : w ∈ ball (0 : E₄) (κ * r)) :
      (p (z + w) : M) ∈ W ∩ {y | |τ y - τ x| < r} := by
    refine ⟨hpW ⟨z + w, hsub (hmem hw), rfl⟩, ?_⟩
    have h1 := hB.dist_le_mul (z + w) (hmem hw) z
      (by simpa using hmem (mem_ball_self (by positivity)))
    rw [mem_ball_zero_iff] at hw
    rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, dist_eq_norm,
      add_sub_cancel_left, show (p z : M) = x from hzx] at h1
    have h3 : κ * B < 1 := by linarith [hκB.trans_eq' (mul_add_one κ (B : ℝ))]
    calc |τ (p (z + w)) - τ x| ≤ B * (κ * r) := h1.trans (by gcongr)
      _ = κ * B * r := by ring
      _ < r := mul_lt_of_lt_one_left hr h3
  have key := hmain T k F a (fun w => p (z + w)) (fun x => q x - z)
    (fun j w => X j (z + w)) (R - ‖z‖) 1 (κ * r) K m
    (h.translate (ball_subset_ball (by linarith) hz)) le_rfl (by positivity) (hκr.trans hκ1)
    (by linarith) ?_ ?_ (fun w hw i j l => ?_) ha fun w hw => hm _ (ht hw).1 (ht hw).2
  · have h1 := integral_norm_le_of_chart (F := F.forms) (S := W ∩ {y | |τ y - τ x| < r})
      (h.translate (ball_subset_ball (by linarith) hz)) (by positivity : 0 < κ * r) (by linarith) ha
      (fun w hw => ht hw) hi
    rw [add_zero, show (p z : M) = x from hzx] at key
    refine key.trans ((mul_le_mul_of_nonneg_left ?_ hC.le).trans_eq (mul_assoc _ _ _).symm)
    set s := √(2 * volume.real (ball (0 : E₄) 1)) * (κ ^ 2)⁻¹ with hs
    set J := √(∫ y in W ∩ {y | |τ y - τ x| < r}, ‖a y‖ ^ 2 ∂T.volume)
    have h2 : (κ * r + (κ * r) ^ 2 * K) * m ≤ (r + r ^ 2 * K) * m := by
      have : κ * r ≤ r := mul_le_of_le_one_left hr.le hκ1
      gcongr
    have h3 : ((κ * r) ^ 4)⁻¹ * ∫ w in ball (0 : E₄) (κ * r), ‖a (p (z + w))‖ ≤
        s * ((r ^ 2)⁻¹ * J) := by
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      rw [hs]
      field_simp
    have h4 : 0 ≤ s * ((r + r ^ 2 * K) * m) := by positivity
    have h5 : 0 ≤ (r ^ 2)⁻¹ * J := by positivity
    linarith
  · exact ⟨fun j => (hX.contDiff j).comp (contDiff_const.add contDiff_id), fun j w hw => by
      rw [fderiv_comp_add_left]
      exact hX.norm_fderiv_le j _ (hmem hw), fun w hw => hX.le_norm_sum _ (hmem hw),
      fun w hw => hX.norm_sum_le _ (hmem hw)⟩
  · intro w hw j
    have h1 : HasMFDerivAt 𝓘(ℝ, E₄) 𝓘(ℝ, E₄) (fun w => z + w) w (ContinuousLinearMap.id ℝ E₄) :=
      ((hasFDerivAt_id w).const_add z).hasMFDerivAt
    have h2 := ((h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds
      (hsub (hmem hw)))).mdifferentiableAt (by simp)).hasMFDerivAt.comp w h1
    exact (DFunLike.congr_fun h2.mfderiv (X j (z + w))).trans (hXp _ (hmem hw) j)
  · exact (norm_le_pi_norm (fun l => T.leviCivita k i j l (p (z + w))) l).trans
      ((norm_le_pi_norm (fun j l => T.leviCivita k i j l (p (z + w))) j).trans
        ((norm_le_pi_norm _ i).trans (hL _ (hmem hw))))

/-- **Bounds on closed four-manifolds.**  A form is bounded by its norm in `L²` and by its image
under `(d*, d⁺)`. -/
theorem MetricBundle.exists_norm_le_of_valueSymbol [CompactSpace M] (T : MetricFrame I M 4)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : MetricBundle T V) (a : M → PiLp 2 fun _ : Fin 4 => V) (r K m : ℝ),
      F.forms.IsSmooth a → 0 < r → r ≤ 1 → (∀ i j x, ‖F.curvatureMap i j x‖ ≤ K) →
      (∀ x, ‖a x‖ ≤ m ∧ ‖∑ i, valueSymbol V i (F.forms.deriv i a x)‖ ≤ m) → ∀ x, ‖a x‖ ≤
        C * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ * √(∫ x, ‖a x‖ ^ 2 ∂T.volume)) := by
  choose U hU C hC h using fun x : M => exists_norm_le_near T V (contMDiff_const (c := (0 : ℝ)))
    (Filter.univ_mem : univ ∈ 𝓝 x)
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine ⟨1 + ∑ x ∈ s, C x, ?_, fun F a r K m ha hr hr1 hK hm x => ?_⟩
  · have := Finset.sum_nonneg fun x (_ : x ∈ s) => (hC x).le
    positivity
  obtain ⟨z, hz, hx⟩ : ∃ z ∈ s, x ∈ U z := by simpa using hs (mem_univ x)
  have h1 := h z F a r K m ha hr hr1 x hx (fun y _ _ => ⟨fun i j => hK i j y, hm y⟩)
  have h2 : {y : M | |(0 : ℝ) - 0| < r} = univ := by simp [hr]
  rw [h2, univ_inter, Measure.restrict_univ, integrableOn_univ] at h1
  refine (h1 ((ha.continuous_norm.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _))).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · linarith [Finset.single_le_sum (f := C) (fun y _ => (hC y).le) hz]
  · have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0 x)
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x).1
    positivity

end Local

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}
  {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem contMDiff_translate (T : MetricFrame I N n) (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (translate N c) :=
  contMDiffOn_univ.1 (T.isIdentification_translate c).contMDiffOn

/-- A bundle over a cylinder, translated in time. -/
def MetricBundle.translate (F : MetricBundle T.cylinder V) (c : ℝ) :
    MetricBundle T.cylinder V where
  turn k p := F.turn k (InstantonKnot.translate N c p)
  measurable_turn k v := by
    borelize (ℝ × N) V
    exact (F.measurable_turn k v).comp (contMDiff_translate T c).continuous.measurable
  contMDiffOn_turn k l v := (F.contMDiffOn_turn k l v).comp
    (contMDiff_translate T c).contMDiffOn fun _ hx => hx
  form k i p := F.form k i (InstantonKnot.translate N c p)
  contMDiffOn_form k i v := (F.contMDiffOn_form k i v).comp
    (contMDiff_translate T c).contMDiffOn fun _ hx => hx
  inner_form k i p := F.inner_form k i _
  turn_form k l i p v hk hl := by
    refine (F.turn_form k l i (InstantonKnot.translate N c p) v hk hl).trans (congrArg (· + _) ?_)
    refine ((T.isIdentification_translate c).frameDeriv_comp (mem_univ p) i ?_).symm
    exact ((F.contMDiffOn_turn k l v).contMDiffAt (x := InstantonKnot.translate N c p)
      (((T.cylinder.isOpen_source k).inter (T.cylinder.isOpen_source l)).mem_nhds
        ⟨hk, hl⟩)).mdifferentiableAt (by simp)

/-- The translation identifies the two bundles. -/
theorem MetricBundle.isIdentification_translate_self [FiniteDimensional ℝ V]
    (F : MetricBundle T.cylinder V) (c : ℝ) :
    (F.translate c).IsIdentification F (InstantonKnot.translate N c) :=
  isIdentification_of_gauge (T.isIdentification_translate c) id (fun _ _ _ h => h)
    (fun _ _ _ => rfl) fun _ _ _ _ => rfl

end Cylinder

section Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N]

/-- **Bounds on strips near a point** of the slice, by the values near this point. -/
theorem MetricBundle.exists_norm_le_strip_near [SigmaCompactSpace N] (T : MetricFrame I N 3)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {y₀ : N}
    {W : Set N} (hW : IsOpen W) (hy₀ : y₀ ∈ W) (hc : IsCompact (closure W)) :
    ∃ U ∈ 𝓝 y₀, ∃ C : ℝ, 0 < C ∧ ∀ (F : MetricBundle T.cylinder V)
      (a : ℝ × N → PiLp 2 fun _ : Fin 4 => V) (t r K m : ℝ), F.forms.IsSmooth a → 0 < r → r ≤ 1 →
      (∀ p : ℝ × N, |p.1 - t| < r → p.2 ∈ W → (∀ i j, ‖F.curvatureMap i j p‖ ≤ K) ∧ ‖a p‖ ≤ m ∧
        ‖∑ i, valueSymbol V i (F.forms.deriv i a p)‖ ≤ m) →
      ∀ y ∈ U, ‖a (t, y)‖ ≤ C * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ *
        √(∫ p in Ioo (t - r) (t + r) ×ˢ W, ‖a p‖ ^ 2 ∂T.cylinder.volume)) := by
  obtain ⟨U, hU, C, hC, h⟩ := exists_norm_le_near T.cylinder V contMDiff_fst
    ((isOpen_univ.prod hW).mem_nhds (x := ((0 : ℝ), y₀)) ⟨mem_univ _, hy₀⟩)
  refine ⟨Prod.mk 0 ⁻¹' U, (Continuous.prodMk_right (0 : ℝ)).continuousAt.preimage_mem_nhds hU, C,
    hC, fun F a t r K m ha hr hr1 hm y hy => ?_⟩
  have hj := F.isIdentification_translate_self t
  have ha' : (F.translate t).forms.IsSmooth (a ∘ InstantonKnot.translate N t) :=
    isSmooth_iff.2 fun p => (hj.forms.isSmoothAt_comp_iff (mem_univ p)).2 (ha.isSmoothAt _)
  have hS : univ ×ˢ W ∩ {p : ℝ × N | |p.1 - ((0 : ℝ), y).1| < r} = Ioo (-r) r ×ˢ W := by
    ext p
    simp [abs_lt, and_comm]
  have h1 := h (F.translate t) (a ∘ InstantonKnot.translate N t) r K m ha' hr hr1 (0, y) hy
    (fun p hpW hp => ?_) ?_
  · have h2 : Continuous fun p => ‖a p‖ ^ 2 := (continuous_iff_continuousAt.2 fun p =>
      (ha.isSmoothAt p).continuousAt_norm).pow 2
    have h3 := (hj.restrOpen (s := Ioo (-r) r ×ˢ W)
      (isOpen_Ioo.prod hW)).toIsIdentification.integral_comp h2.aestronglyMeasurable
    have h4 : ((InstantonKnot.translate N t).restrOpen (Ioo (-r) r ×ˢ W)
        (isOpen_Ioo.prod hW)).target = Ioo (t - r) (t + r) ×ˢ W := by
      ext p
      refine (and_iff_right (mem_univ p)).trans (and_congr_left' ?_)
      show -r < p.1 + -t ∧ p.1 + -t < r ↔ t - r < p.1 ∧ p.1 < t + r
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    rw [h4, OpenPartialHomeomorph.restrOpen_source,
      show (InstantonKnot.translate N t).source = univ from rfl, univ_inter] at h3
    have h5 : a (t, y) = (a ∘ InstantonKnot.translate N t) (0, y) :=
      congrArg (fun s => a (s, y)) (zero_add t).symm
    rw [hS] at h1
    rwa [h5, ← h3]
  · have hm' := hm (InstantonKnot.translate N t p) (by simpa [InstantonKnot.translate] using hp)
      hpW.2
    have h2 (i : Fin 4) := hj.forms.deriv_comp (mem_univ p) (ha.isDiffAt _) i
    simp only [hj.curvatureMap_eq (mem_univ p), h2]
    exact hm'
  · rw [hS]
    have h2 : Continuous fun p => ‖(a ∘ InstantonKnot.translate N t) p‖ ^ 2 :=
      (continuous_iff_continuousAt.2 fun p => (ha'.isSmoothAt p).continuousAt_norm).pow 2
    exact (h2.continuousOn.integrableOn_compact (isCompact_Icc.prod hc)).mono_set
      (prod_mono Ioo_subset_Icc_self subset_closure)

/-- **Bounds on strips.**  A form on a cylinder at a time is bounded by its values on a strip of
width `r` about this time, where the equation `(d*, d⁺) a = 0` holds up to an error. -/
theorem MetricBundle.exists_norm_le_strip [CompactSpace N] (T : MetricFrame I N 3) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : MetricBundle T.cylinder V) (a : ℝ × N → PiLp 2 fun _ : Fin 4 => V)
      (t r K m : ℝ), F.forms.IsSmooth a → 0 < r → r ≤ 1 → (∀ p : ℝ × N, |p.1 - t| < r →
        (∀ i j, ‖F.curvatureMap i j p‖ ≤ K) ∧ ‖a p‖ ≤ m ∧
          ‖∑ i, valueSymbol V i (F.forms.deriv i a p)‖ ≤ m) →
      ∀ y, ‖a (t, y)‖ ≤ C * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ *
        √(∫ p in Ioo (t - r) (t + r) ×ˢ univ, ‖a p‖ ^ 2 ∂T.cylinder.volume)) := by
  choose U hU C hC h using fun y : N => exists_norm_le_strip_near T V isOpen_univ (mem_univ y)
    isClosed_closure.isCompact
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover U fun y _ => hU y
  refine ⟨1 + ∑ y ∈ s, C y, ?_, fun F a t r K m ha hr hr1 hm y => ?_⟩
  · have := Finset.sum_nonneg fun y (_ : y ∈ s) => (hC y).le
    positivity
  obtain ⟨z, hz, hy⟩ : ∃ z ∈ s, y ∈ U z := by simpa using hs (mem_univ y)
  have hm0 := hm (t, y) (by simpa using hr)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hm0.1 0 0)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm0.2.1
  refine (h z F a t r K m ha hr hr1 (fun p hp _ => hm p hp) y hy).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [Finset.single_le_sum (f := C) (fun y _ => (hC y).le) hz]

end Strip

end FurtherProofs.InstantonKnot
