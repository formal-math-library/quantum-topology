/-
Charts and gauges of an orbifold in which the moves are linear.
-/
import Canon.Lemmas.Gauge.RadialGauge.Transport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlong
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PointCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Canon.Lemmas.FurtherProofs.Orbifold.Isotropy
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.CentredFrameChart

/-!
# Charts in which the moves are linear

Each point of the manifold over an orbifold is the centre of a chart in which the moves that keep it
are isometries.  A bundle of quaternion algebras has a gauge there, parallel along the rays, in
which the moves identify the fibres in a constant way.

## Main definition

* `FurtherProofs.Orbifold.IsLinearChart`: such charts.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_isLinearChart`: they exist.
* `FurtherProofs.Orbifold.IsLinearChart.exists_gauge`: the gauge of a bundle.
-/

open scoped ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Metric Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace PropertyP

/-- A function which vanishes at the origin vanishes if its length is constant along the rays. -/
private theorem eq_zero_of_inner_fderiv {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : P → V} {R : ℝ} (hD : ∀ y ∈ ball (0 : P) R, DifferentiableAt ℝ D y)
    (h : ∀ y ∈ ball (0 : P) R, ⟪D y, fderiv ℝ D y y⟫ = 0) (h0 : D 0 = 0) {z : P}
    (hz : z ∈ ball (0 : P) R) : D z = 0 := by
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => ‖D (t • z)‖ ^ 2)
      (2 * ⟪D (t • z), fderiv ℝ D (t • z) z⟫) t := by
    have h1 := ((hD _ (Gauge.RadialGauge.smul_mem_ball hz ht)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const z)).norm_sq
    simpa using h1
  obtain ⟨t, ht, h1⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      fun t ht => hd t (Ioo_subset_Icc_self ht)
  have h2 := h _ (Gauge.RadialGauge.smul_mem_ball hz (Ioo_subset_Icc_self ht))
  rw [map_smul, inner_smul_right, mul_eq_zero, or_iff_right ht.1.ne'] at h2
  simpa [h2, h0, eq_comm] using h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- The chart `p`, with inverse `r`, of the manifold over an orbifold is adapted to the frames of
the gauge `k`, and the moves `s`, which map its ball to itself, are the isometries `L` in it. -/
structure IsLinearChart (T : MetricFrame I X n) (k : T.cover.Index)
    (p : EuclideanSpace ℝ (Fin n) → T.cover.piece k)
    (r : T.cover.piece k → EuclideanSpace ℝ (Fin n)) (R θ : ℝ) (s : Finset (Move I X))
    (L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : Prop extends
    IsFrameChart (T.cover.isLocalFrameOn_gaugeFrame k) p r R θ where
  isUniformized : IsUniformized ((fun z => (p z : Cover I X)) '' ball 0 R) s
  apply_isometry {m : Move I X} (hm : m ∈ s) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) :
    (p (L m z) : Cover I X) = move m (p z)

/-- **Charts in which the moves are linear.** -/
theorem MetricFrame.exists_isLinearChart [I.Boundaryless] (T : MetricFrame I X n) {y : Cover I X}
    {k : T.cover.Index} (hy : y ∈ T.cover.source k) {U : Set (Cover I X)} (hU : U ∈ 𝓝 y) {θ : ℝ}
    (hθ : 0 < θ) : ∃ p r R s L, IsLinearChart T k p r R θ s L ∧ (p 0 : Cover I X) = y ∧
      (fun z => (p z : Cover I X)) '' ball 0 R ⊆ U := by
  obtain ⟨W, s, hyW, hWU, hW, hs⟩ := exists_isUniformized_centred hU
  obtain ⟨φ, hφ0, hφ, hφ'⟩ := T.cover.exists_pointCoordinates hy
  have hf := contMDiffAt_average (T := T) (k := k) hW hyW hs hφ
  have hf' := mfderiv_average hy hW hyW hs hφ.self_of_nhds hφ'
  have hmove := average_move hy hW hyW hs (hφ.mono fun _ h => h.continuousAt)
  have hf0 : T.average k y s φ y = 0 := by
    rw [average, Finset.sum_eq_zero fun m hm => by rw [hs m hm, hφ0, map_zero], smul_zero]
  set f := T.average k y s φ
  let x₀ : T.cover.piece k := ⟨y, hy⟩
  have hval : map Subtype.val (𝓝 x₀) = 𝓝 y := (T.cover.piece k).isOpenEmbedding'.map_nhds_eq x₀
  have hr' (i : Fin n) : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun u : T.cover.piece k => f u) x₀ (T.cover.gaugeFrame k i x₀) =
        EuclideanSpace.single i (1 : ℝ) := by
    have h1 := mfderiv_comp (I' := I) x₀ (g := f) (hf.self_of_nhds.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h1
    exact (DFunLike.congr_fun h1 _).trans (hf' i)
  obtain ⟨p, hp0, hpr, hR⟩ := exists_isFrameChart_of_mfderiv (T.cover.isLocalFrameOn_gaugeFrame k)
    (r := fun u : T.cover.piece k => f u) (x₀ := x₀) (by
      rw [← hval, eventually_map] at hf
      exact hf.mono fun u hu => hu.comp u (contMDiff_subtype_val u)) hf0 hr' hθ
  have hpr' : ∀ᶠ u in 𝓝 y, (p (f u) : Cover I X) = u := by
    rw [← hval, eventually_map]
    exact hpr.mono fun u hu => congrArg Subtype.val hu
  have hpc : Tendsto (fun z => (p z : Cover I X)) (𝓝 0) (𝓝 y) := by
    obtain ⟨R, hR⟩ := hR.exists
    have h1 := continuous_subtype_val.continuousAt.comp
      (hR.contMDiffOn.continuousOn.continuousAt (ball_mem_nhds 0 hR.pos))
    rwa [ContinuousAt, Function.comp_apply, hp0] at h1
  obtain ⟨R₀, hR₀, hball⟩ := Metric.mem_nhds_iff.1 (hpc.eventually
    ((hW.isOpen.eventually_mem hyW).and (hmove.and ((eventually_all_finset s).2 fun m hm =>
      (hW.tendsto_move hyW hs hm).eventually hpr'))))
  obtain ⟨R, hR, hRR⟩ := (hR.and (Ioo_mem_nhdsGT hR₀)).exists
  have hb {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) := hball (ball_subset_ball hRR.2.le hz)
  have hL {m : Move I X} (hm : m ∈ s) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) :
      (p (T.isotropy k y m z) : Cover I X) = move m (p z) := by
    have h1 := (hb hz).2.1 m hm
    have h2 : f (p z) = z := hR.left_inv z hz
    rw [h2] at h1
    rw [← h1]
    exact (hb hz).2.2 m hm
  refine ⟨p, _, R, s, T.isotropy k y, ⟨hR, ?_, fun hm _ hz => hL hm hz⟩, by rw [hp0], ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← image_image Subtype.val p]
      exact (T.cover.piece k).isOpenEmbedding'.isOpenMap _ hR.isOpen_image
    · rintro m hm _ ⟨z, hz, rfl⟩
      exact hW.subset_source hm (hb hz).1
    · rintro m hm _ ⟨z, hz, rfl⟩
      exact ⟨T.isotropy k y m z, by simpa using hz, hL hm hz⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨⟨z', hz', rfl⟩, hu⟩
      exact hW.surjOn (hb hz).1 ⟨(hb hz').1, hu⟩
    · rintro _ ⟨z, hz, rfl⟩ hu
      exact hW.injOn (hb hz).1 hu
  · rintro _ ⟨z, hz, rfl⟩
    exact hWU (hb hz).1

namespace IsLinearChart

variable {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
  (h : IsLinearChart T k p r R θ s L) {m : Move I X} {z : EuclideanSpace ℝ (Fin n)}
include h

/-- The regular points are dense in the chart. -/
theorem subset_closure [I.Boundaryless] :
    ball 0 R ⊆ closure {z ∈ ball 0 R | (p z : Cover I X) ∈ regular} := by
  intro z hz
  have h1 : (𝓝[Subtype.val ⁻¹' regular] (p z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (dense_regular.preimage (T.cover.piece k).isOpenEmbedding'.isOpenMap (p z))
  have h2 : p '' ball 0 R ∈ 𝓝 (p z) := h.isOpen_image.mem_nhds (mem_image_of_mem p hz)
  have h3 : Tendsto r (𝓝 (p z)) (𝓝 z) := by
    have := h.contMDiffOn_inv.continuousOn.continuousAt h2
    rwa [ContinuousAt, h.left_inv z hz] at this
  refine mem_closure_of_tendsto (b := 𝓝[Subtype.val ⁻¹' regular] (p z))
    (h3.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2]
  rintro _ hu ⟨y, hy, rfl⟩
  rw [h.left_inv y hy]
  exact ⟨hy, hu⟩

/-- The chart is smooth as a map to the manifold. -/
theorem contMDiffAt_val (hz : z ∈ ball 0 R) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (fun y => (p y : Cover I X)) z :=
  (contMDiff_subtype_val (p z)).comp z (h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hz))

/-- The images of the moves lie in the domain of the gauge to which these carry the gauge. -/
theorem apply_mem_source_carry (hm : m ∈ s) (hz : z ∈ ball 0 R) :
    (p (L m z) : Cover I X) ∈ T.cover.source (T.carry m k) := by
  rw [h.apply_isometry hm hz]
  exact T.mem_source_carry (h.isUniformized.subset_source hm ⟨z, hz, rfl⟩) (p z).2

/-- **The derivative of a move** on the fibres, at regular points. -/
private theorem fderiv_change_of_regular (F : QuaternionBundle T) (hm : m ∈ s) (hz : z ∈ ball 0 R)
    (hz' : (p z : Cover I X) ∈ regular) (v : EuclideanSpace ℝ (Fin n)) (a : ℍ[ℝ]) :
    fderiv ℝ (fun y => F.cover.change k (T.carry m k) (p (L m y)) a) z v =
      F.cover.change k (T.carry m k) (p (L m z)) ⁅F.onCover.along p z v, a⁆ -
      ⁅F.onCover.along p (L m z) (L m v), F.cover.change k (T.carry m k) (p (L m z)) a⁆ := by
  have hL : L m z ∈ ball 0 R := by simpa using hz
  have hmz : (p z : Cover I X) ∈ (move m).source := h.isUniformized.subset_source hm ⟨z, hz, rfl⟩
  have hd {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 R) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I p y :=
    (h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd' {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 R) :=
    (h.contMDiffAt_val hy).mdifferentiableAt (by simp)
  set c : Fin n → ℝ := fun j => T.cover.coeff j (p z)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun y => (p y : Cover I X)) z v)
  have hc : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun y => (p y : Cover I X)) z v =
      ∑ j, c j • T.cover.frame j (p z) := (T.cover.sum_coeff_smul _ _).symm
  have hLm : HasFDerivAt (L m) (L m).toContinuousLinearEquiv.toContinuousLinearMap z :=
    (L m).toContinuousLinearEquiv.hasFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun y => (p (L m y) : Cover I X)) z _ :=
    (hd' hL).hasMFDerivAt.comp z hLm.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun y => (p (L m y) : Cover I X)) z _ :=
    ((((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hmz)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp z (hd' hz).hasMFDerivAt).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy using h.apply_isometry hm hy)
  have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun y => (p (L m y) : Cover I X)) z v =
      ∑ j, c j • T.cover.frame j (p (L m z)) := by
    rw [h2.mfderiv]
    refine (congrArg (mfderiv I I (move m) (p z)) hc).trans ((map_sum _ _ _).trans ?_)
    refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg (c j • ·) ?_)
    refine (T.mfderiv_frame j ⟨hmz, .inl hz'⟩).trans ?_
    rw [h.apply_isometry hm hz]
  have h4 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun y => (p y : Cover I X)) (L m z) (L m v) =
      ∑ j, c j • T.cover.frame j (p (L m z)) := by
    rw [← h3, h1.mfderiv]
    rfl
  rw [F.cover.fderiv_change_apply h1.mdifferentiableAt (p (L m z)).2
    (h.apply_mem_source_carry hm hz) h3, F.onCover.along_apply (hd hz) hc,
    F.onCover.along_apply (hd hL) h4]
  have h5 (j : Fin n) : F.cover.form (T.carry m k) j (p (L m z)) a =
      ⁅F.onCover.potential k j (p z), a⁆ := by
    rw [h.apply_isometry hm hz, F.form_carry j ⟨hmz, .inl hz'⟩ (p z).2]
    exact F.onCover.form_apply k j _ a
  have h6 (j : Fin n) (b : ℍ[ℝ]) : F.cover.form k j (p (L m z)) b =
      ⁅F.onCover.potential k j (p (L m z)), b⁆ := F.onCover.form_apply k j _ b
  have h7 (x : Fin n → ℍ[ℝ]) (b : ℍ[ℝ]) : ⁅∑ j, c j • x j, b⁆ = ∑ j, c j • ⁅x j, b⁆ := by
    simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      smul_sub, Finset.sum_sub_distrib]
  simp only [h5, h6, h7, smul_sub, Finset.sum_sub_distrib, map_sum, map_smul]

/-- The identification of the fibres at corresponding points is smooth. -/
theorem contDiffAt_change (F : QuaternionBundle T) (hm : m ∈ s) (hz : z ∈ ball 0 R) :
    ContDiffAt ℝ ∞ (fun y => F.cover.change k (T.carry m k) (p (L m y))) z := by
  have hL : L m z ∈ ball 0 R := by simpa using hz
  exact ((F.cover.contMDiffAt_change (p (L m z)).2 (h.apply_mem_source_carry hm hz)).comp z
    ((h.contMDiffAt_val hL).comp z (L m).contDiff.contMDiff.contMDiffAt)).contDiffAt

/-- **The derivative of a move** on the fibres. -/
theorem fderiv_change_apply [I.Boundaryless] (F : QuaternionBundle T) (hm : m ∈ s)
    (hz : z ∈ ball 0 R) (v : EuclideanSpace ℝ (Fin n)) (a : ℍ[ℝ]) :
    fderiv ℝ (fun y => F.cover.change k (T.carry m k) (p (L m y)) a) z v =
      F.cover.change k (T.carry m k) (p (L m z)) ⁅F.onCover.along p z v, a⁆ -
      ⁅F.onCover.along p (L m z) (L m v), F.cover.change k (T.carry m k) (p (L m z)) a⁆ := by
  have hA : ContinuousOn (F.onCover.along p) (ball 0 R) :=
    (F.onCover.contDiffOn_along isOpen_ball h.contMDiffOn).continuousOn
  have hAL : ContinuousOn (fun y => F.onCover.along p (L m y) (L m v)) (ball 0 R) :=
    (hA.comp (L m).continuous.continuousOn fun y hy => by simpa using hy).clm_apply
      continuousOn_const
  have hG : ContinuousOn (fun y => F.cover.change k (T.carry m k) (p (L m y))) (ball 0 R) :=
    fun y hy => (h.contDiffAt_change F hm hy).continuousAt.continuousWithinAt
  have hGa := hG.clm_apply (continuousOn_const (c := a))
  refine EqOn.of_subset_closure (s := {z ∈ ball 0 R | (p z : Cover I X) ∈ regular})
    (f := fun z => fderiv ℝ (fun y => F.cover.change k (T.carry m k) (p (L m y)) a) z v)
    (fun y hy => h.fderiv_change_of_regular F hm hy.1 hy.2 v a) (fun y hy => ?_) ?_ (sep_subset _ _)
    h.subset_closure hz
  · exact ((((h.contDiffAt_change F hm hy).clm_apply contDiffAt_const).continuousAt_fderiv
      (by simp)).clm_apply continuousAt_const).continuousWithinAt
  · simp only [Ring.lie_def]
    exact (hG.clm_apply (((hA.clm_apply continuousOn_const).mul continuousOn_const).sub
      (continuousOn_const.mul (hA.clm_apply continuousOn_const)))).sub
        ((hAL.mul hGa).sub (hGa.mul hAL))

/-- **Gauges in which the moves are constant.** -/
theorem exists_gauge [I.Boundaryless] (F : QuaternionBundle T) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℍ[ℝ]) (C : Move I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ z ∈ ball 0 R, ContDiffAt ℝ ∞ u z ∧ ‖u z‖ = 1) ∧
      ∀ m ∈ s, ∀ z ∈ ball 0 R, (p z : Cover I X) ∈ regular → ∀ q : ℍ[ℝ],
        (u (L m z))⁻¹ * F.cover.turn k (p (L m z)) q * u (L m z) =
          C m ((u z)⁻¹ * F.cover.turn k (p z) q * u z) := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  obtain ⟨u, hu, huu, hur⟩ := Gauge.RadialGauge.exists_unitary_radial
    (F.onCover.contDiffOn_along isOpen_ball h.contMDiffOn) fun y _ v =>
      Quaternion.star_eq_neg.2 (F.onCover.re_along p y v)
  have hu1 {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 R) : ‖u y‖ = 1 :=
    CStarRing.norm_of_mem_unitary (huu y hy)
  have hus {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 R) : (u y)⁻¹ = star (u y) :=
    (eq_inv_of_mul_eq_one_left (Unitary.mem_iff.1 (huu y hy)).1).symm
  have hL {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 R) (m : Move I X) : L m y ∈ ball 0 R := by
    simpa using hy
  -- parallel sections along the rays
  let σ (q : ℍ[ℝ]) (y : EuclideanSpace ℝ (Fin n)) : ℍ[ℝ] := u y * q * star (u y)
  have hσ (q : ℍ[ℝ]) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 R) :
      DifferentiableAt ℝ (σ q) y ∧ fderiv ℝ (σ q) y y = -⁅F.onCover.along p y y, σ q y⁆ := by
    have hud : DifferentiableAt ℝ u y :=
      (hu.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have h1 : fderiv ℝ u y y = -(F.onCover.along p y y * u y) := by
      have h2 := congrArg (u y * ·) (hur y hy).2
      simp only [mul_add, ← mul_assoc, (Unitary.mem_iff.1 (huu y hy)).2, one_mul, mul_zero] at h2
      exact eq_neg_of_add_eq_zero_right h2
    have h3 : HasFDerivAt (σ q) _ y := (hud.hasFDerivAt.mul_const' q).mul' hud.hasFDerivAt.star
    refine ⟨h3.differentiableAt, ?_⟩
    have h4 : star (F.onCover.along p y y) = -F.onCover.along p y y :=
      Quaternion.star_eq_neg.2 (F.onCover.re_along p y y)
    rw [h3.fderiv]
    simp [σ, h1, h4, Ring.lie_def, mul_assoc, sub_eq_add_neg]
  refine ⟨u, fun m => (F.cover.turn (T.carry m k) (p 0)).symm.trans (F.cover.turn k (p 0)),
    fun z hz => ⟨hu.contDiffAt (isOpen_ball.mem_nhds hz), hu1 hz⟩, fun m hm z hz hz' q => ?_⟩
  have key (q : ℍ[ℝ]) : F.cover.change k (T.carry m k) (p (L m z)) (σ q z) =
      σ (F.cover.change k (T.carry m k) (p 0) q) (L m z) := by
    set q' := F.cover.change k (T.carry m k) (p 0) q
    have hd {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 R) : HasFDerivAt (fun y =>
        F.cover.change k (T.carry m k) (p (L m y)) (σ q y) - σ q' (L m y)) _ y :=
      (((h.contDiffAt_change F hm hy).differentiableAt (by simp)).hasFDerivAt.clm_apply
        (hσ q hy).1.hasFDerivAt).sub ((hσ q' (hL hy m)).1.hasFDerivAt.comp y
          (L m).toContinuousLinearEquiv.hasFDerivAt)
    refine sub_eq_zero.1 (eq_zero_of_inner_fderiv (R := R) (D := fun y =>
        F.cover.change k (T.carry m k) (p (L m y)) (σ q y) - σ q' (L m y))
      (fun y hy => (hd hy).differentiableAt) (fun y hy => ?_) ?_ hz)
    · have h1 := h.fderiv_change_apply F hm hy y (σ q y)
      rw [fderiv_clm_apply ((h.contDiffAt_change F hm hy).differentiableAt (by simp))
        (differentiableAt_const _)] at h1
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply] at h1
      have h2 (a b : ℍ[ℝ]) : ⟪b, ⁅a, b⁆⟫ = 0 := by
        simp [Ring.lie_def, Quaternion.inner_def]
        ring
      have h3 : fderiv ℝ (fun y => F.cover.change k (T.carry m k) (p (L m y)) (σ q y) -
          σ q' (L m y)) y y = -⁅F.onCover.along p (L m y) (L m y),
            F.cover.change k (T.carry m k) (p (L m y)) (σ q y) - σ q' (L m y)⁆ := by
        rw [(hd hy).fderiv]
        simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, (hσ q hy).2, map_neg,
          ContinuousLinearMap.flip_apply, h1, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, (hσ q' (hL hy m)).2, sub_neg_eq_add]
        have h4 (a b c : ℍ[ℝ]) : ⁅a, b - c⁆ = ⁅a, b⁆ - ⁅a, c⁆ := by
          simp only [Ring.lie_def, mul_sub, sub_mul]
          abel
        rw [h4]
        abel
      rw [h3, inner_neg_right, h2, neg_zero]
    · simp [σ, (hur z hz).1, q']
  have h1 := key ((u z)⁻¹ * F.cover.turn k (p z) q * u z)
  have h2 : σ ((u z)⁻¹ * F.cover.turn k (p z) q * u z) z = F.cover.turn k (p z) q := by
    have h3 : u z ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1 hz])
    simp only [σ, ← hus hz]
    rw [mul_assoc (u z)⁻¹, mul_inv_cancel_left₀ h3, mul_inv_cancel_right₀ h3]
  rw [h2, F.cover.change_apply, h.apply_isometry hm hz, F.turn_carry
    ⟨h.isUniformized.subset_source hm ⟨z, hz, rfl⟩, .inl hz'⟩ (p z).2,
    LinearIsometryEquiv.symm_apply_apply, ← h.apply_isometry hm hz] at h1
  have h4 : u (L m z) ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1 (hL hz m)])
  rw [h1]
  simp only [σ, ← hus (hL hz m)]
  rw [mul_assoc (u (L m z)), inv_mul_cancel_left₀ h4, inv_mul_cancel_right₀ h4]
  rfl

end IsLinearChart

end FurtherProofs.Orbifold
