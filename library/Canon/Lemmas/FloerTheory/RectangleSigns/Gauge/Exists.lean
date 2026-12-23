/-
Gauges along small sections of chart families of rectangles exist.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Frame
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Setting
import Canon.Lemmas.FloerAnalysis.TR.TamedFamilyIndex
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEndCalculus
import Canon.Lemmas.FloerAnalysis.TRI.StripFramedEnds

/-!
# Gauges on rectangles exist

An exact frame of a chart family along a rectangle, read along a small section that is real on the
edges and tends to zero with its derivative in the four ends, is a gauge.

## Main definitions

* `FloerTheory.RectangleSigns.rectangleEndTimes`: the times beyond a bound in the four ends.

## Main results

* `FloerTheory.RectangleSigns.isRectangleGauge_of_frame`: the gauge of an exact frame.
* `FloerTheory.RectangleSigns.exists_rectangleGauge`: gauges exist.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ}

/-- The times beyond `M` in the four ends. -/
def rectangleEndTimes (M : ℝ) : Fin 4 → Set ℝ :=
  ![Iio (-M), Iio (-M), Iio (-M), Ioi M]

/-- The times beyond a bound are open and far out. -/
theorem rectangleEndTimes_mem (M : ℝ) (j : Fin 4) :
    IsOpen (rectangleEndTimes M j) ∧ rectangleEndTimes M j ∈ rectangleEndFilter j ∧
      (rectangleEndTimes M j).Nonempty := by
  fin_cases j
  exacts [⟨isOpen_Iio, Iio_mem_atBot _, nonempty_Iio⟩, ⟨isOpen_Iio, Iio_mem_atBot _, nonempty_Iio⟩,
    ⟨isOpen_Iio, Iio_mem_atBot _, nonempty_Iio⟩, ⟨isOpen_Ioi, Ioi_mem_atTop _, nonempty_Ioi⟩]

/-- **The coordinates of the four ends far out**: points of the strip, deep in their end with the
given abscissa, smooth in the coordinate. -/
theorem exists_rectangleEndLine (hh : 0 < h) (T : ℝ) :
    ∃ M, T ≤ M ∧ ∀ j, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M j,
      rectangleEndLine h j w ∈ rectangleStrip h ∧
      (rectangleEndCoord h j (rectangleEndLine h j w)).1 = w.1 ∧
      (rectangleEndCoord h j (rectangleEndLine h j w)).2 < -T ∧
      ContDiffAt ℝ ∞ (rectangleEndLine h j) w := by
  obtain ⟨R₀, hR₀, hpt, -, -⟩ := exists_rectangleEndPoint hh one_pos
  refine ⟨max T R₀, le_max_left _ _, fun j w hw => ?_⟩
  obtain ⟨s, t⟩ := w
  obtain ⟨hs, ht⟩ := hw
  have h1 := le_max_left T R₀
  have h2 := le_max_right T R₀
  fin_cases j
  all_goals simp only [rectangleEndTimes, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta,
    Matrix.cons_val, mem_Iio, mem_Ioi] at ht
  · obtain ⟨e1, e2, e3⟩ := hpt 0 s hs t (by linarith)
    exact ⟨e1, congrArg Prod.fst e2, (congrArg Prod.snd e2).trans_lt (show t < -T by linarith), e3⟩
  · obtain ⟨e1, e2, e3⟩ := hpt 1 s hs t (by linarith)
    exact ⟨e1, congrArg Prod.fst e2, (congrArg Prod.snd e2).trans_lt (show t < -T by linarith), e3⟩
  · obtain ⟨e1, e2, e3⟩ := hpt 2 s hs t (by linarith)
    exact ⟨e1, congrArg Prod.fst e2, (congrArg Prod.snd e2).trans_lt (show t < -T by linarith), e3⟩
  · obtain ⟨e1, -, -⟩ := hpt 3 s hs (-t) (by linarith)
    simp only [rectangleEndPoint, Matrix.cons_val, neg_neg] at e1
    exact ⟨e1, rfl, show -t < -T by linarith, contDiffAt_id⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {x y z v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r r' T K κ : ℝ} {k : ℤ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
  {f : ℝ × ℝ → Fin d → ℂ}

/-- A frame that is static in the ends and on the edges and in the ends the given one gives a gauge
along a section that is real on the edges and decays in the ends. -/
theorem isRectangleGauge_of_frame (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    (hQ : IsStripFrame (rectangleStrip h) Φ Q f ρ r r') (hRT : R < T)
    (hQT : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r, Q (p, w) = Q (p', w))
    (hQe : ∀ i p, IsRectangleEdge h i p → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ j, (w j).im = 0) →
      fibreDeriv Φ (p, w) * Q (p, w) = (F.edgeFrame i (Φ (p, w))).restrictScalars ℝ)
    (hQend : ∀ j, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h j p).2 ≤ -T →
      fibreDeriv Φ (p, 0) * Q (p, 0) =
        F.endFrames x y z v j * TR.endRotation (F.angles x y z v k j)
          (rectangleEndCoord h j p).1)
    (hκ : 0 < κ) (hf : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f) :
    IsRectangleGauge F h Φ x y z v k f fun p => Q (p, f p) := by
  have hh := H.height_pos
  refine ⟨hQ.frame_smooth.comp (contDiffOn_id.prodMk hQ.smooth)
      fun p hp => ⟨hp, (hQ.mem_ball p).1⟩,
    fun p hp => hQ.frame (p, f p) ⟨hp, (hQ.mem_ball p).1⟩,
    fun i p hi => hQe i p hi (f p) (hQ.mem_ball p).1
      (hQ.real p (hi.mem hh).1 (hi.mem hh).2), fun j s hs => ?_⟩
  obtain ⟨M, -, hM⟩ := exists_rectangleEndLine hh T
  obtain ⟨hUo, hUl, t₀, ht₀⟩ := rectangleEndTimes_mem M j
  set U := rectangleEndTimes M j
  set L := rectangleEndLine h j with hL
  set g : ℝ → RealLinearMaps d :=
    fun a => F.endFrames x y z v j * TR.endRotation (F.angles x y z v k j) a with hg
  set ψ : ℝ → ℝ × ℝ := fun a => L (a, t₀) with hψ
  have hψs : ContDiffOn ℝ ∞ ψ (Icc 0 1) := fun a ha =>
    ((hM j (a, t₀) ⟨ha, ht₀⟩).2.2.2.comp a
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hψm : ∀ a ∈ Icc (0 : ℝ) 1, ψ a ∈ rectangleStrip h := fun a ha =>
    (hM j (a, t₀) ⟨ha, ht₀⟩).1
  have hball : ∀ {w : Fin d → ℂ}, w ∈ closedBall (0 : Fin d → ℂ) r →
      w ∈ ball (0 : Fin d → ℂ) ρ := fun hw => closedBall_subset_ball hQ.radius_lt hw
  have h0 : (0 : Fin d → ℂ) ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_self hQ.radius_pos.le
  -- the field of the base curve
  set G₀ : ℝ × (Fin d → ℂ) → RealLinearMaps d :=
    fun q => fibreDeriv Φ (ψ q.1, 0) * Q (ψ q.1, q.2) with hG₀
  have hG₀s : ContDiffOn ℝ ∞ G₀ (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) := by
    have h1 : ContDiffOn ℝ ∞ (fun a => fibreDeriv Φ (ψ a, 0)) (Icc 0 1) :=
      contDiffOn_fibreDeriv_of_const H.isOpen_source H.contMDiffOn hψs
        (fun a ha => H.zero_mem (hψm a ha)) (z := ![x, y, z, v] j) fun a ha =>
        H.zero_end (hψm a ha) j (by
          have := (hM j (a, t₀) ⟨ha, ht₀⟩).2.2.1
          simp only [hψ, hL]
          linarith)
    exact (h1.comp contDiffOn_fst fun q hq => hq.1).mul
      (hQ.frame_smooth.comp ((hψs.comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd)
        fun q hq => ⟨hψm _ hq.1, hq.2⟩)
  have hG₀0 : ∀ a ∈ Icc (0 : ℝ) 1, G₀ (a, 0) = g a := fun a ha => by
    obtain ⟨e1, e2, e3, -⟩ := hM j (a, t₀) ⟨ha, ht₀⟩
    simp only [hG₀, hψ, hL, hg, hQend j _ e1 e3.le, e2]
  have hmem : ∀ w ∈ strip ∩ {w : ℝ × ℝ | w.2 ∈ U}, w ∈ Icc (0 : ℝ) 1 ×ˢ U := fun w hw =>
    ⟨hw.1.1, hw.2⟩
  have hfd : ∀ w ∈ strip ∩ {w : ℝ × ℝ | w.2 ∈ U},
      DifferentiableWithinAt ℝ (fun w => f (L w)) strip w := fun w hw => by
    obtain ⟨e1, -, -, e4⟩ := hM j w (hmem w hw)
    have hN : strip ∩ {w : ℝ × ℝ | w.2 ∈ U} ∈ 𝓝[strip] w :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        ((hUo.preimage continuous_snd).mem_nhds hw.2))
    exact (((hQ.smooth _ e1).comp w e4.contDiffWithinAt
      fun q hq => (hM j q (hmem q hq)).1).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        hN
  have hlf : ∀ᶠ w in rectangleEndNhds j s, w ∈ strip ∩ {w : ℝ × ℝ | w.2 ∈ U} := by
    filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl
        (rectangleEndFilter j), Filter.Eventually.prod_inr (p := (· ∈ U)) hUl
        (𝓝[Icc (0 : ℝ) 1] s)] with w h1 h2
    exact ⟨⟨h1, trivial⟩, h2⟩
  have hfst : Tendsto (fun w : ℝ × ℝ => w.1) (rectangleEndNhds j s) (𝓝 s) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  obtain ⟨hf₀, hf₁⟩ : Tendsto (fun w => f (L w)) (rectangleEndNhds j s) (𝓝 0) ∧
      Tendsto (fderivWithin ℝ (fun w => f (L w)) strip) (rectangleEndNhds j s) (𝓝 0) := by
    obtain ⟨hinf, hcor⟩ := hf.tendsto_zero hκ s
    fin_cases j
    exacts [hinf atBot (Or.inr rfl), hcor 0 (by simp), hcor h (by simp), hinf atTop (Or.inl rfl)]
  have hsd : UniqueDiffOn ℝ strip := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  obtain ⟨h1, h2⟩ := Punctured.tendsto_comp_end
    (K := fun w => fibreDeriv Φ (L w, 0) * Q (L w, f (L w))) (F := G₀) (Dom := strip)
    (z := ((s, 0) : ℝ × ℝ)) hsd (hUo.preimage continuous_snd)
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ hQ.radius_pos.ne']; exact ⟨0, mem_ball_self hQ.radius_pos⟩)))
    hG₀s ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) 0
    (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (mapsTo_id _)
    (fun w hw => by simpa using ⟨hw.1, hQ.radius_pos.le⟩) (δ := fun w => f (L w)) hfd
    (fun w hw => by
      have hfw := (hQ.mem_ball (L w)).1
      have hw' := hmem w hw
      obtain ⟨e1, e2, e3, -⟩ := hM j w hw'
      obtain ⟨d1, d2, d3, -⟩ := hM j (w.1, t₀) ⟨hw'.1, ht₀⟩
      have he : RectangleEndEquiv h T (L w) (ψ w.1) :=
        rectangleEndEquiv_iff.2 ⟨j, e3.le, d3.le, e2.trans d2.symm⟩
      refine ⟨?_, by simpa using ⟨hw'.1, mem_closedBall_zero_iff.1 hfw⟩⟩
      show fibreDeriv Φ (L w, 0) * Q (L w, f (L w)) = _
      rw [(H.endEquiv_static hRT e1 d1 he (hball h0)).2.1, hQT _ e1 _ d1 he _ hfw]
      simp [hG₀, hψ, hL])
    (lf := rectangleEndNhds j s) hlf ⟨hs, trivial⟩
    (by exact hfst.prodMk_nhds tendsto_const_nhds) hf₀ hf₁
  have hz : G₀ (0 + ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) ((s, 0) : ℝ × ℝ)) = g s := by
    simpa using hG₀0 s hs
  have hd : fderivWithin ℝ (fun w => G₀ (0 + ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) w)) strip
      ((s, 0) : ℝ × ℝ) = (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv g s) := by
    have hga : HasDerivAt g (deriv g s) s :=
      (((TR.contDiff_endRotation (F.angles x y z v k j) (n := 1)).differentiable (by simp)
        s).const_mul (F.endFrames x y z v j)).hasDerivAt
    rw [fderivWithin_congr' (f := fun w : ℝ × ℝ => g w.1)
      (fun (w : ℝ × ℝ) (hw : w ∈ strip) => by simpa using hG₀0 w.1 hw.1)
      (⟨hs, trivial⟩ : ((s, 0) : ℝ × ℝ) ∈ strip)]
    have hc : HasFDerivWithinAt (fun w : ℝ × ℝ => g w.1) _ strip ((s, 0) : ℝ × ℝ) :=
      (HasFDerivAt.comp (g := g) (f := fun w : ℝ × ℝ => w.1) ((s, 0) : ℝ × ℝ) hga.hasFDerivAt
        (hasFDerivAt_fst (p := ((s, 0) : ℝ × ℝ)))).hasFDerivWithinAt
    rw [hc.fderivWithin (hsd _ ⟨hs, trivial⟩)]
    exact ContinuousLinearMap.ext fun w => by simp
  rw [hz] at h1
  rw [hd] at h2
  exact ⟨h1, h2⟩

/-- **One shift for a chart family.** Along all sections of values of norm below one radius that
are smooth, real on the edges and decay in the ends there are gauges with one shift. -/
theorem exists_shift_forall_rectangleGauge [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hF : F.ExtendsLocally)
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (hr0 : 0 ≤ r') (hr' : r' < ρ) :
    ∃ k : ℤ, ∀ (f : ℝ × ℝ → Fin d → ℂ) (K κ : ℝ), (∀ p, ‖f p‖ ≤ r') →
      ContDiffOn ℝ ∞ f (rectangleStrip h) →
      (∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ m, (f p m).im = 0) → 0 < κ →
      Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f →
      ∃ G : ℝ × ℝ → RealLinearMaps d, IsRectangleGauge F h Φ x y z v k f G := by
  obtain ⟨r, hr'r, hrρ⟩ := exists_between hr'
  have hr : 0 < r := hr0.trans_lt hr'r
  obtain ⟨Q, T, k, hRT, -, hQs, hQu, hQT, hQe, hQend⟩ :=
    exists_rectangle_exact_frame hF H hr.le hrρ
  refine ⟨k, fun f K κ hle hfs hfr hκ hf => ?_⟩
  have hball : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw =>
    closedBall_subset_ball hrρ hw
  have hQ : IsStripFrame (rectangleStrip h) Φ Q f ρ r r' :=
    { radius_pos := hr
      radius_lt := hrρ
      value_lt := hr'r
      norm_le := hle
      smooth := hfs
      real := hfr
      frame_smooth := hQs
      frame := hQu
      frame_real := fun p hp he w hw hwr u => by
        obtain ⟨i, hi⟩ := exists_isRectangleEdge hp he
        obtain ⟨e1, -, -, e4⟩ := edgeField_of_isRectangleEdge (F := F) H hi (hball w hw) hwr
        have hu := isUnit_of_isInvertible
          (H.isInvertible _ (H.subset_source (mk_mem_prod hp (hball w hw))))
        rw [hu.mul_left_cancel ((hQe i p hi w hw hwr).trans e1.symm)]
        exact e4 u }
  exact ⟨_, isRectangleGauge_of_frame H hQ hRT hQT hQe hQend hκ hf⟩

/-- **Gauges exist** along a section of values of norm below the radius that is smooth, real on the
edges and decays in the ends. -/
theorem exists_rectangleGauge [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hF : F.ExtendsLocally)
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (hr' : r' < ρ)
    (hle : ∀ p, ‖f p‖ ≤ r') (hfs : ContDiffOn ℝ ∞ f (rectangleStrip h))
    (hfr : ∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ m, (f p m).im = 0)
    (hκ : 0 < κ) (hf : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f) :
    ∃ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps d), IsRectangleGauge F h Φ x y z v k f G := by
  obtain ⟨k, hk⟩ :=
    exists_shift_forall_rectangleGauge hF H ((norm_nonneg _).trans (hle (0, 0))) hr'
  exact ⟨k, hk f K κ hle hfs hfr hκ hf⟩

end FloerTheory.RectangleSigns

end
