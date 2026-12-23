/-
The values of the maps near two merging sheets of a twisted curve are small and miss the middle of
the ray.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueValues
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleZeroDisc

/-!
# The values near two merging sheets of a twisted curve

Near a twisted curve that misses the middle of the ray of the basepoint the corrected values in the
discs of two merging sheets stay small and miss `1 / 2`, uniformly away from the centres, and at a
matched zero the values on the whole piece do so too.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.eventually_discValue`: the values in the discs.
* `BorderedFloer.Isotopy.East.DoublePair.eventually_innerValue`: those on the piece.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Linear
open Strips.East.DoublePair (reading)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [BorderedRiemannSurface X] [CompactSpace X]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The values in the discs**: near a family whose map misses the middle of the ray and
no merging they are small and miss `1 / 2`, uniformly away from the centres, and the maps of the
model miss the middle of the ray. -/
theorem eventually_discValue (hp : 2 < p) (hp' : p ≠ ⊤)
    (hne : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) {ρ : ℝ} (hρ : 0 < ρ) :
      ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), η₀),
        (∀ q, M.curve a.2 q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) ∧
        ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, ρ ≤ ‖w‖ →
          ‖D.discValue a.1 a.2 k w‖ < M.size * Real.exp M.radius ∧
            D.discValue a.1 a.2 k w ≠ ((1 / 2 : ℝ) : ℂ) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hδ₁r : c' < M.radius := hc'δ.trans_le hδ.le_radius
  have hη₀' : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c' :=
    fun i x => (hη₀ i x).trans ((le_max_left c 0).trans hc'.le)
  have hmid : ∀ᶠ η in 𝓝 η₀, ∀ q, M.curve η q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := by
    refine (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun η q => M.curve η q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) fun q _ => ?_).mono
        fun η hη q => hη q (mem_univ q)
    exact (M.continuousAt_curve hv hbd hp hp' hδ hc hη₀ q).eventually_ne
      (by rw [hu]; exact hne q)
  set A : Set ℂ := closedBall 0 D.cut.rOut ∩ {w | ρ ≤ ‖w‖} ∩ {w | 0 ≤ w.im}
  have hA : IsCompact A :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
      |>.inter_right (isClosed_le continuous_const Complex.continuous_im)
  set G : Set ℂ := ball 0 (M.size * Real.exp M.radius) \ {((1 / 2 : ℝ) : ℂ)}
  have hG : IsOpen G := isOpen_ball.sdiff isClosed_singleton
  have hball : ball (0 : ℂ) D.radius ∈ 𝓝ˢ (closedBall (0 : ℂ) D.cut.rOut) :=
    isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball D.cut_lt)
  have hdisc : ∀ k, ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), η₀), ∀ w ∈ A, D.discValue a.1 a.2 k w ∈ G := by
    intro k
    refine hA.eventually_forall_of_forall_eventually
      (P := fun (a : (ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) w =>
        w ∈ A → D.discValue a.1 a.2 k w ∈ G) (fun w hw => ?_) |>.mono fun a ha w hw => ha w hw hw
    have hwA : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨closedBall_subset_ball D.cut_lt hw.1.1, hw.2⟩
    have hw0 : 0 < ‖w‖ := hρ.trans_le hw.1.2
    have hc := D.continuousWithinAt_discValue hp hp' 0 η₀ k hwA (by simpa using hw0)
      (by simpa using hw0)
    have hval : D.discValue 0 η₀ k w ∈ G := by
      obtain ⟨h1, h2⟩ := D.discValue_zero_spec hv hbd hp' hδ₁r hη₀' k hwA
      rw [D.discValue_zero k (norm_pos_iff.1 hw0)]
      exact ⟨mem_ball_zero_iff.2 h1, fun he => hne _ (hu ▸ h2 he)⟩
    filter_upwards [eventually_nhdsWithin_iff.1 (hc.preimage_mem_nhdsWithin (hG.mem_nhds hval))]
      with a ha hwA'
    exact ha ⟨mem_univ _, closedBall_subset_ball D.cut_lt hwA'.1.1, hwA'.2⟩
  have hηsnd : Tendsto (fun a : (ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p) => a.2)
      (𝓝 ((0 : ℝ × ℝ), η₀)) (𝓝 η₀) := continuous_snd.tendsto _
  filter_upwards [eventually_all.2 hdisc, hηsnd.eventually hmid,
    hηsnd.eventually (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
      fun i x => (hη₀ i x).trans (le_max_left c 0))]
    with a ha hm hr
  refine ⟨hm, fun k w hw hwρ => ?_⟩
  rcases le_total ‖w‖ D.cut.rOut with hle | hle
  · obtain ⟨h1, h2⟩ := ha k w ⟨⟨mem_closedBall_zero_iff.2 hle, hwρ⟩, hw.2⟩
    exact ⟨mem_ball_zero_iff.1 h1, h2⟩
  · rw [D.discValue_of_le k hle]
    obtain ⟨h1, h2⟩ := D.discValue_zero_spec hv hbd hp' hδ₁r hr k hw
    exact ⟨h1, fun he => hm _ (h2 he)⟩

/-- **The values on the piece** of a matched zero near the curve are small and miss `1 / 2`. -/
theorem eventually_innerValue (hp : 2 < p) (hp' : p ≠ ⊤)
    (hne : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
      ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
        D.IsMatchedZero hv hbd a.1 a.2 → ∀ z ∈ doublePiece a.1.1 a.1.2 (2 * D.gluingRadius),
          ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius ∧
            D.innerValue a.1 a.2.2 z ≠ ((1 / 2 : ℝ) : ℂ) := by
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  have hcl : closedBall (0 : ℂ) D.cut.rIn ⊆ ball 0 D.radius := closedBall_subset_ball hlt
  choose C hC using fun k => (isCompact_closedBall (0 : ℂ) D.cut.rIn).exists_bound_of_continuousOn
    ((D.spec k).holomorphic.1.continuousOn.mono hcl)
  have hsize : 0 < M.size :=
    (norm_nonneg _).trans_lt (D.norm_endChart_sheet true (w := 0)
      ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩).2
  obtain ⟨R, hR, hsmall⟩ := exists_innerValue_lt (p := p) D (ρ := D.cut.rIn)
    (C := max (C true) (C false) + δ) (ε := min (M.size * Real.exp M.radius) (1 / 2))
    D.cut.rIn_pos (lt_min (mul_pos hsize (Real.exp_pos _)) (by norm_num))
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  set ρ := min (2 * R) D.gluingRadius
  have hρ : 0 < ρ := lt_min (by linarith) hr
  have hproj : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => (a.1, a.2.2))
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 ((0 : ℝ × ℝ), η₀)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
  have hs : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), η₀), a.1.1 < min (ρ / 8) R ∧ a.1.2 < min (ρ / 8) R :=
    ((continuous_fst.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
      (by simpa using lt_min (show (0 : ℝ) < ρ / 8 by linarith) hR)).and
      ((continuous_snd.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
        (by simpa using lt_min (show (0 : ℝ) < ρ / 8 by linarith) hR))
  filter_upwards [hproj.eventually
    ((D.eventually_discValue hv hbd hp hp' hne hδ hc hη₀ hu hρ).and (hs.and
    ((continuous_snd.tendsto _).eventually
      (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
        fun i x => (hη₀ i x).trans (le_max_left c 0)))))]
    with a ⟨⟨_, hdv⟩, ⟨hs1, hs2⟩, hrep⟩ hz0 z hz
  obtain ⟨hp0, hq0, -, -⟩ := hz0.small
  rw [lt_min_iff] at hs1 hs2
  have hwD : doubleCover a.1.1 a.1.2 z ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_zero_iff.2 (hz.2.2.trans_lt (by linarith)),
      doubleCover_im_nonneg hp0.le hq0.le hz.1⟩
  rcases le_total ρ ‖doubleCover a.1.1 a.1.2 z‖ with hw | hw
  · rw [D.innerValue_eq_discValue hp0 hq0 hz0.matched hz.1 hz.2.1 (by linarith) (by linarith)
      (hz.2.2.trans (by linarith))]
    exact hdv _ _ hwD hw
  · have hlt' := hsmall a.2.2 a.1 hp0 hq0 hs1.2.le hs2.2.le
      (hz0.differentiableOn_reading hp hp') (fun k w hw => ?_) hz0.matched z hz.2.1
      (hw.trans (min_le_left _ _))
    · rw [lt_min_iff] at hlt'
      refine ⟨hlt'.1, fun he => ?_⟩
      have := hlt'.2
      rw [he, Complex.norm_real] at this
      norm_num at this
    · have key : ∀ y ∈ ball (0 : ℂ) D.cut.rIn, 0 ≤ y.im →
          ‖D.holo k y + D.sectionValue a.2.2 k y‖ ≤ max (C true) (C false) + δ := fun y hy hi =>
        (norm_add_le _ _).trans (add_le_add ((hC k y (ball_subset_closedBall hy)).trans
          (by cases k <;> simp)) ((D.norm_sectionValue_le hv hbd hp' hrep k
            ⟨ball_subset_ball hlt.le hy, hi⟩).trans hc'δ.le))
      rw [reading, upperReflect]
      split_ifs with hi
      · exact key w hw hi
      · rw [Complex.norm_conj]
        exact key _ (by simpa using hw) (by rw [Complex.conj_im]; linarith [not_le.1 hi])

end BorderedFloer.Isotopy.East.DoublePair

end
