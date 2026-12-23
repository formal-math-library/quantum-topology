/-
Transferred twisted curves as matched zeros.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CloseInSections
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleTransferCurve
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleTransferZero

/-!
# Transferred twisted curves are matched zeros

Late twisted curves transferred to the old source off two merging sheets are given by matched zeros:
the continuations over the discs are the maps of sections, whose values there are the logarithms of
the pairs and which tend uniformly to the section of the curve of the model.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.eventually_hasPairValues`: the values in the discs.
* `BorderedFloer.Isotopy.East.DoublePair.eventually_isMatchedZero`: such sections are zeros.
* `BorderedFloer.Isotopy.East.DoublePair.exists_transfer_zeros`: the zeros.
-/

open scoped Manifold ContDiff Topology ComplexConjugate ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Strips.East.DoublePair Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {D : DoublePair M t₀}
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {b : ℕ → M.data.Parameter} {β : ℕ → ℝ} {s : ℕ → ℝ × ℝ} {η : ℕ → Bool → ℂ → ℂ}
  {Jn : ℕ → H.StructureFamily} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {Φ : ∀ n, X → Xn n}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hs : Tendsto s atTop (𝓝 0))
  (hT : ∀ᶠ n in atTop,
    D.IsTransfer (b n) (β n) (s n) (η n) (un n) (vn n) (Pmn n) (Ppn n) (En n) (Φ n))
  (hlim : ∀ a ∈ D.far D.gluingRadius,
    Tendsto (fun z : ℕ × X => un z.1 (Φ z.1 z.2)) (atTop ×ˢ 𝓝 a) (𝓝 (u a)))
include h hs hT hlim

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- **The values in the discs.**  Families whose patches are the readings of the continuations off
the punctures have eventually the logarithms of the pairs as values on each smaller half disc. -/
theorem eventually_hasPairValues {r : ℝ} (hr : 0 < r) (hrR : r < D.radius)
    {θ : ℕ → Fin M.cover.size → TR.StripSections 1 p}
    (hθ : ∀ᶠ n in atTop, ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∉ E →
      M.cover.patch (M.cover.frameChange M.centre) (θ n) i q =
        M.cover.fibreReading M.system M.centre i q
          (D.transferMap (s n) (η n) (fun a => un n (Φ n a)) q)) :
    ∀ᶠ n in atTop, D.HasPairValues (s n) (η n) (θ n) r := by
  obtain ⟨hρ0, hρ3, hρR⟩ := D.gluingRadius_spec
  filter_upwards [hT, hθ, eventually_endChart_transferMap h hs hT hlim hrR,
    eventually_small_transferValue h hs hT hlim hrR Real.pi_pos] with n hTn hn hval hπ
  intro k
  have key : ∀ w ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}, w ≠ 0 →
      D.sectionValue (θ n) k w = D.transferValue (s n) (η n) k w := fun w hw hw0 => by
    have hwb : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨closedBall_subset_ball hrR hw.1, hw.2⟩
    obtain ⟨hd, hc, -⟩ := D.sheet_spec k hwb
    set a := D.sheet k w with ha
    have haE : a ∉ E := fun hE => hw0 ((sheet_mem_iff k hwb).1 hE)
    obtain ⟨hne, -, hone⟩ := D.weights_of_mem hd
    have hpatch : M.cover.patch (M.cover.frameChange M.centre) (θ n) (D.chart k) a =
        CR.rep (θ n (D.chart k)) (planePoint t₀ w) := by
      rw [SourceCover.patch, Finset.sum_eq_single (D.chart k) (fun j _ hj => by
        rw [(hne j hj).2, zero_smul]) (by simp), hone, one_smul, SourceCover.frameChange_self]
      obtain ⟨-, h2⟩ := M.chartPoint_mem ⟨mem_strip_of_mem_mergeRegion (D.spec k).radius.2
        (planePoint_mem hwb), ((D.spec k).part _ (planePoint_mem hwb)).1⟩
      rw [ContinuousLinearMap.id_apply, ha, sheet, h2, ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨-, -, hfa⟩ := hval k a hd (by rw [hc]; exact mem_closedBall_zero_iff.1 hw.1)
    have hc0 : H.endChart (M.centre a) ≠ 0 := by
      rw [(centre_of_mem_disc hd).1]
      exact FlatSystem.endChart_ne_zero (centre_of_mem_disc hd).2.1
        fun e => haE ((h.eq_puncture_iff a).1 e)
    have hbig := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (hπ k w hw))
    rw [sectionValue, ← hpatch, hn _ a hd.1 haE, M.east_spec.2.2.2.2 _
        (not_disjoint_iff.2 ⟨_, (D.spec k).puncture.2.1, (D.spec k).puncture.1⟩) a
        (M.cover.mem_nbhd hd.1) (M.centre_ne_puncture haE), hfa, mul_div_cancel_left₀ _ hc0, hc,
      Complex.log_exp hbig.1 hbig.2.le, ContinuousLinearEquiv.apply_symm_apply]
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  swap
  · exact key w hw hw0
  -- at the centre by continuity
  set S : Set ℂ := ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}
  have h0S : (0 : ℂ) ∈ S := ⟨mem_ball_self (hr.trans hrR), le_refl (0 : ℝ)⟩
  have hsec : ContinuousWithinAt (D.sectionValue (θ n) k) S 0 :=
    (scalarEquiv.continuous.comp_continuousOn ((CR.continuousOn_rep _).comp
      (Complex.equivRealProdCLM.continuous.comp (continuous_eastPoint t₀)).continuousOn
      fun z hz => mem_strip_of_mem_mergeRegion (D.spec k).radius.2 (planePoint_mem hz))) 0 h0S
  have hσ : ContinuousWithinAt (D.transferValue (s n) (η n) k) S 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := hTn.small
    have hsr : |(s n).1| < D.cut.rIn / 8 ∧ |(s n).2| < D.cut.rIn / 8 := by
      rw [abs_of_pos h1, abs_of_pos h2]
      constructor <;> linarith
    exact (((contDiffAt_pairValue hsr hTn.holomorphic.1 k h0S.1).continuousAt.add
      continuousAt_const).sub ((D.spec k).holomorphic.1.continuousOn.continuousAt
        (isOpen_ball.mem_nhds h0S.1))).continuousWithinAt
  let γ : ℝ → ℂ := fun e => (e : ℂ) * Complex.I
  have hγ : ∀ e ∈ Ioo (0 : ℝ) r, γ e ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im} ∧ γ e ∈ S ∧
      γ e ≠ 0 := fun e he => by
    have hn' : ‖γ e‖ = e := by simp [γ, abs_of_pos he.1]
    have hi : 0 ≤ (γ e).im := by simp [γ, he.1.le]
    exact ⟨⟨mem_closedBall_zero_iff.2 (hn'.trans_le he.2.le), hi⟩,
      ⟨mem_ball_zero_iff.2 (hn'.trans_lt (he.2.trans hrR)), hi⟩,
      norm_pos_iff.1 (hn'.symm ▸ he.1)⟩
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo (0 : ℝ) r := Ioo_mem_nhdsGT hr
  have ht : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[S] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun e he => (hγ e he).2.1⟩
    have hc : Continuous γ := Complex.continuous_ofReal.mul continuous_const
    exact (hc.tendsto' 0 0 (by simp [γ])).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq (hsec.tendsto.comp ht) (hσ.tendsto.comp ht)
    (hev.mono fun e he => key _ (hγ e he).1 (hγ e he).2.2)

/-- Late sections that stand for the continuations are matched zeros. -/
theorem eventually_isMatchedZero
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hn : ∀ n, IsSimpleCurve H (Jn n) (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {c : ℕ → P} (hJc : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) = J (c n))
    (hb : Tendsto b atTop (𝓝 0)) (hp : p ≠ ⊤)
    {θ : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p}
    {C : Fin M.cover.size → ℝ} (hC : ∀ i, C i < M.radius)
    (hle : ∀ᶠ n in atTop, ∀ i z, ‖CR.rep (combine
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) p (θ n).1 i) z‖ ≤ C i)
    (hdom' : ∀ᶠ n in atTop, (c n, b n) ∈ M.domain) {δ : ℝ}
    (hθ : ∀ᶠ n in atTop,
      M.curve (θ n).1 = D.transferMap (s n) (η n) (fun a => un n (Φ n a)) ∧
      ∀ i, ∀ q ∈ (M.cover.chart i).source,
        ‖M.cover.patch (M.cover.frameChange M.centre) (θ n).1 i q‖ < δ ∧
        (q ∉ E → M.cover.patch (M.cover.frameChange M.centre) (θ n).1 i q =
            M.cover.fibreReading M.system M.centre i q
              (D.transferMap (s n) (η n) (fun a => un n (Φ n a)) q) ∧
          M.point i q (M.cover.patch (M.cover.frameChange M.centre) (θ n).1 i q) =
            D.transferMap (s n) (η n) (fun a => un n (Φ n a)) q)) :
    ∀ᶠ n in atTop, D.IsMatchedZero h.isStripMap h.boundary (s n) ((c n, b n), (θ n).1) ∧
      (∀ a ∈ D.far D.gluingRadius, D.outerCurve (s n) (θ n).1 a = un n (Φ n a)) ∧
      ∀ z ∈ D.piece (s n), z ≠ (s n).1 → z ≠ -((s n).2 : ℂ) →
        D.innerValue (s n) (θ n).1 z = Complex.exp ((D.angle : ℂ) * Complex.I +
          doubleLog (s n).1 (s n).2 D.left D.right D.lower z +
          pairFunction (η n true) (η n false) (s n).1 (s n).2 z) := by
  have hv := h.isStripMap
  obtain ⟨hρ0, hρ3, hρR⟩ := D.gluingRadius_spec
  obtain ⟨r, hr, hrR⟩ := exists_between D.cut_lt
  filter_upwards [hT, hθ, hle, hdom', hb.eventually M.data.eventually_regular,
    hb.eventually (M.data.eventually_exists_adapted hv),
    eventually_hasPairValues h hs hT hlim (D.cut.rOut_pos.trans hr) hrR
      (hθ.mono fun n hn' i q hq hqE => ((hn'.2 i q hq).2 hqE).1)]
    with n hTn ⟨hcurve, hpatch⟩ hlen hcb hreg hada hval
  refine ⟨isMatchedZero_of_hasPairValues hval hr hrR hTn hp (hJn n) (hn n) (hJc n) hcb hreg
    (hada.imp fun C hC => hC.1) (h.punctures.1.subset subset_union_right)
    (fun i z => (hlen i z).trans_lt (hC i)) (fun i q hq hqE hfar => ?_), fun a ha => ?_,
    fun z hz hzp hzq => ?_⟩
  · rw [((hpatch i q hq).2 hqE).2]
    exact hTn.transferMap_eq_of_far hfar
  · by_cases hk : ∃ k, a ∈ D.disc k ∧ ‖D.coordOf k a‖ ≤ r
    · obtain ⟨k, hk, hle'⟩ := hk
      obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
      rw [← he]
      exact hval.outerCurve_sheet_eq_transfer hr hrR hTn k hw
        ((mem_far_iff (by linarith)).1 ha k hk) hle'
    push Not at hk
    have hfar : ∀ k, a ∈ D.disc k → D.cut.rOut ≤ ‖D.coordOf k a‖ := fun k hd =>
      (hr.trans (hk k hd)).le
    rw [D.outerCurve_of_far _ _ hfar, congrFun hcurve a]
    exact hTn.transferMap_eq hfar
  · exact hval.innerValue_eq hr hrR hTn (hz.2.2.trans_lt (by linarith)) hz.2.1 hzp hzq

/-- **The zeros.**  Late transferred curves are given by matched zeros whose readings tend
uniformly to those of the section `ξ` of the curve. -/
theorem exists_transfer_zeros (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hn : ∀ n, IsSimpleCurve H (Jn n) (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {c : ℕ → P} (hc : Tendsto c atTop (𝓝 p₀))
    (hJc : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) = J (c n))
    (hb : Tendsto b atTop (𝓝 0)) {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp2 : 2 < p) (hp : p ≠ ⊤)
    (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : (M.base, ξ.1) ∈ gluedDomain
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) M.domain
      fun _ => M.radius) :
    ∃ θ : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      (∀ᶠ n in atTop, D.IsMatchedZero h.isStripMap h.boundary (s n) ((c n, b n), (θ n).1) ∧
        (∀ a ∈ D.far D.gluingRadius, D.outerCurve (s n) (θ n).1 a = un n (Φ n a)) ∧
        ∀ z ∈ D.piece (s n), z ≠ (s n).1 → z ≠ -((s n).2 : ℂ) →
          D.innerValue (s n) (θ n).1 z = Complex.exp ((D.angle : ℂ) * Complex.I +
            doubleLog (s n).1 (s n).2 D.left D.right D.lower z +
            pairFunction (η n true) (η n false) (s n).1 (s n).2 z)) ∧
      ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, ∀ z ∈ HeegaardFloer.strip,
        ‖CR.rep (combine (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) p
          ((θ n).1 - ξ.1) i) z‖ ≤ m := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have hv := h.isStripMap
  obtain ⟨θ, hθ, hsup⟩ := M.exists_nearby_sections_of_maps h hJ
    (f := fun n => D.transferMap (s n) (η n) (fun a => un n (Φ n a)))
    (eventually_isCurveLikeAt h hs hT hlim hJ hJn hn hb)
    (tendsto_transferMap h.continuous.1 hs hT hlim)
    (fun j q hq hqj => hasEastReadings_transferMap h hs hT hlim hV hJ hsep hE hJn hn hq hqj)
    hδ hη₀ hclose hp2 hp ξ hξ
  have hsup' : ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, ∀ z ∈ HeegaardFloer.strip,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame h.boundary hv)) p ((θ n).1 - ξ.1) i) z‖ ≤ m :=
    fun m hm => (hsup m hm).mono fun n hn' i => (hn' i).2
  obtain ⟨C, hC, hle⟩ := eventually_readings_le hdom hsup'
  have hdom' : ∀ᶠ n in atTop, (c n, b n) ∈ M.domain :=
    (hc.prodMk_nhds hb).eventually (M.isOpen_domain.1.mem_nhds M.isOpen_domain.2)
  refine ⟨θ, ?_, hsup'⟩
  exact eventually_isMatchedZero h hs hT hlim hJn hn hJc hb hp hC hle hdom' hθ

end BorderedFloer.Isotopy.East.DoublePair
