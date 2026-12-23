/-
Where twisted curves branch that converge to a curve with a split or shuffled set of chords.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbyBranch
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Coincidences
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.CurveIndex
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LevelData
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitIndex

/-!
# The branch value of twisted curves near a join or shuffle end

Let embedded twisted curves converge uniformly to one of the same class in which one set of chords
is replaced by a weak splitting or a weak shuffle of it and whose index is one less.  As for the
curves of the diagram exactly one simple branch value runs into the height of that set, no other
near a height, and all heights converge to those of the limit.

## Main results

* `BorderedFloer.Isotopy.exists_isLimitMap_of_tendsto`: uniform limits are limit maps.
* `BorderedFloer.Isotopy.tendsto_height_of_tendsto`: the heights converge.
* `BorderedFloer.Isotopy.East.exists_nearby_branch`: the branch value.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
  BorderedFloer.Isotopy.Adjunction

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} {M : ℕ} {U : Set H.Surface}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **Uniform limits are limit maps.**  Tautological maps of curves for the twist of a birth that
converge uniformly to that of an embedded curve have it as limit map. -/
theorem exists_isLimitMap_of_tendsto (hH : H.IsBirth) (hv : H.IsCurve J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v wW)
    (hcur : ∀ j, ∃ x' y' ρs', IsCurveMap H J x' y' ρs' M (w j))
    (hlim : Tendsto w atTop (𝓝 wW)) :
    ∃ B : Set ℂ, IsLimitMap H J M w (stripForm wW) B := by
  obtain ⟨S, hS, -, hnd, hne⟩ := exists_coincidences hv hw
  have htend : ∀ p ∈ closedStrip, Tendsto (fun a : ℕ × (ℝ × ℝ) => stripForm (w a.1) a.2)
      (atTop ×ˢ 𝓝[closedStrip] p) (𝓝 (stripForm wW p)) := fun p hp => by
    classical
    let κ : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun q =>
      if hq : q ∈ closedStrip then ⟨stripMap (q.1 + q.2 * Complex.I),
        StripDisc.stripMap_mem_closedBall (by simpa using hq.1)⟩ else ⟨0, by simp⟩
    have hκ : Tendsto κ (𝓝[closedStrip] p) (𝓝 (κ p)) := by
      rw [tendsto_subtype_rng]
      have hre : ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp.1
      have hc : ContinuousAt (fun q : ℝ × ℝ => stripMap (q.1 + q.2 * Complex.I)) p :=
        (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2)).continuousAt.comp
          (f := fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I) (by fun_prop)
      simp only [κ, dif_pos hp]
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [dif_pos hq]
    have h1 : Tendsto (fun a : ℕ × (ℝ × ℝ) => w a.1 (κ a.2)) (atTop ×ˢ 𝓝[closedStrip] p)
        (𝓝 (wW (κ p))) :=
      (continuous_eval.tendsto (wW, κ p)).comp
        ((hlim.comp tendsto_fst).prodMk_nhds (hκ.comp tendsto_snd))
    have h2 : wW (κ p) = stripForm wW p := by simp only [κ, dif_pos hp, stripForm_eq_apply _ hp]
    rw [← h2]
    refine h1.congr' (Eventually.mono (prod_mem_prod univ_mem self_mem_nhdsWithin) ?_)
    rintro ⟨j, q⟩ ⟨-, hq⟩
    simp only [κ, dif_pos (show q ∈ closedStrip from hq), stripForm_eq_apply _ hq]
  refine ⟨S, ?_, .inl hH.top_apply, StripDisc.continuousOn_stripForm wW, htend, hS,
    fun z hz hzS => ?_, fun τ hτ => ?_⟩
  · obtain ⟨H₀, D, rfl⟩ := hH
    exact ⟨D, fun _ => -0, (TwistedDiagram.isStage_eq (H := D.twisted) fun _ => neg_zero).tendsTo,
      fun j => by
        obtain ⟨x', y', ρs', h⟩ := hcur j
        exact ⟨x', y', ρs', by simpa only [Orbits.translate_zero] using h.translate (τ := 0)⟩⟩
  · have h1 : ∀ᶠ a in (atTop ×ˢ 𝓝[closedStrip] (z.re, z.im) : Filter (ℕ × (ℝ × ℝ))),
        (SymmetricProductSpace.points (stripForm (w a.1) a.2)).Nodup :=
      (htend _ ⟨Ioo_subset_Icc_self hz, mem_univ _⟩).eventually
        (SymmetricProductSpace.isOpen_setOf_nodup.mem_nhds (hnd z hz hzS))
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
    obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhdsWithin_iff.1 hQ
    refine ⟨ball z r, ball_mem_nhds z hr, hP.mono fun j hj z' hz' hre =>
      hPQ hj (y := (z'.re, z'.im)) (hrQ ⟨?_, Ioo_subset_Icc_self hre, mem_univ _⟩)⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    rw [mem_ball, dist_eq_norm] at hz'
    constructor <;> rw [Real.dist_eq]
    · exact lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z' - z)) hz'
    · exact lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z' - z)) hz'
  · have hmem : ((1 : ℝ), τ) ∈ closedStrip := ⟨by simp, mem_univ _⟩
    have h1 := (htend _ hmem).eventually
      ((isClosed_puncture_mem H.1).isOpen_compl.mem_nhds (hne τ hτ))
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
    obtain ⟨η, hη, hηQ⟩ := Metric.mem_nhdsWithin_iff.1 hQ
    refine ⟨η, hη, hP.mono fun j hj t ht => hPQ hj (y := ((1 : ℝ), t))
      (hηQ ⟨?_, by simp, mem_univ _⟩)⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hη, by rwa [Real.dist_eq]⟩

/-- **The heights converge.**  Where maps with as many heights as their uniform limit converge,
and the limit misses the puncture at both ends, the heights converge to those of the limit. -/
theorem tendsto_height_of_tendsto {B : Set ℂ} (h : IsLimitMap H J M w (stripForm wW) B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U) (hU : IsOpen U)
    (hpU : H.puncture ∈ U) (hlim : Tendsto w atTop (𝓝 wW))
    (hbot : H.puncture ∉ SymmetricProductSpace.points (diskExtension wW (-Complex.I)))
    (htop : H.puncture ∉ SymmetricProductSpace.points (diskExtension wW Complex.I))
    {L : ℕ} {t : Fin L → ℝ} (ht : StrictMono t)
    (hpt : ∀ s, H.puncture ∈ SymmetricProductSpace.points (stripForm wW (1, s)) ↔ ∃ l, t l = s)
    {ts : ℕ → Fin L → ℝ} (hts : ∀ j, StrictMono (ts j))
    (hpts : ∀ j s, H.puncture ∈ SymmetricProductSpace.points (stripForm (w j) (1, s)) ↔
      ∃ l, ts j l = s) (l : Fin L) :
    Tendsto (fun j => ts j l) atTop (𝓝 (t l)) := by
  classical
  set O : Set (SymmetricProductSpace H.Surface H.genus) :=
    {s | H.puncture ∈ SymmetricProductSpace.points s}ᶜ with hOdef
  have hO : IsOpen O := (isClosed_puncture_mem H.1).isOpen_compl
  -- no height escapes to an end
  have hend : ∀ c : ℂ, c ∈ closedBall (0 : ℂ) 1 → diskExtension wW c ∈ O →
      ∃ W ∈ 𝓝 c, ∀ᶠ j in atTop, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ W → w j z ∈ O := by
    intro c hc hcO
    rw [diskExtension, dif_pos hc] at hcO
    obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1
      (wW.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hcO))
    refine ⟨closedBall c (δ / 2), closedBall_mem_nhds c (half_pos hδ), ?_⟩
    have hK : IsCompact {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ closedBall c (δ / 2)} :=
      (isClosed_closedBall.preimage continuous_subtype_val).isCompact
    refine (hlim.eventually (ContinuousMap.eventually_mapsTo hK hO fun z hz =>
      hδO ?_)).mono fun j hj z hz => hj hz
    rw [mem_ball, Subtype.dist_eq]
    exact (mem_closedBall.1 hz).trans_lt (half_lt_self hδ)
  obtain ⟨W₁, hW₁, hev₁⟩ := hend Complex.I (by simp) htop
  obtain ⟨W₂, hW₂, hev₂⟩ := hend (-Complex.I) (by simp) hbot
  obtain ⟨R₁, hR₁⟩ := StripDisc.exists_forall_stripMap_mem_top hW₁
  obtain ⟨R₂, hR₂⟩ := StripDisc.exists_forall_stripMap_mem_bot hW₂
  -- every height is near one of the limit
  have hnear : ∀ ε > 0, ∀ᶠ j in atTop, ∀ i, ∃ l, |ts j i - t l| < ε := by
    intro ε hε
    have hC : IsCompact (Icc (-R₂) R₁ \ ⋃ l, ball (t l) ε) :=
      isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_ball)
    have hmid := h.eventually_forall_rel (isCompact_singleton (x := (1 : ℝ)).prod hC)
      (prod_mono (by simp) (subset_univ _)) (hO.prod isOpen_univ) fun p hp => by
      obtain ⟨hp1 : p.1 = 1, -, hp2⟩ := hp
      refine ⟨?_, mem_univ _⟩
      show H.puncture ∉ SymmetricProductSpace.points (stripForm wW p)
      rw [show p = ((1 : ℝ), p.2) by ext <;> simp [*]]
      intro hp'
      obtain ⟨l, hl⟩ := (hpt p.2).1 hp'
      exact hp2 (mem_iUnion.2 ⟨l, by simp [hl, hε]⟩)
    filter_upwards [hmid, hev₁, hev₂] with j hj h1 h2 i
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have hp : H.puncture ∈ SymmetricProductSpace.points (stripForm (w j) (1, ts j i)) :=
      (hpts j _).2 ⟨i, rfl⟩
    have hs : ((1 : ℝ), ts j i) ∈ closedStrip := ⟨by simp, mem_univ _⟩
    rcases le_or_gt R₁ (ts j i) with hc | hc
    · rw [stripForm_eq_apply _ hs] at hp
      exact h1 _ (hR₁ _ (by simp) (by simpa using hc)) hp
    rcases lt_or_ge (ts j i) (-R₂) with hc' | hc'
    · rw [stripForm_eq_apply _ hs] at hp
      exact h2 _ (hR₂ _ (by simp) (by simp; linarith)) hp
    refine (hj (1, ts j i) ⟨rfl, ⟨hc', hc.le⟩, fun hu => ?_⟩).1 hp
    obtain ⟨l, hl⟩ := mem_iUnion.1 hu
    exact (hno l).not_gt (by simpa [Real.dist_eq] using hl)
  -- every height of the limit is the limit of heights
  have hsurj : ∀ ε > 0, ∀ᶠ j in atTop, ∀ l, ∃ i, |ts j i - t l| < ε := fun ε hε =>
    eventually_all.2 fun l => by
      by_contra hno
      rw [not_eventually] at hno
      obtain ⟨ψ, hψ, hψl⟩ := extraction_of_frequently_atTop hno
      refine (h.comp hψ).puncture_notMem_edge hJ hU hpU hε (.of_forall fun j s hs hp => ?_)
        ((hpt _).2 ⟨l, rfl⟩)
      obtain ⟨i, rfl⟩ := (hpts _ _).1 hp
      exact hψl j ⟨i, hs⟩
  obtain ⟨γ, hγ, hsep⟩ : ∃ γ > 0, ∀ a b : Fin L, a < b → 2 * γ ≤ t b - t a := by
    have : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ a b : Fin L, a < b → 2 * γ ≤ t b - t a :=
      eventually_all.2 fun a => eventually_all.2 fun b => by
        by_cases hab : a < b
        · exact ((eventually_lt_nhds (half_pos (sub_pos.2 (ht hab)))).mono
            fun γ hγ _ => by linarith).filter_mono nhdsWithin_le_nhds
        · exact .of_forall fun γ h => absurd h hab
    obtain ⟨γ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨γ, h2, h1⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hnear (min ε γ) (lt_min hε hγ), hsurj (min ε γ) (lt_min hε hγ)] with j hj hj'
  choose f hf using hj
  have huniq : ∀ i a, |ts j i - t a| < min ε γ → f i = a := fun i a ha => by
    have h1 := abs_lt.1 ((hf i).trans_le (min_le_right _ _))
    have h2 := abs_lt.1 (ha.trans_le (min_le_right _ _))
    rcases lt_trichotomy (f i) a with hl | hl | hl
    · linarith [hsep _ _ hl]
    · exact hl
    · linarith [hsep _ _ hl]
  have hsurjf : Function.Surjective f := fun a => (hj' a).imp fun i hi => huniq i a hi
  have hinj := Finite.injective_iff_surjective.2 hsurjf
  have hmono : StrictMono f := fun a b hab => by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hinj.ne hab.ne)
    have h1 := abs_lt.1 ((hf a).trans_le (min_le_right _ _))
    have h2 := abs_lt.1 ((hf b).trans_le (min_le_right _ _))
    linarith [hsep _ _ hlt, hts j hab]
  have hid : f = id := (hmono.range_inj strictMono_id).1 (by simp [hsurjf.range_eq])
  have := hf l
  rw [hid] at this
  rw [Real.dist_eq]
  exact this.trans_le (min_le_left _ _)

namespace East

/-- **The branch value.**  Let twisted curves converge uniformly to one of index one less with a
weak splitting or shuffle `τ` in the place of the set at `l`.  Then their heights converge to those
of the limit, and late ones have over half discs at the heights exactly one point with one preimage
fewer than the genus, which is at the height with index `l` and tends to the centre there. -/
theorem exists_nearby_branch (hH : H.IsBirth) (hU : IsOpen U) (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    {V : H.Surface → ℂ} (hV : IsAngularField H V) {l : ℕ} (hl : l < ρs.length)
    {τ : Finset (Fin (4 * k) × Fin (4 * k))} (hτ : IsWeakSplitting ρs[l] τ ∨ IsWeakShuffle ρs[l] τ)
    (hv : H.IsCurve J x y (ρs.set l τ) Pm Pp E u v) {n : H.Surface → ℤ}
    (hn : H.IsDomain Pm Pp u v n) (hw : IsTautological H.1 Pm Pp u v wW)
    {t : Fin (ρs.set l τ).length → ℝ} (ht : StrictMono t)
    (hcov : ∀ q ∈ E, ∃ i, v q = 1 + t i * Complex.I)
    (hiff : ∀ (i : Fin (ρs.set l τ).length) c, c ∈ (ρs.set l τ)[(i : ℕ)] ↔
      ∃ q ∈ E, v q = 1 + t i * Complex.I ∧ H.HasChord u q c)
    (hindex : H.embeddedIndex x y n ρs = H.embeddedIndex x y n (ρs.set l τ) + 1)
    {Xs : ℕ → Type} [∀ j, TopologicalSpace (Xs j)]
    [∀ j, ChartedSpace (EuclideanHalfSpace 2) (Xs j)] {Pms Pps Es : ∀ j, Set (Xs j)}
    {us : ∀ j, Xs j → H.Surface} {vs : ∀ j, Xs j → ℂ}
    (hc : ∀ j, H.IsCurve J x y ρs (Pms j) (Pps j) (Es j) (us j) (vs j))
    (hns : ∀ j, H.IsDomain (Pms j) (Pps j) (us j) (vs j) n)
    (hT : ∀ j, IsTautological H.1 (Pms j) (Pps j) (us j) (vs j) (w j))
    (hlim : Tendsto w atTop (𝓝 wW)) :
    ∃ (R : ℝ) (ts : ℕ → Fin ρs.length → ℝ) (b : ℕ → ℂ), 0 < R ∧ R ≤ 1 ∧
      (∀ j, StrictMono (ts j) ∧ (∀ q ∈ Es j, ∃ i, vs j q = 1 + ts j i * Complex.I) ∧
        ∀ (i : Fin ρs.length) c, c ∈ ρs[(i : ℕ)] ↔
          ∃ q ∈ Es j, vs j q = 1 + ts j i * Complex.I ∧ H.HasChord (us j) q c) ∧
      (∀ i : Fin ρs.length,
        Tendsto (fun j => ts j i) atTop (𝓝 (t (i.cast (List.length_set).symm)))) ∧
      Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ j in atTop,
        (∀ q ∈ Es j, |(vs j q).im - t ⟨l, by rwa [List.length_set]⟩| < R →
          vs j q = 1 + ts j ⟨l, hl⟩ * Complex.I) ∧
        0 < (b j).im ∧ ‖b j‖ < R ∧
        {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (ts j ⟨l, hl⟩) (b j)}.ncard + 1 = H.genus ∧
        (∀ ζ : ℂ, ‖ζ‖ < R → 0 ≤ ζ.im → ζ ≠ b j →
          {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (ts j ⟨l, hl⟩) ζ}.ncard = H.genus) ∧
        ∀ i : Fin ρs.length, i ≠ ⟨l, hl⟩ → ∀ ζ : ℂ, ‖ζ‖ < R → 0 ≤ ζ.im →
          {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (ts j i) ζ}.ncard = H.genus := by
  classical
  have hlen : (ρs.set l τ).length = ρs.length := List.length_set
  set e : Fin ρs.length → Fin (ρs.set l τ).length := Fin.cast hlen.symm
  set T : ℝ := t ⟨l, by rwa [List.length_set]⟩ with hTdef
  have hN : U ∈ 𝓝 H.puncture := hU.mem_nhds hpU
  have hs := isSimpleCurve_of_isCurve hv
  have hcs := fun j => isSimpleCurve_of_isCurve (hc j)
  obtain ⟨w', hw', hpts', -, hbot', htop'⟩ := hs.exists_isTautological
  obtain rfl := hw.unique hw'
  have hwind : ∀ j, ∀ a ∉ H.alphaSet ∪ H.betaSet, HasWindingAt a (w j) (n a) := fun j => by
    obtain ⟨w', hw', h'⟩ := hns j
    rwa [(hT j).unique hw']
  -- the limit map
  obtain ⟨M, K, hMK⟩ := exists_curveMap_bounds hN hJ hV x y n ρs
  obtain ⟨B, hlm⟩ := exists_isLimitMap_of_tendsto hH hv hw (M := M)
    (fun j => ⟨x, y, ρs, (hMK (w j) ⟨hwind j, _, _, _, _, _, _, _, _, hc j, hT j⟩).1⟩) hlim
  -- the heights
  have hpt : ∀ s : ℝ, H.puncture ∈ SymmetricProductSpace.points (stripForm wW (1, s)) ↔
      ∃ i, t (e i) = s := fun s => by
    rw [hpts' (1, s) (by simp)]
    constructor
    · rintro ⟨q, -, hqv, hqu⟩
      obtain ⟨i, hi⟩ := hcov q ((hs.eq_puncture_iff q).1 hqu)
      exact ⟨i.cast hlen, by simpa [e] using congrArg Complex.im (hi.symm.trans hqv)⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨c, hc'⟩ := hv.nonempty_chords _ (List.getElem_mem (e i).2)
      obtain ⟨q, hq, hqv, -⟩ := (hiff (e i) c).1 hc'
      exact ⟨q, fun hP => disjoint_left.1 hs.punctures.2.2.2 hP hq, by simp [hqv],
        (hs.eq_puncture_iff q).2 hq⟩
  choose ts hts hcovs hiffs hpts using
    fun j => (hcs j).exists_height_data (hc j).nonempty_chords (hT j)
  have htend : ∀ i, Tendsto (fun j => ts j i) atTop (𝓝 (t (e i))) :=
    tendsto_height_of_tendsto hlm hJ hU hpU hlim
      (fun hp => (x.2.1 ((hbot'.2 _).1 hp)).1.2 rfl)
      (fun hp => (y.2.1 ((htop'.2 _).1 hp)).1.2 rfl)
      (ht.comp fun a b hab => (Fin.cast_lt_cast hlen.symm).2 hab) hpt hts hpts
  -- the other heights stay away
  obtain ⟨η, hη, hfar⟩ : ∃ η > 0, ∀ i : Fin ρs.length, i ≠ ⟨l, hl⟩ → 2 * η ≤ |t (e i) - T| := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i : Fin ρs.length, i ≠ ⟨l, hl⟩ → 2 * η ≤ |t (e i) - T| :=
      eventually_all.2 fun i => by
        by_cases hi : i = ⟨l, hl⟩
        · exact .of_forall fun η h => absurd hi h
        · have hpos : 0 < |t (e i) - T| := abs_pos.2 (sub_ne_zero.2 fun he => hi (Fin.ext (by
            simpa [e] using congrArg Fin.val (ht.injective he))))
          exact ((eventually_lt_nhds (half_pos hpos)).mono fun η hη _ => by linarith).filter_mono
            nhdsWithin_le_nhds
    obtain ⟨η, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  have hclose : ∀ᶠ j in atTop, ∀ i, |ts j i - t (e i)| < η := eventually_all.2 fun i => by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (htend i) η hη
  have honly : ∀ᶠ j in atTop, ∀ i, |ts j i - T| < η → i = ⟨l, hl⟩ :=
    hclose.mono fun j hj i hi => by_contra fun hne => by
      linarith [hfar i hne, hj i, abs_sub_le (t (e i)) (ts j i) T, abs_sub_comm (t (e i)) (ts j i)]
  -- one ramification more
  have hd := hs.isChordDomain hN hJ hn
  obtain ⟨m, hm⟩ := exists_quadrantSums hd
  have hram : ∀ j, ramification H.1 (Pms j) (Pps j) (vs j) {a | a.re ∈ Ioo (0 : ℝ) 1} =
      ramification H.1 Pm Pp v {a | a.re ∈ Ioo (0 : ℝ) 1} + 1 := fun j => by
    have hd' := (hcs j).isChordDomain hN hJ (hns j)
    have e1 := hs.embeddedIndex_eq_of_adjunction (D := 0) hd hm
      (by simpa using adjunction_of_isCurve hv hN hJ hV hn hd hm)
    have e2 := (hcs j).embeddedIndex_eq_of_adjunction (D := 0) hd' hm
      (by simpa using adjunction_of_isCurve (hc j) hN hJ hV (hns j) hd' hm)
    rw [hindex, e1, hlen] at e2
    have : (ramification H.1 (Pms j) (Pps j) (vs j) {a | a.re ∈ Ioo (0 : ℝ) 1} : ℚ) =
        ramification H.1 Pm Pp v {a | a.re ∈ Ioo (0 : ℝ) 1} + 1 := by linarith
    exact_mod_cast this
  -- over discs about the branch values of the limit the late curves are as ramified as it
  obtain ⟨C, δ, hL, hδC, -, hδ, hdisc⟩ :=
    hlm.exists_eventually_ramification_disc hN hJ hV hs hw (fun _ _ => rfl) hn hm
  have hδ0 : ∀ c, δ c = 0 := fun c => by
    by_cases hcC : c ∈ C
    · exact Finset.sum_eq_zero_iff.1 (hδ.2 ⟨hv.embedded, fun c _ e he z hz ht _ =>
        ((hv.holomorphic e he).2.2 z ⟨hz, ht⟩).2⟩) c hcC
    · exact hδC c hcC
  choose R₀ hR₀ hR₀1 hfree using fun i : Fin ρs.length => exists_edge_radius (L := 1)
    (c := fun _ _ => (0 : ℝ)) (fun i i' h => absurd h (by omega)) (fun _ => C)
    (fun _ => hL.inside) 0 (t (e i))
  obtain ⟨R, hR, hRη, hRle⟩ : ∃ R > 0, R ≤ η ∧ ∀ i, R ≤ R₀ i := by
    have : Nonempty (Fin ρs.length) := ⟨⟨l, hl⟩⟩
    exact ⟨min η (Finset.univ.inf' Finset.univ_nonempty R₀),
      lt_min hη ((Finset.lt_inf'_iff _).2 fun i _ => hR₀ i), min_le_left _ _,
      fun i => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))⟩
  have hR1 : R ≤ 1 := (hRle ⟨l, hl⟩).trans (hR₀1 _)
  -- the half discs at the heights
  set S : Set ℂ := ⋃ i : Fin ρs.length, eastPoint (t (e i)) '' {ζ | ‖ζ‖ < R ∧ 0 < ζ.im}
  have hSs : S ⊆ {a | a.re ∈ Ioo (0 : ℝ) 1} := by
    intro z hz
    obtain ⟨i, ζ, ⟨hζ, hi⟩, rfl⟩ := mem_iUnion.1 hz
    have := ((le_abs_self _).trans (Complex.abs_im_le_norm ζ)).trans_lt (hζ.trans_le hR1)
    simp only [mem_ofPred_eq, eastPoint_re, mem_Ioo]
    constructor <;> linarith
  have hsep : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      2 * r < dist (stripMap c) (stripMap c') := by
    refine (Finset.eventually_all C).2 fun c hc => (Finset.eventually_all C).2 fun c' hc' => ?_
    by_cases he : c = c'
    · exact Eventually.of_forall fun r hr => absurd he hr
    · have hd : 0 < dist (stripMap c) (stripMap c') := dist_pos.2 fun e' => he (by
        rw [← stripInv_stripMap (Ioo_subset_Icc_self (hL.inside c hc)), e',
          stripInv_stripMap (Ioo_subset_Icc_self (hL.inside c' hc'))])
      exact (eventually_lt_nhds (half_pos hd)).mono fun r hr _ => by linarith
  obtain ⟨r, ⟨hrfree, hrdisc⟩, hrsep⟩ := (((eventually_all.2 hfree).and ((Finset.eventually_all C).2
    fun c hc => hdisc c (hL.inside c hc))).and (hsep.filter_mono nhdsWithin_le_nhds)).exists
  have hle : ∀ᶠ j in atTop, ramification H.1 (Pms j) (Pps j) (vs j) S ≤ 1 := by
    filter_upwards [eventually_all.2 hrfree, (Finset.eventually_all C).2 hrdisc]
      with j hjfree hjdisc
    obtain ⟨C', hL'⟩ := exists_localCounts_of_isCurve hN hJ hV (hc j) (hT j) (hns j)
    set D : ℂ → Set ℂ := fun c => {a | a.re ∈ Ioo (0 : ℝ) 1 ∧ stripMap a ∈ ball (stripMap c) r}
    have hd : Disjoint (C'.filter (· ∈ S)) (C.biUnion fun c => C'.filter (· ∈ D c)) := by
      refine Finset.disjoint_left.2 fun a ha ha' => ?_
      obtain ⟨i, ζ, ⟨hζ, hi⟩, rfl⟩ := mem_iUnion.1 (Finset.mem_filter.1 ha).2
      obtain ⟨c, hc', hac⟩ := Finset.mem_biUnion.1 ha'
      have := (hjfree i ζ (hζ.trans_le (hRle i)) hi).2
      simp only [add_zero, mem_iUnion, not_exists] at this
      exact this 0 c hc' ⟨(Finset.mem_filter.1 hac).2.1, by
        simpa using (Finset.mem_filter.1 hac).2.2⟩
    have hdisj : (C : Set ℂ).PairwiseDisjoint fun c => C'.filter (· ∈ D c) := by
      refine fun c hc c' hc' hne => Finset.disjoint_left.2 fun a ha ha' => ?_
      have ha1 : dist (stripMap a) (stripMap c) < r := (Finset.mem_filter.1 ha).2.2
      have ha2 : dist (stripMap a) (stripMap c') < r := (Finset.mem_filter.1 ha').2.2
      linarith [hrsep c hc c' hc' hne, dist_triangle_left (stripMap c) (stripMap c') (stripMap a)]
    have hin : ∀ c ∈ C, ∑ a ∈ C' with a ∈ D c,
        (H.genus - {q | q ∉ Pms j ∪ Pps j ∧ vs j q = a}.ncard) =
        H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard := fun c hc' => by
      have := hjdisc c hc' H.twist H.connected_support H.free_below hV.ne_zero_support _ x y ρs _ _
        _ _ _ n (hc j) (hns j) (hT j)
      rw [hδ0, mul_zero, add_zero, hL'.ramification_eq fun a ha => ha.1] at this
      exact this
    have htot := hram j
    rw [hL'.ramification_eq subset_rfl, hL.ramification_eq subset_rfl,
      Finset.filter_true_of_mem (p := fun a => a ∈ {a : ℂ | a.re ∈ Ioo (0 : ℝ) 1}) hL'.inside,
      Finset.filter_true_of_mem (p := fun a => a ∈ {a : ℂ | a.re ∈ Ioo (0 : ℝ) 1}) hL.inside,
      ← Finset.sum_congr rfl hin, ← Finset.sum_biUnion hdisj] at htot
    have hsum := Finset.sum_le_sum_of_subset
      (f := fun a => H.genus - {q | q ∉ Pms j ∪ Pps j ∧ vs j q = a}.ncard)
      (show C'.filter (· ∈ S) ∪ C.biUnion (fun c => C'.filter (· ∈ D c)) ⊆ C' from
        Finset.union_subset (Finset.filter_subset _ _)
          (Finset.biUnion_subset.2 fun c _ => Finset.filter_subset _ _))
    rw [Finset.sum_union hd] at hsum
    rw [hL'.ramification_eq hSs]
    omega
  -- some branch value is late in every half disc
  have hdef : ∀ ε > 0, ε ≤ R → ∀ᶠ j in atTop, ∃ ζ : ℂ, ‖ζ‖ < ε ∧ 0 < ζ.im ∧
      {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint T ζ}.ncard ≠ H.genus := by
    intro ε hε hεR
    by_contra hno
    rw [not_eventually] at hno
    obtain ⟨ψ, hψ, hψfull⟩ := extraction_of_frequently_atTop hno
    simp only [not_exists, not_and, not_not] at hψfull
    have hh : IsLimitMap H J M (fun j => translate ((fun _ => (0 : ℝ)) j) (w (ψ j)))
        (stripForm wW) B := by
      simpa only [Orbits.translate_zero] using hlm.comp hψ
    refine ne_of_weakMove hτ (Finset.ext fun d => ?_)
    have key := mem_chords_iff_of_full hh hJ hU hpU (fun j => (hcs (ψ j)).isTwistedCurve)
      (fun j => hT (ψ j)) (fun j => hcovs (ψ j)) (fun j => hiffs (ψ j)) hs hw (fun _ _ => rfl) hε
      (.of_forall fun j ζ hζ hi => by simpa only [add_zero] using hψfull j ζ hζ hi)
      (l := ⟨l, hl⟩)
      (by simpa [e, hTdef, Function.comp_def] using (htend ⟨l, hl⟩).comp hψ.tendsto_atTop)
      ((hψ.tendsto_atTop.eventually honly).mono fun j hj i hi =>
        hj i (lt_of_lt_of_le (by simpa using hi) (hεR.trans hRη))) d
    rw [key]
    simpa using hiff ⟨l, by rwa [List.length_set]⟩ d
  have hmem : ∀ i (ξ : ℂ), ‖ξ‖ < R → 0 < ξ.im → eastPoint (t (e i)) ξ ∈ S := fun i ξ hξ hi =>
    mem_iUnion.2 ⟨i, mem_image_of_mem _
      (show ξ ∈ {ζ : ℂ | ‖ζ‖ < R ∧ 0 < ζ.im} from ⟨hξ, hi⟩)⟩
  have hapart : ∀ i, i ≠ ⟨l, hl⟩ → ∀ ξ ζ : ℂ, ‖ξ‖ < R → ‖ζ‖ < R →
      eastPoint (t (e i)) ξ ≠ eastPoint T ζ := fun i hne ξ ζ hξ hζ he => by
    have him : t (e i) - T = ζ.re - ξ.re := by
      have := congrArg Complex.im he
      simp only [eastPoint_im] at this
      linarith
    have := hfar i hne
    rw [him] at this
    linarith [abs_sub ζ.re ξ.re, Complex.abs_re_le_norm ξ, Complex.abs_re_le_norm ζ]
  have hone : ∀ᶠ j in atTop, ∃ ζ : ℂ, (‖ζ‖ < R ∧ 0 < ζ.im) ∧
      {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint T ζ}.ncard + 1 = H.genus ∧
      ∀ i (ξ : ℂ), ‖ξ‖ < R → 0 < ξ.im → (i = ⟨l, hl⟩ → ξ ≠ ζ) →
        {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (t (e i)) ξ}.ncard = H.genus := by
    filter_upwards [hle, hdef R hR le_rfl] with j hj ⟨ζ, hζ, hi₀, hne⟩
    have hS' : ∀ z ∈ S, z.re ∈ Icc (0 : ℝ) 1 := fun z hz => Ioo_subset_Icc_self (hSs hz)
    have hT' : eastPoint T ζ ∈ S := hmem ⟨l, hl⟩ ζ hζ hi₀
    have h1 : ramification H.1 (Pms j) (Pps j) (vs j) S = 1 := le_antisymm hj
      (Nat.one_le_iff_ne_zero.2 fun h0 => hne ((hcs j).ncard_eq_of_ramification_eq_zero hS' h0 hT'))
    obtain ⟨z, -, hz1, hz2⟩ := (hcs j).exists_of_ramification_eq_one hS' h1
    obtain rfl : eastPoint T ζ = z := by_contra fun h => hne (hz2 _ hT' h)
    refine ⟨ζ, ⟨hζ, hi₀⟩, hz1, fun i ξ hξ hi hne' => hz2 _ (hmem i ξ hξ hi) fun he => ?_⟩
    by_cases hil : i = ⟨l, hl⟩
    · subst hil
      exact hne' rfl (eastPoint_injective T he)
    · exact hapart i hil ξ ζ hξ hζ he
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hone
  choose! b₀ hb₀ using hN₀
  have hone' : ∀ᶠ j in atTop, (‖b₀ j‖ < R ∧ 0 < (b₀ j).im) ∧
      {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint T (b₀ j)}.ncard + 1 = H.genus ∧
      ∀ i (ξ : ℂ), ‖ξ‖ < R → 0 < ξ.im → (i = ⟨l, hl⟩ → ξ ≠ b₀ j) →
        {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (t (e i)) ξ}.ncard = H.genus :=
    eventually_atTop.2 ⟨N₀, hb₀⟩
  have hb₀0 : Tendsto b₀ atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
    filter_upwards [hone', hdef (min ε R) (lt_min hε hR) (min_le_right _ _)] with j hj
      ⟨ζ, hζ, hi, hne⟩
    rw [dist_zero_right]
    by_contra hcon
    exact hne (hj.2.2 ⟨l, hl⟩ ζ (hζ.trans_le (min_le_right _ _)) hi fun _ he =>
      hcon (he ▸ hζ.trans_le (min_le_left _ _)))
  set s : ℕ → ℝ := fun j => ts j ⟨l, hl⟩ with hsdef
  have hs0 : Tendsto (fun j => ((s j - T : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [e, hTdef, s, Function.comp_def] using ((Complex.continuous_ofReal.tendsto _).comp
      ((htend ⟨l, hl⟩).sub_const T))
  have hb : Tendsto (fun j => b₀ j - ((s j - T : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa using hb₀0.sub hs0
  refine ⟨R / 2, ts, fun j => b₀ j - ((s j - T : ℝ) : ℂ), half_pos hR, by linarith,
    fun j => ⟨hts j, hcovs j, hiffs j⟩, htend, hb, ?_⟩
  filter_upwards [hone', honly, Metric.tendsto_nhds.1 hb (R / 2) (half_pos hR),
    Metric.tendsto_nhds.1 hs0 (R / 2) (half_pos hR),
    eventually_all.2 fun i => Metric.tendsto_nhds.1 (htend i) (R / 2) (half_pos hR)]
    with j ⟨⟨hbn, hbi⟩, hb1, hb2⟩ hj hbd hsd hall
  rw [dist_zero_right] at hbd hsd
  have hmove : ∀ ζ : ℂ, eastPoint (s j) ζ = eastPoint T (ζ + ((s j - T : ℝ) : ℂ)) := fun ζ => by
    simp only [eastPoint]
    push_cast
    ring
  refine ⟨fun q hq hqT => ?_, by simpa using hbi, hbd, ?_, fun ζ hζ hi hne => ?_,
    fun i hne ζ hζ hi => ?_⟩
  · obtain ⟨i, hi⟩ := hcovs j q hq
    rw [hi] at hqT ⊢
    rw [hj i (lt_of_lt_of_le (by simpa using hqT)
      ((half_le_self hR.le).trans hRη))]
  · show {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (s j) _}.ncard + 1 = H.genus
    rw [hmove, sub_add_cancel]
    exact hb1
  · show {q | q ∉ Pms j ∪ Pps j ∧ vs j q = eastPoint (s j) ζ}.ncard = H.genus
    rcases hi.lt_or_eq with hi | hi
    · rw [hmove]
      refine hb2 ⟨l, hl⟩ _ ((norm_add_le _ _).trans_lt (by linarith)) (by simpa using hi)
        fun _ he => hne ?_
      rw [← he, add_sub_cancel_right]
    · exact (hcs j).fibre_bounds.2.1 _ (.inr (by simp [← hi]))
  · rcases hi.lt_or_eq with hi | hi
    · have hd : ‖((ts j i - t (e i) : ℝ) : ℂ)‖ < R / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
        exact hall i
      rw [show eastPoint (ts j i) ζ = eastPoint (t (e i)) (ζ + ((ts j i - t (e i) : ℝ) : ℂ)) by
        simp only [eastPoint]
        push_cast
        ring]
      exact hb2 i _ ((norm_add_le _ _).trans_lt (by linarith)) (by simpa using hi)
        fun he => absurd he hne
    · exact (hcs j).fibre_bounds.2.1 _ (.inr (by simp [← hi]))

end East

end BorderedFloer.Isotopy

end
