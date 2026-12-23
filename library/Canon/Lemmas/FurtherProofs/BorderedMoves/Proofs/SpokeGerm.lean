/-
An embedding of the radii of a polygon surface along the arcs of a system of α-curves.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.SurfaceType
import Canon.Lemmas.FurtherProofs.BorderedMoves.GermGluing
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.ArcStrip

/-!
# The radii along the arcs

When the arcs of a system leave the puncture at the middle angles, a neighbourhood of the marked
disc and the cores in the surface of the pointed matched circle is embedded in the surface of the
diagram: the disc by the conjugated chart at the puncture, scaled, and the cores along the arcs.

## Main definitions

* `FurtherProofs.IsSpokeGerm`: such embeddings.

## Main results

* `FurtherProofs.exists_isSpokeGerm`: they exist.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric Function BorderedFloer BorderedFloer.PointedMatchedCircle
  FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- On the open set `O` around the radii the map `f` is injective and misses the α-circles; in the
disc it is the conjugated chart scaled by `ε`, and along the cores, each seen from one of its
ends, it runs along the arcs and reverses orientation. -/
structure IsSpokeGerm (A : AlphaSystem H) (foot : Fin (2 * k) → Fin (4 * k)) (ε : ℝ)
    (O : Set Z.Surface) (f : Z.Surface → H.Surface) : Prop where
  isOpen : IsOpen O
  subset : Z.radii (1 / 2) ⊆ O
  continuousOn : ContinuousOn f O
  injOn : InjOn f O
  mapsTo : MapsTo f O (⋃ i, range (A.2.alpha i))ᶜ
  disc : ∀ᶠ z in 𝓝ˢ (closedBall (0 : ℂ) (1 / 2)),
    f (Z.planePoint z) = H.endChart.symm (ε * conj z)
  core : ∀ i, ∀ s ∈ Icc (-Real.log 2) (Real.log 2), ∃ (γ : ℝ → H.Surface) (S : ℂ → H.Surface),
    IsStripAt γ S s ∧ ∀ᶠ w in 𝓝 (s : ℂ), f (Z.sideMap (foot i) w) = S (conj w)
  image : ∀ i, f '' Surface.handleCore Z i = range (A.2.arc i) \ endDisc H (ε / 2)

/-- The plane is open in the surface near points of the open disc. -/
theorem map_nhds_planePoint (Z : PointedMatchedCircle k) {z : ℂ} (hz : ‖z‖ < 1) :
    map Z.planePoint (𝓝 z) = 𝓝 (Z.planePoint z) := by
  have h := Z.isOpenEmbedding_discEmb.map_nhds_eq ⟨z, mem_ball_zero_iff.2 hz⟩
  rwa [show Z.discEmb = Z.planePoint ∘ Subtype.val from rfl, ← Filter.map_map,
    isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq] at h

/-- The strips are open. -/
theorem isOpen_sideBox (k : ℕ) : IsOpen (sideBox k) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

/-- A strip across a side is open in the surface. -/
theorem map_nhds_sideMap (Z : PointedMatchedCircle k) (p : Fin (4 * k)) {w : ℂ}
    (hw : w ∈ sideBox k) : map (Z.sideMap p) (𝓝 w) = 𝓝 (Z.sideMap p w) := by
  have h := (Z.isOpenEmbedding_sideEmb p).map_nhds_eq ⟨w, hw⟩
  rwa [show Z.sideEmb p = Z.sideMap p ∘ Subtype.val from rfl, ← Filter.map_map,
    (isOpen_sideBox k).isOpenEmbedding_subtypeVal.map_nhds_eq] at h

/-- In the conjugated chart the direction of an end is that of the middle of its side. -/
theorem mul_exp_conj (hang : ∀ q, H.angle q = -midAngle q) (ε : ℝ) (q : Fin (4 * k)) (w : ℂ) :
    (ε : ℂ) * Complex.exp (conj w + H.angle q * Complex.I) = ε * conj (sectorPoint q w) := by
  rw [sectorPoint, ← Complex.exp_conj, hang q]
  simp

/-- **The radii along the arcs.** -/
theorem exists_isSpokeGerm (hang : ∀ q, H.angle q = -midAngle q) (A : AlphaSystem H)
    {foot : Fin (2 * k) → Fin (4 * k)} (hfoot : ∀ i, Z.matching (foot i) = i) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ O f, IsSpokeGerm A foot ε O f := by
  filter_upwards [eventually_all.2 fun i => exists_arcStrip A (foot i),
    Ioo_mem_nhdsGT (lt_min one_pos A.1.2.1)] with ε hS hε
  choose S γ hstrip hinj him hoff h0 h1 using hS
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
  have hεA : ε < A.1 := hε.2.trans_le (min_le_right _ _)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : Option (Fin (2 * k)) → Set ℂ := fun o =>
    o.elim (closedBall 0 (1 / 2)) fun _ => (fun s : ℝ => (s : ℂ)) '' Icc (-Real.log 2) (Real.log 2)
  let E : Option (Fin (2 * k)) → ℂ → Z.Surface := fun o =>
    o.elim Z.planePoint fun i => Z.sideMap (foot i)
  let F : Option (Fin (2 * k)) → ℂ → H.Surface := fun o =>
    o.elim (fun z => H.endChart.symm (ε * conj z)) fun i w => S i (conj w)
  have hbox : ∀ i : Fin (2 * k), ∀ s ∈ Icc (-Real.log 2) (Real.log 2), (s : ℂ) ∈ sideBox k :=
    fun i s hs => ofReal_mem_sideBox (foot i) (abs_le.2 hs)
  have hsmall : ∀ z : ℂ, ‖z‖ < 1 → (ε : ℂ) * conj z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hε0.le]
    nlinarith [norm_nonneg z]
  have hsymm : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt H.endChart.symm z := fun z hz =>
    H.endChart.symm.continuousAt (show z ∈ H.endChart.target from H.endChart_spec.2.2.1.symm ▸ hz)
  have hFd : ∀ z : ℂ, ‖z‖ < 1 → ContinuousAt (fun z : ℂ => H.endChart.symm (ε * conj z)) z :=
    fun z hz => ContinuousAt.comp (f := fun z : ℂ => (ε : ℂ) * conj z) (hsymm _ (hsmall z hz))
      (by fun_prop)
  have hFs : ∀ i, ∀ s ∈ Icc (-Real.log 2) (Real.log 2),
      ∀ᶠ w in 𝓝 (s : ℂ), ContinuousAt (fun w => S i (conj w)) w := fun i s hs => by
    have h := (Complex.continuous_conj.tendsto' (s : ℂ) s (Complex.conj_ofReal s)).eventually
      (hstrip i s hs).1.smooth
    filter_upwards [h] with w hw
    exact hw.continuousAt.comp Complex.continuous_conj.continuousAt
  have hSγ : ∀ i, ∀ s ∈ Icc (-Real.log 2) (Real.log 2), S i (conj (s : ℂ)) = γ i s :=
    fun i s hs => by rw [Complex.conj_ofReal]; exact (hstrip i s hs).1.eq.self_of_nhds
  have hKbox : ∀ i, ∀ a ∈ K (some i), ∃ s ∈ Icc (-Real.log 2) (Real.log 2), (s : ℂ) = a :=
    fun i a ha => ha
  have hEc : ∀ i, ∀ a ∈ K i, ContinuousAt (E i) a := fun i a ha => by
    cases i with
    | none => exact (map_nhds_planePoint Z ((mem_closedBall_zero_iff.1 ha).trans_lt
        (by norm_num))).le
    | some i =>
      obtain ⟨s, hs, rfl⟩ := ha
      exact (map_nhds_sideMap Z (foot i) (hbox i s hs)).le
  have hFc : ∀ i, ∀ a ∈ K i, ContinuousAt (F i) a := fun i a ha => by
    cases i with
    | none => exact hFd a ((mem_closedBall_zero_iff.1 ha).trans_lt (by norm_num))
    | some i =>
      obtain ⟨s, hs, rfl⟩ := ha
      exact (hFs i s hs).self_of_nhds
  -- where both are apart nothing is to be shown
  have hne : ∀ i j, ∀ a ∈ K i, ∀ b ∈ K j, E i a ≠ E j b → F i a ≠ F j b →
      ∀ᶠ p in 𝓝 (a, b), (E i p.1 = E j p.2 ↔ F i p.1 = F j p.2) := fun i j a ha b hb h h' => by
    have e := ((hEc i a ha).comp_of_eq continuousAt_fst rfl : ContinuousAt
      (fun p : ℂ × ℂ => E i p.1) (a, b)).prodMk ((hEc j b hb).comp_of_eq continuousAt_snd rfl :
        ContinuousAt (fun p : ℂ × ℂ => E j p.2) (a, b))
    have f := ((hFc i a ha).comp_of_eq continuousAt_fst rfl : ContinuousAt
      (fun p : ℂ × ℂ => F i p.1) (a, b)).prodMk ((hFc j b hb).comp_of_eq continuousAt_snd rfl :
        ContinuousAt (fun p : ℂ × ℂ => F j p.2) (a, b))
    filter_upwards [e.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds h),
      f.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds h')] with p hp hp'
    exact iff_of_false hp hp'
  have hdd : ∀ z z' : ℂ, ‖z‖ < 1 → ‖z'‖ < 1 → (Z.planePoint z = Z.planePoint z' ↔
      H.endChart.symm (ε * conj z) = H.endChart.symm (ε * conj z')) := fun z z' hz hz' => by
    refine ⟨fun h => by rw [Z.eq_of_planePoint_eq hz hz'.le h], fun h => congrArg _ ?_⟩
    have hm : ∀ w : ℂ, ‖w‖ < 1 → (ε : ℂ) * conj w ∈ H.endChart.target := fun w hw =>
      H.endChart_spec.2.2.1.symm ▸ hsmall w hw
    exact (starRingEnd ℂ).injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε0.ne')
      (H.endChart.symm.injOn (hm z hz) (hm z' hz') h))
  -- the disc and a core
  have hend : ∀ i (g : ℂ → ℂ) (s : ℂ), ContinuousAt g s → ‖g s‖ < 1 →
      (∀ᶠ w in 𝓝 s, Z.sideMap (foot i) w = Z.planePoint (g w)) →
      (∀ᶠ w in 𝓝 s, S i (conj w) = H.endChart.symm (ε * conj (g w))) →
      ∀ a ∈ closedBall (0 : ℂ) (1 / 2), ∀ᶠ p in 𝓝 (a, s), (E none p.1 = E (some i) p.2 ↔
        F none p.1 = F (some i) p.2) := fun i g s hg hgs hE hF a ha => by
    rw [mem_closedBall_zero_iff] at ha
    have h2 : ∀ᶠ w in 𝓝 s, ‖g w‖ < 1 := hg.norm.eventually (Iio_mem_nhds hgs)
    have h1 : ∀ᶠ z in 𝓝 a, ‖z‖ < 1 :=
      continuous_norm.continuousAt.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [h1.prod_nhds (h2.and (hE.and hF))] with p ⟨h1, h2, h3, h4⟩
    show Z.planePoint p.1 = Z.sideMap (foot i) p.2 ↔
      H.endChart.symm (ε * conj p.1) = S i (conj p.2)
    rw [h3, h4]
    exact hdd _ _ h1 h2
  have hdisc : ∀ i, ∀ a ∈ K none, ∀ b ∈ K (some i),
      ∀ᶠ p in 𝓝 (a, b), (E none p.1 = E (some i) p.2 ↔ F none p.1 = F (some i) p.2) := by
    rintro i a ha _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · refine hend i (sectorPoint (foot i)) _ ?_ ?_ ?_ ?_ a ha
      · exact Continuous.continuousAt (by unfold sectorPoint; fun_prop)
      · rw [norm_sectorPoint, Real.exp_lt_one_iff, Complex.ofReal_re]
        linarith
      · have : ∀ᶠ w in 𝓝 ((-Real.log 2 : ℝ) : ℂ), w.re < 0 :=
          Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds (by
            rw [Complex.ofReal_re]; linarith))
        filter_upwards [this] with w hw
        exact if_pos hw.le
      · filter_upwards [(Complex.continuous_conj.tendsto' _ _ (Complex.conj_ofReal _)).eventually
          (h0 i)] with w hw
        rw [hw, mul_exp_conj hang]
    rcases hs.2.eq_or_lt with rfl | hs1
    · refine hend i (fun w => sectorPoint (Z.partner (foot i)) (-w)) _ ?_ ?_ ?_ ?_ a ha
      · exact Continuous.continuousAt (by unfold sectorPoint; fun_prop)
      · rw [norm_sectorPoint, Real.exp_lt_one_iff, Complex.neg_re, Complex.ofReal_re]
        linarith
      · have : ∀ᶠ w in 𝓝 ((Real.log 2 : ℝ) : ℂ), 0 < w.re :=
          Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by
            rwa [Complex.ofReal_re]))
        filter_upwards [this] with w hw
        exact if_neg hw.not_ge
      · filter_upwards [(Complex.continuous_conj.tendsto' _ _ (Complex.conj_ofReal _)).eventually
          (h1 i)] with w hw
        rw [hw, ← mul_exp_conj hang, map_neg]
    · refine hne _ _ a ha _ ⟨s, hs, rfl⟩ (fun h => ?_) fun h => ?_
      · have hn : 1 / 2 < Real.exp (-|s|) := by
          rw [one_div, ← Real.exp_log two_pos, ← Real.exp_neg, Real.exp_lt_exp, neg_lt_neg_iff]
          exact abs_lt.2 ⟨hs0, hs1⟩
        have ha' : ‖a‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 ha
        obtain ⟨z, hz, hzs⟩ : ∃ z : ℂ, ‖z‖ = Real.exp (-|s|) ∧
            Z.sideMap (foot i) s = Z.planePoint z := by
          rcases le_total s 0 with h | h
          · exact ⟨_, by rw [norm_sectorPoint, abs_of_nonpos h, neg_neg, Complex.ofReal_re],
              ((Z.sideEmb_eq_or (foot i) ⟨s, hbox i s hs⟩).1 (by simpa))⟩
          · exact ⟨_, by rw [norm_sectorPoint, abs_of_nonneg h, Complex.neg_re, Complex.ofReal_re],
              ((Z.sideEmb_eq_or (foot i) ⟨s, hbox i s hs⟩).2 (by simpa))⟩
        have h2 := Z.eq_of_planePoint_eq (z := a) (z' := z) (by linarith)
          (by rw [hz]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg s))) (h.trans hzs)
        rw [h2, hz] at ha'
        linarith
      · refine hoff i s ⟨hs0, hs1⟩ ⟨ε * conj a, ?_, h.trans (hSγ i s hs)⟩
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg hε0.le]
        nlinarith [mem_closedBall_zero_iff.1 ha]
  have hpair : ∀ i j, ∀ a ∈ K i, ∀ b ∈ K j,
      ∀ᶠ p in 𝓝 (a, b), (E i p.1 = E j p.2 ↔ F i p.1 = F j p.2) := by
    intro i j a ha b hb
    cases i with
    | none =>
      cases j with
      | none =>
        have hball : ∀ c ∈ K none, ∀ᶠ z in 𝓝 c, ‖z‖ < 1 := fun c hc =>
          continuous_norm.continuousAt.eventually (Iio_mem_nhds
            ((mem_closedBall_zero_iff.1 hc).trans_lt (by norm_num)))
        filter_upwards [(hball a ha).prod_nhds (hball b hb)] with p hp
        exact hdd _ _ hp.1 hp.2
      | some j => exact hdisc j a ha b hb
    | some i =>
      cases j with
      | none =>
        filter_upwards [(continuous_swap.tendsto (a, b)).eventually (hdisc i b hb a ha)] with p hp
        exact eq_comm.trans (hp.trans eq_comm)
      | some j =>
        obtain ⟨s, hs, rfl⟩ := ha
        obtain ⟨t, ht, rfl⟩ := hb
        rcases eq_or_ne i j with rfl | hij
        · have hbs : ∀ u ∈ Icc (-Real.log 2) (Real.log 2), ∀ᶠ w in 𝓝 (u : ℂ), w ∈ sideBox k :=
            fun u hu => (isOpen_sideBox k).mem_nhds (hbox i u hu)
          rcases eq_or_ne s t with rfl | hst
          · obtain ⟨Φ, hsΦ, hΦ⟩ := (hstrip i s hs).1.isLocalDiffeomorphAt
            have hΦs : ∀ᶠ w in 𝓝 (s : ℂ), conj w ∈ Φ.source :=
              (Complex.continuous_conj.tendsto' _ _ (Complex.conj_ofReal s)).eventually
                (Φ.open_source.mem_nhds hsΦ)
            filter_upwards [((hbs s hs).and hΦs).prod_nhds ((hbs s hs).and hΦs)] with p ⟨h1, h2⟩
            constructor
            · intro h
              have := congrArg Subtype.val ((Z.isOpenEmbedding_sideEmb (foot i)).injective
                (a₁ := ⟨p.1, h1.1⟩) (a₂ := ⟨p.2, h2.1⟩) h)
              exact congrArg (fun w => S i (conj w)) this
            · intro h
              have h' : Φ (conj p.1) = Φ (conj p.2) := (hΦ h1.2).symm.trans (Eq.trans h (hΦ h2.2))
              exact congrArg (Z.sideMap (foot i)) ((starRingEnd ℂ).injective
                (Φ.toPartialEquiv.injOn h1.2 h2.2 h'))
          · refine hne (some i) (some i) _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ (fun h => hst ?_)
              fun h => hst ?_
            · have := congrArg Subtype.val ((Z.isOpenEmbedding_sideEmb (foot i)).injective
                (a₁ := ⟨s, hbox i s hs⟩) (a₂ := ⟨t, hbox i t ht⟩) h)
              exact Complex.ofReal_injective this
            · exact hinj i hs ht ((hSγ i s hs).symm.trans (h.trans (hSγ i t ht)))
        · refine hne (some i) (some j) _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ (fun h => ?_) fun h => ?_
          · exact disjoint_left.1 (Z.disjoint_range_sideEmb (p := foot i) (q := foot j)
              (by rwa [hfoot, hfoot])) ⟨⟨s, hbox i s hs⟩, rfl⟩ ⟨⟨t, hbox j t ht⟩, h.symm⟩
          · have h1 := (him i).subset ⟨s, hs, rfl⟩
            have h2 := (him j).subset ⟨t, ht, rfl⟩
            rw [hfoot] at h1 h2
            have h' : γ i s = γ j t := (hSγ i s hs).symm.trans (h.trans (hSγ j t ht))
            have h3 : γ i s = H.puncture := (A.2.arc_spec.2 i j hij).subset ⟨h1.1, h' ▸ h2.1⟩
            exact h1.2 (h3 ▸ puncture_mem_endDisc (half_pos hε0))
  have hK : ∀ i, IsCompact (K i) := fun i => by
    cases i with
    | none => exact isCompact_closedBall 0 (1 / 2)
    | some i => exact isCompact_Icc.image Complex.continuous_ofReal
  have hEm : ∀ i, ∀ a ∈ K i, ∀ᶠ b in 𝓝 a, map (E i) (𝓝 b) = 𝓝 (E i b) := fun i a ha => by
    cases i with
    | none =>
      filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds
        ((mem_closedBall_zero_iff.1 ha).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)))] with z hz
      exact map_nhds_planePoint Z hz
    | some i =>
      obtain ⟨s, hs, rfl⟩ := ha
      filter_upwards [(isOpen_sideBox k).mem_nhds (hbox i s hs)] with w hw
      exact map_nhds_sideMap Z (foot i) hw
  have hFm : ∀ i, ∀ a ∈ K i, ∀ᶠ b in 𝓝 a, ContinuousAt (F i) b := fun i a ha => by
    cases i with
    | none =>
      filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds
        ((mem_closedBall_zero_iff.1 ha).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)))] with z hz
      exact hFd z hz
    | some i =>
      obtain ⟨s, hs, rfl⟩ := ha
      exact hFs i s hs
  have : Nonempty H.Surface := ⟨H.puncture⟩
  obtain ⟨O, f, hO, hKO, hf, hi, hfE⟩ := exists_gluedGerm hK hEm hFm hpair
  have hcore : ∀ i, Surface.handleCore Z i = E (some i) '' K (some i) := fun i => by
    rw [Z.handleCore_eq (hfoot i)]
    ext x
    constructor
    · rintro ⟨⟨w, hw⟩, ⟨him, hre⟩, rfl⟩
      exact ⟨w, ⟨w.re, abs_le.1 hre, Complex.ext (by simp) (by simpa using him.symm)⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨⟨s, hbox i s hs⟩, ⟨by simp, by simpa using abs_le.2 hs⟩, rfl⟩
  have hrad : Z.radii (1 / 2) ⊆ ⋃ i, E i '' K i := by
    rintro x (hx | ⟨q, r, hr, rfl⟩)
    · exact mem_iUnion.2 ⟨none, hx⟩
    · rcases le_total r (1 / 2) with h | h
      · refine mem_iUnion.2 ⟨none, _, ?_, (Z.polar_eq_planePoint hr _).symm⟩
        show _ ∈ closedBall (0 : ℂ) (1 / 2)
        rwa [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hr.1]
      · exact mem_iUnion.2 ⟨some (Z.matching q), hcore _ ▸ ⟨q, r, rfl, ⟨h, hr.2⟩, rfl⟩⟩
  have hα : IsOpen (⋃ i, range (A.2.alpha i))ᶜ := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (A.2.circle_spec.1 i).1.contMDiff.continuous).isClosed).isOpen_compl
  have hval : ∀ i, ∀ a ∈ K i, f (E i a) = F i a := fun i a ha => (hfE i).self_of_nhdsSet a ha
  have hγ : ∀ i, ∀ s ∈ Icc (-Real.log 2) (Real.log 2), f (Z.sideMap (foot i) s) = γ i s :=
    fun i s hs => (hval (some i) _ ⟨s, hs, rfl⟩).trans (hSγ i s hs)
  refine ⟨O ∩ f ⁻¹' (⋃ i, range (A.2.alpha i))ᶜ, f, hf.isOpen_inter_preimage hO hα,
    fun x hx => ?_, hf.mono inter_subset_left, hi.mono inter_subset_left, fun x hx => hx.2,
    hfE none, fun i s hs => ⟨γ i, S i, (hstrip i s hs).1, ?_⟩, fun i => ?_⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.1 (hrad hx)
    refine ⟨hKO i hxi, ?_⟩
    obtain ⟨a, ha, rfl⟩ := hxi
    rw [mem_preimage]
    cases i with
    | none =>
      rw [hval none a ha]
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      refine disjoint_left.1 (A.2.circle_spec.1 j).2 hj ⟨ε * conj a, ?_, rfl⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hε0.le]
      nlinarith [mem_closedBall_zero_iff.1 ha]
    | some i =>
      obtain ⟨s, hs, rfl⟩ := ha
      exact (hγ i s hs).symm ▸ (hstrip i s hs).2
  · exact (hfE (some i)).filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hs))
  · rw [hcore i, ← hfoot i, ← him i, hfoot i, image_image]
    ext x
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, (hγ i s hs).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, ⟨s, hs, rfl⟩, hγ i s hs⟩

end FurtherProofs

end
