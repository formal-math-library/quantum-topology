/-
A twisted curve at its punctures at east infinity.
-/
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# Twisted curves near the puncture of a bordered diagram

The twist does not move the points near the puncture, so that a twisted curve is holomorphic there
in the chart at the puncture where the almost complex structure is split.  Near a boundary puncture
with the chord `c` it maps a half disc one to one onto the sector between the ends of `c`.

## Main results

* `BorderedFloer.Isotopy.EastInfinity.exists_encard_preimage_nhds`: near one puncture.
* `BorderedFloer.Isotopy.EastInfinity.exists_ncard_preimage_near`: all preimages of points near the
  puncture.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Isotopy.EastInfinity

open BorderedFloer.EastInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {V : Set H.Surface} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- Where the structure is split the curve is holomorphic in the chart at the puncture. -/
theorem differentiableAt_endChart_comp (hc : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (hzt : ofComplex z ∈ e.target) (hP : e.symm (ofComplex z) ∉ Pm ∪ Pp)
    (hV : u (e.symm (ofComplex z)) ∈ V)
    (hsrc : u (e.symm (ofComplex z)) ∈ H.endChart.source) :
    DifferentiableAt ℂ (H.endChart ∘ u ∘ e.symm ∘ ofComplex) z := by
  obtain ⟨hsm, -, hCR⟩ := hc.holomorphic e he
  have hso : IsOpen {w : ℂ | 0 < w.im ∧ ofComplex w ∈ e.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (e.open_target.preimage continuous_ofComplex)
  have hzn := hso.mem_nhds (show z ∈ {w : ℂ | 0 < w.im ∧ ofComplex w ∈ e.target} from ⟨hz, hzt⟩)
  have hcu : ContinuousAt (u ∘ e.symm ∘ ofComplex) z := hc.continuous.1.continuousAt.comp
    (ContinuousAt.comp (e.continuousAt_symm hzt) continuous_ofComplex.continuousAt)
  -- near the puncture nothing moves
  have heq : (fun w => H.twist ((v ∘ e.symm ∘ ofComplex) w) ((u ∘ e.symm ∘ ofComplex) w)) =ᶠ[𝓝 z]
      u ∘ e.symm ∘ ofComplex := by
    filter_upwards [hcu.preimage_mem_nhds (H.endChart.open_source.mem_nhds hsrc)] with w hw
    exact H.twist.toFun_of_notMem _ _ (disjoint_right.1 H.twist.disjoint_support hw)
  have hCRz := hCR z ⟨hz, hzt⟩
  rw [heq.mfderiv_eq] at hCRz
  beta_reduce at hCRz
  rw [heq.eq_of_nhds] at hCRz
  exact differentiableAt_endChart_comp_of_eq (J := J)
    ((hsm.contMDiffAt hzn).congr_of_eventuallyEq heq.symm) (hJ _ (hc.strip _ hP) _ hV) hCRz hsrc

/-- Off the other punctures a puncture at east infinity has a neighbourhood on which the curve is
in a given neighbourhood of the puncture. -/
theorem eventually_near_puncture (hc : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture) {q : X} (hq : q ∈ E) :
    ∀ᶠ r in 𝓝 q, (r ∈ Pm ∪ Pp ∪ E → r = q) ∧ u r ∈ V := by
  have := hc.source.2
  refine Filter.Eventually.and ?_ (hc.continuous.1.continuousAt.eventually_mem
    (by rwa [(hc.eq_puncture_iff q).2 hq]))
  have hfin : ((Pm ∪ Pp ∪ E) \ {q}).Finite := hc.punctures.1.subset sdiff_subset
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds
    fun h : q ∈ (Pm ∪ Pp ∪ E) \ {q} => h.2 rfl] with r hr hr'
  by_contra hne
  exact hr ⟨hr', hne⟩

/-- **One puncture at east infinity.**  A neighbourhood of a puncture with the chord `c` maps one
to one onto the small part of the sector between the ends of `c`. -/
theorem exists_encard_preimage_nhds (hc : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {q : X}
    (hq : q ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hch : H.HasChord u q c) {U₀ : Set X}
    (hU₀ : U₀ ∈ 𝓝 q) :
    ∃ N ∈ 𝓝 q, N ⊆ U₀ ∧ ∃ ε > (0 : ℝ), ∀ s ∈ Ioo 0 ε, ∀ t ∈ Ioc (-(2 * π)) 0,
      {r ∈ N | u r = H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))}.encard =
        if t ∈ Icc (H.angle c.2) (H.angle c.1) then 1 else 0 := by
  have := hc.source.2
  obtain ⟨hsrc₀, hctr, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨hlt, U, hU, θ, hθc, hθ, hθends⟩ := hch
  have hVs : V ∩ H.endChart.source ∈ 𝓝 H.puncture :=
    inter_mem hV (H.endChart.open_source.mem_nhds hsrc₀)
  obtain ⟨r, hr, e, he, x₀, hψ⟩ := exists_halfDisc (hc.punctures.2.1 (Or.inr hq))
    (inter_mem (inter_mem hU hU₀) (eventually_near_puncture hc hVs hq))
  set D := Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} with hD
  set ψ := fun z : ℂ => e.symm (ofComplex (z + x₀)) with hψdef
  obtain ⟨hψ0, htarget, hψc, hψm, hψi, hψb, hψn⟩ := hψ
  have h0D : (0 : ℂ) ∈ D := ⟨Metric.mem_ball_self hr, le_refl (0 : ℝ)⟩
  have hne : ∀ z ∈ D, z ≠ 0 → ψ z ≠ q := fun z hz hz0 h => hz0 (hψi hz h0D (h.trans hψ0.symm))
  have hsrc : ∀ z ∈ D, u (ψ z) ∈ H.endChart.source := fun z hz => (hψm hz).2.2.2
  have hpunct : ∀ z ∈ D, z ≠ 0 → ψ z ∉ Pm ∪ Pp ∪ E := fun z hz hz0 h =>
    hne z hz hz0 ((hψm hz).2.1 h)
  have hnpunct : ∀ z ∈ D, z ≠ 0 → u (ψ z) ≠ H.puncture := fun z hz hz0 h =>
    hpunct z hz hz0 (Or.inr ((hc.eq_puncture_iff _).1 h))
  have hπ := Real.pi_pos
  have ha1 := H.angle_spec.2 c.1
  have ha2 := H.angle_spec.2 c.2
  have hab : H.angle c.2 < H.angle c.1 := H.angle_spec.1 hlt
  set f := fun z => H.endChart (u (ψ z)) with hf
  set θ' := fun z => θ (ψ z) with hθ'
  have hnear := fun z hz hz0 => hθ (ψ z) ⟨(hψm (x := z) hz).1.1, hne z hz hz0⟩
  obtain ⟨ρ, hρ, hρr, ε, hε, hcount⟩ :=
    SectorPuncture.exists_encard_preimage (f := f) (θ := θ') (Φ := range H.angle) hr
      (H.endChart.continuousOn.comp (hc.continuous.1.comp_continuousOn hψc) hsrc)
      (fun z hz => by
        have hz' : z ∈ D := ⟨hz.1, show (0 : ℝ) ≤ z.im from le_of_lt hz.2⟩
        have hzne : z ≠ 0 := fun h => by simpa [h] using hz.2
        have hshift : 0 < (z + x₀).im := by simpa using hz.2
        have := differentiableAt_endChart_comp hc hJ he hshift (htarget z hz')
          (fun h => hpunct z hz' hzne (Or.inl h)) (hψm hz').2.2.1 (hsrc z hz')
        exact (this.comp z (differentiableAt_id.add_const (x₀ : ℂ))).differentiableWithinAt)
      (by simp [hf, hψ0, (hc.eq_puncture_iff q).2 hq, hctr])
      (fun z hz hz0 h => hnpunct z hz hz0
        (H.endChart.injOn (hsrc z hz) hsrc₀ (h.trans hctr.symm)))
      (hθc.comp (hψc.mono sdiff_subset) fun z hz => ⟨(hψm hz.1).1.1, hne z hz.1 hz.2⟩)
      (fun z hz hz0 => (hnear z hz hz0).2)
      (finite_range _)
      (fun z hz him hz0 => by
        have hzD : z ∈ D := ⟨hz, show (0 : ℝ) ≤ z.im from him.ge⟩
        obtain ⟨hs, hpol, hI⟩ := hnear z hzD hz0
        have hmem : u (ψ z) ∈ H.alphaSet ∪ H.betaSet :=
          (hc.boundary _ ⟨(hψb z hzD).2 him, hpunct z hzD hz0⟩).imp And.right And.right
        obtain ⟨p, hp⟩ := exists_angle_of_mem_curves hs (hnpunct z hzD hz0) hmem
        refine ⟨p, (eq_angle_of_exp_eq ⟨by linarith [hI.1, ha2.1], by linarith [hI.2, ha1.2]⟩
          (mul_left_cancel₀ ?_ (hpol.symm.trans hp))).symm⟩
        simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
        exact fun h => hnpunct z hzD hz0 (H.endChart.injOn hs hsrc₀ (h.trans hctr.symm)))
      hab
      (fun δ hδ d hd => by
        obtain ⟨p, ⟨⟨⟨⟨z, hz, rfl⟩, -⟩, hpb⟩, hpq⟩, hθp⟩ := hθends
          (ψ '' (Metric.ball 0 (min δ r) ∩ {z | 0 ≤ z.im}))
          (hψn _ (lt_min hδ hr) (min_le_right _ _))
          (if d = H.angle c.2 then c.2 else c.1) (by split_ifs <;> simp)
        have hzD : z ∈ D := ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
        refine ⟨z, Metric.ball_subset_ball (min_le_left _ _) hz.1, (hψb z hzD).1 hpb,
          fun h => hpq (by simp [h, ← hψ0, hψdef]), ?_⟩
        simp only [hθ', hψdef] at hθp ⊢
        rw [hθp]
        rcases hd with rfl | rfl
        · rw [if_pos rfl]
        · rw [if_neg hab.ne'])
  refine ⟨ψ '' (Metric.ball 0 ρ ∩ {z | 0 ≤ z.im}), hψn ρ hρ hρr, ?_, min ε 1,
    lt_min hε one_pos, fun s hs t ht => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hψm ⟨Metric.ball_subset_ball hρr hz.1, hz.2⟩).1.2
  obtain ⟨hs0, hsε⟩ := hs
  have htar : (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ H.endChart.target := by
    rw [htgt]
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hs0, (lt_min_iff.1 hsε).2]
  rw [← hcount s ⟨hs0, (lt_min_iff.1 hsε).1⟩ t ⟨by linarith [ha1.2, ht.1],
    by linarith [ha2.1, ht.2]⟩,
    ← (hψi.mono fun z (hz : z ∈ {z ∈ Metric.ball (0 : ℂ) ρ | 0 ≤ z.im ∧
        f z = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)}) =>
      (⟨Metric.ball_subset_ball hρr hz.1, hz.2.1⟩ : z ∈ D)).encard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hp⟩
    refine ⟨z, ⟨hz.1, hz.2, ?_⟩, rfl⟩
    simp only [hf, hp, H.endChart.right_inv htar]
  · rintro ⟨z, ⟨hz, him, hzf⟩, rfl⟩
    refine ⟨⟨z, ⟨hz, him⟩, rfl⟩, ?_⟩
    rw [← hzf]
    exact (H.endChart.left_inv (hsrc z ⟨Metric.ball_subset_ball hρr hz, him⟩)).symm

/-- **The preimages of points near the puncture.** -/
theorem exists_ncard_preimage_near (hc : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    ∃ ε > (0 : ℝ), ∀ s ∈ Ioo 0 ε, ∀ t ∈ Ioc (-(2 * π)) 0,
      (u ⁻¹' {H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))}).ncard =
        chordCount H.toAnalyticBorderedDiagram ρs t := by
  classical
  have := hc.source.1
  have := hc.source.2
  obtain ⟨hsrc₀, hctr, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨hfin, -⟩ := hc.punctures
  have hEfin : E.Finite := hfin.subset subset_union_right
  obtain ⟨τ, lab, -, hlab, hlab'⟩ := hc.chords
  obtain ⟨O, hO, hOd⟩ := hEfin.t2_separation
  have hloc := fun q : E => exists_encard_preimage_nhds hc hV hJ q.2 (hlab' q).2
    ((hO q.1).2.mem_nhds (hO q.1).1)
  choose N hN hNsub εq hεq hcount using hloc
  have : Fintype E := hEfin.fintype
  set C : Set X := (⋃ q : E, interior (N q))ᶜ with hC
  have hCc : IsCompact C := (isOpen_iUnion fun q => isOpen_interior).isClosed_compl.isCompact
  have hCp : H.puncture ∉ u '' C := by
    rintro ⟨r, hr, hur⟩
    exact hr (mem_iUnion.2 ⟨⟨r, (hc.eq_puncture_iff r).1 hur⟩,
      mem_interior_iff_mem_nhds.2 (hN ⟨r, (hc.eq_puncture_iff r).1 hur⟩)⟩)
  have hsymm : ContinuousAt H.endChart.symm 0 :=
    H.endChart.symm.continuousAt (by simp [htgt])
  have h0 : H.endChart.symm 0 = H.puncture := by rw [← hctr, H.endChart.left_inv hsrc₀]
  obtain ⟨ε₀, hε₀, hε₀s⟩ : ∃ ε₀ > (0 : ℝ), ∀ w ∈ Metric.ball (0 : ℂ) ε₀,
      H.endChart.symm w ∉ u '' C := by
    refine Metric.eventually_nhds_iff_ball.1 (hsymm.eventually_mem (s := (u '' C)ᶜ) ?_)
    rw [h0]
    exact (hCc.image hc.continuous.1).isClosed.isOpen_compl.mem_nhds hCp
  obtain ⟨ε₁, hε₁, hε₁s⟩ : ∃ ε₁ > (0 : ℝ), ∀ q, ε₁ ≤ εq q := by
    rcases isEmpty_or_nonempty E with h | h
    · exact ⟨1, one_pos, fun q => h.elim q⟩
    · obtain ⟨q₀, -, hq₀⟩ := Finset.exists_min_image Finset.univ εq Finset.univ_nonempty
      exact ⟨εq q₀, hεq q₀, fun q => hq₀ q (Finset.mem_univ q)⟩
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun s hs t ht => ?_⟩
  set w : ℂ := (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) with hw
  have hwb : w ∈ Metric.ball (0 : ℂ) ε₀ := by
    simp [hw, Complex.norm_exp_ofReal_mul_I, abs_of_pos hs.1, (lt_min_iff.1 hs.2).1]
  set S : Finset (Fin ρs.length × (Fin (4 * k) × Fin (4 * k))) :=
    Finset.univ.filter fun l => l.2 ∈ ρs[(l.1 : ℕ)] ∧
      H.angle l.2.2 ≤ t ∧ t ≤ H.angle l.2.1 with hS
  have hsum : S.card = chordCount H.toAnalyticBorderedDiagram ρs t := by
    rw [chordCount, ← List.ofFn_getElem_eq_map, List.sum_ofFn, hS,
      Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext l
    simp
  have hone : ∀ q : E, ({r ∈ N q | u r = H.endChart.symm w}.encard =
      if t ∈ Icc (H.angle (lab q).2.2) (H.angle (lab q).2.1) then 1 else 0) := fun q =>
    hcount q s ⟨hs.1, (lt_min_iff.1 hs.2).2.trans_le (hε₁s q)⟩ t ht
  have hA : (Finset.univ.filter fun q : E =>
      t ∈ Icc (H.angle (lab q).2.2) (H.angle (lab q).2.1)).card = S.card := by
    refine Finset.card_bij (fun q _ => lab q) (fun q hq => ?_)
      (fun a _ b _ h => hlab.injOn (mem_univ a) (mem_univ b) h) fun l hl => ?_
    · simpa [hS] using And.intro (hlab.mapsTo (mem_univ q)) (Finset.mem_filter.1 hq).2
    · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨q, -, rfl⟩ := hlab.surjOn hl.1
      exact ⟨q, by simpa using hl.2, rfl⟩
  rw [← hsum, ← hA, ← Set.ncard_coe_finset]
  have hpre : ∀ r ∈ u ⁻¹' {H.endChart.symm w}, ∃ q : E, r ∈ N q := fun r hr => by
    have : r ∉ C := fun h => hε₀s w hwb ⟨r, h, hr⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 (not_not.1 this)
    exact ⟨q, interior_subset hq⟩
  choose g hg using hpre
  refine Set.ncard_congr g (fun r hr => ?_) (fun a b ha hb h => ?_) fun q hq => ?_
  · rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot
    have := hone (g r hr)
    rw [if_neg hnot, encard_eq_zero] at this
    exact (this.le ⟨hg r hr, hr⟩ : r ∈ (∅ : Set X)).elim
  · have h1 := hone (g a ha)
    have hle : {r ∈ N (g a ha) | u r = H.endChart.symm w}.encard ≤ 1 := by
      rw [h1]
      split_ifs <;> simp
    exact encard_le_one_iff.1 hle a b ⟨hg a ha, ha⟩ ⟨h ▸ hg b hb, hb⟩
  · have h1 := hone q
    rw [if_pos (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2, encard_eq_one] at h1
    obtain ⟨r, hr⟩ := h1
    have hr' : r ∈ {r ∈ N q | u r = H.endChart.symm w} := hr ▸ rfl
    refine ⟨r, hr'.2, Subtype.ext ?_⟩
    by_contra hne
    exact disjoint_left.1 (hOd (g r hr'.2).2 q.2 hne) (hNsub _ (hg r hr'.2)) (hNsub _ hr'.1)

end BorderedFloer.Isotopy.EastInfinity
