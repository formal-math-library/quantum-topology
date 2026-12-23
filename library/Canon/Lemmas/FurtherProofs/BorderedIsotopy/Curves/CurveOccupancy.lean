/-
The arcs of a twisted curve change at a puncture by the ends of its chords.
-/
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.CurveArcs
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.EastInfinity

/-!
# Occupied arcs along a twisted curve

Just below a puncture at east infinity a twisted curve meets the arc of the initial point of the
chord, just above it that of the final point.  As it meets `k` arcs off these heights, passing the
height of a set of chords frees the arcs of the initial points and occupies those of the final
points.

## Main results

* `BorderedFloer.Isotopy.CurveOccupancy.eventually_exists_near_sides`: the two sides of a
  puncture.
* `BorderedFloer.Isotopy.CurveOccupancy.exists_level_step`: passing one height.
* `BorderedFloer.Isotopy.CurveOccupancy.exists_heights`: the arcs met between the heights.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Isotopy.CurveOccupancy

open BorderedFloer.CurveOccupancy _root_.BorderedFloer.CurveArcs CurveArcs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [CompactSpace X] [BorderedRiemannSurface X]
  {J : H.StructureFamily} {V : Set H.Surface} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

omit [CompactSpace X] in
/-- **The two sides of a puncture.** Just above a puncture at east infinity with the chord `c` the
curve meets the arc of the final point of `c`, just below it that of the initial point, in any
given neighbourhood of the puncture. -/
theorem eventually_exists_near_sides (hc : H.IsCurve J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {q : X}
    (hq : q ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hch : H.HasChord u q c) {T : ℝ}
    (hT : v q = 1 + T * Complex.I) {M : Set X} (hM : M ∈ 𝓝 q) :
    (∀ᶠ t : ℝ in 𝓝[>] T, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + t * Complex.I ∧
        u p ∈ range (H.arc (Z.matching c.2))) ∧
      ∀ᶠ t : ℝ in 𝓝[<] T, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + t * Complex.I ∧
        u p ∈ range (H.arc (Z.matching c.1)) := by
  obtain ⟨hsrc₀, hctr, -, -, -⟩ := H.endChart_spec
  obtain ⟨hlt, U, hU, θ, hθc, hθ, hθends⟩ := hch
  have hVs : V ∩ H.endChart.source ∈ 𝓝 H.puncture :=
    inter_mem hV (H.endChart.open_source.mem_nhds hsrc₀)
  have hqb : q ∈ (𝓡∂ 2).boundary X := hc.punctures.2.1 (Or.inr hq)
  obtain ⟨r, hr, e, he, x₀, hψ⟩ := EastInfinity.exists_halfDisc hqb
    (inter_mem hU (inter_mem (EastInfinity.eventually_near_puncture
      (Isotopy.isSimpleCurve_of_isCurve hc) hVs hq) hM))
  set D := Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} with hD
  set ψ := fun z : ℂ => e.symm (ofComplex (z + x₀)) with hψdef
  obtain ⟨hψ0, htarget, hψc, hψm, hψi, hψb, hψn⟩ := hψ
  have h0D : (0 : ℂ) ∈ D := ⟨Metric.mem_ball_self hr, le_refl (0 : ℝ)⟩
  have hne : ∀ z ∈ D, z ≠ 0 → ψ z ≠ q := fun z hz hz0 h => hz0 (hψi hz h0D (h.trans hψ0.symm))
  have hsrc : ∀ z ∈ D, u (ψ z) ∈ H.endChart.source := fun z hz => (hψm hz).2.1.2.2
  have hpunct : ∀ z ∈ D, z ≠ 0 → ψ z ∉ Pm ∪ Pp ∪ E := fun z hz hz0 h =>
    hne z hz hz0 ((hψm hz).2.1.1 h)
  have hnpunct : ∀ z ∈ D, z ≠ 0 → u (ψ z) ≠ H.puncture := fun z hz hz0 h =>
    hpunct z hz hz0 (Or.inr ((hc.eq_puncture_iff _).1 h))
  have hπ := Real.pi_pos
  have ha1 := H.angle_spec.2 c.1
  have ha2 := H.angle_spec.2 c.2
  have hab : H.angle c.2 < H.angle c.1 := H.angle_spec.1 hlt
  set f := fun z => H.endChart (u (ψ z)) with hf
  have hnear := fun z hz hz0 => hθ (ψ z) ⟨(hψm (x := z) hz).1, hne z hz hz0⟩
  obtain ⟨ρ, φ, hρ, hρr, hφd, hφ0, hφ', hφs, hφf⟩ :=
    SectorPuncture.exists_sector_coordinate (f := f) (θ := fun z => θ (ψ z))
      (Φ := range H.angle) hr
      (H.endChart.continuousOn.comp (hc.continuous.1.comp_continuousOn hψc) hsrc)
      (fun z hz => by
        have hz' : z ∈ D := ⟨hz.1, show (0 : ℝ) ≤ z.im from le_of_lt hz.2⟩
        have hzne : z ≠ 0 := fun h => by simpa [h] using hz.2
        have hd := EastInfinity.differentiableAt_endChart_comp
          (Isotopy.isSimpleCurve_of_isCurve hc) hJ he
          (show 0 < (z + x₀).im by simpa using hz.2) (htarget z hz')
          (fun h => hpunct z hz' hzne (Or.inl h)) (hψm hz').2.1.2.1 (hsrc z hz')
        exact (hd.comp z (differentiableAt_id.add_const (x₀ : ℂ))).differentiableWithinAt)
      (by simp [hf, hψ0, (hc.eq_puncture_iff q).2 hq, hctr])
      (fun z hz hz0 h => hnpunct z hz hz0
        (H.endChart.injOn (hsrc z hz) hsrc₀ (h.trans hctr.symm)))
      (hθc.comp (hψc.mono sdiff_subset) fun z hz => ⟨(hψm hz.1).1, hne z hz.1 hz.2⟩)
      (fun z hz hz0 => (hnear z hz hz0).2)
      (finite_range _)
      (fun z hz him hz0 => by
        have hzD : z ∈ D := ⟨hz, show (0 : ℝ) ≤ z.im from him.ge⟩
        obtain ⟨hs, hpol, hI⟩ := hnear z hzD hz0
        have hmem : u (ψ z) ∈ H.alphaSet ∪ H.betaSet :=
          (hc.boundary _ ⟨(hψb z hzD).2 him, hpunct z hzD hz0⟩).imp And.right And.right
        obtain ⟨p, hp⟩ := EastInfinity.exists_angle_of_mem_curves hs (hnpunct z hzD hz0) hmem
        refine ⟨p, (EastInfinity.eq_angle_of_exp_eq ⟨by linarith [hI.1, ha2.1],
          by linarith [hI.2, ha1.2]⟩ (mul_left_cancel₀ ?_ (hpol.symm.trans hp))).symm⟩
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
        simp only [hψdef] at hθp ⊢
        rw [hθp]
        rcases hd with rfl | rfl
        · rw [if_pos rfl]
        · rw [if_neg hab.ne'])
  -- the coordinate increases along the real line
  have hφreal : ∀ z ∈ Metric.ball (0 : ℂ) ρ, z.im = 0 → (φ z).im = 0 := fun z hz him => by
    have h1 := congrArg Complex.im (hφs z hz)
    rw [Complex.conj_eq_iff_im.2 him, Complex.conj_im] at h1
    linarith
  have hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = φ 0 := fun hev => hφ' (by
    rw [EventuallyEq.deriv_eq (f := fun _ => φ 0) hev, deriv_const])
  obtain ⟨a, ha, hd⟩ := RealLineReflection.deriv_pos_of_mapsTo (F := φ) (x := 0)
    (by simpa using hφd.analyticAt (Metric.ball_mem_nhds 0 hρ)) (by simp [hφ0])
    (by
      simp only [Complex.ofReal_zero]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz hi
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [hφ0]
      · exact (hφf z hz hi hz0).2.1)
    (by simpa using hnc)
  simp only [Complex.ofReal_zero] at hd
  have hsign : ∀ᶠ s : ℝ in 𝓝[≠] 0, 0 < s * (φ s).re := by
    have h1 : HasDerivAt (fun s : ℝ => (φ s).re) a 0 := by
      simpa using HasDerivAt.real_of_complex (z := (0 : ℝ)) (e := φ) (e' := (a : ℂ))
        (by simpa using hd)
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 h1).eventually (lt_mem_nhds ha),
      self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
    simp only [slope, Complex.ofReal_zero, hφ0, Complex.zero_re, vsub_eq_sub, sub_zero,
      smul_eq_mul] at hs
    have := mul_pos hs (mul_self_pos.2 hs0)
    rwa [show s⁻¹ * (φ s).re * (s * s) = s * (φ s).re by field_simp] at this
  -- the height increases along the real line
  have hv := CurveProjection.isStripMap hc
  have hqP : q ∉ Pm ∪ Pp := fun h' => disjoint_left.1 hc.punctures.2.2.2 h' hq
  have hqe : q ∈ e.source := by
    rw [← hψ0]
    exact e.map_target (htarget 0 h0D)
  have hco : DiscBranchedCover.coord e q = x₀ := by
    have h1 := e.right_inv (htarget 0 h0D)
    rw [show e.symm (ofComplex (0 + x₀)) = q from hψ0] at h1
    rw [DiscBranchedCover.coord, h1, zero_add, toComplex_ofComplex (by simp)]
  obtain ⟨δ, hδ, hmono⟩ := hv.exists_strictMonoOn_boundary he hqe hqb hqP
  have hre : (v q).re = 1 := by simp [hT]
  set h := fun s : ℝ => (v (ψ s)).im with hh
  have hmono' : StrictMonoOn h (Ioo (-δ) δ) := by
    refine hmono.congr fun s _ => ?_
    simp only [hre, hh, hψdef, DiscBranchedCover.param, hco]
    ring_nf
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ s : ℝ, |s| < η → (s : ℂ) ∈ D ∧ (s : ℂ) ∈ Metric.ball (0 : ℂ) ρ ∧
      s ∈ Ioo (-δ) δ ∧ (s ≠ 0 → 0 < s * (φ s).re) := by
    obtain ⟨η₁, hη₁, h₁⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hsign)
    refine ⟨min η₁ (min δ ρ), by positivity, fun s hs => ?_⟩
    obtain ⟨hs1, hs2, hs3⟩ : |s| < η₁ ∧ |s| < δ ∧ |s| < ρ := by
      simpa [lt_min_iff] using hs
    have hsb : (s : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by simpa using hs3
    exact ⟨⟨Metric.ball_subset_ball hρr hsb, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩, hsb,
      ⟨by linarith [(abs_lt.1 hs2).1], (abs_lt.1 hs2).2⟩,
      fun h0 => h₁ (by simpa using hs1) h0⟩
  have h0η : h 0 = T := by simp [hh, hψ0, hT]
  -- the point of the boundary with a given coordinate
  have hpoint : ∀ s : ℝ, |s| < η → s ≠ 0 →
      ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + (h s) * Complex.I ∧
        u p ∈ range (H.arc (if 0 < s then Z.matching c.2 else Z.matching c.1)) := by
    intro s hs hs0
    obtain ⟨hsD, hsρ, -, hsgn⟩ := hη' s hs
    have hs0' : (s : ℂ) ≠ 0 := by simp [hs0]
    have hb : ψ s ∈ (𝓡∂ 2).boundary X := (hψb _ hsD).2 (by simp)
    have hnp := hpunct _ hsD hs0'
    have hrev : (v (ψ s)).re = 1 := by
      rcases hc.boundary _ ⟨hb, hnp⟩ with h1 | h1
      · exact h1.1
      · exfalso
        obtain ⟨p, hp⟩ := EastInfinity.exists_angle_of_mem_curves (hsrc _ hsD)
          (hnpunct _ hsD hs0') (.inr h1.2)
        obtain ⟨j, hj⟩ := mem_iUnion.1 h1.2
        exact disjoint_left.1 (H.circle_spec.1 j).2 hj (hsrc _ hsD)
    refine ⟨ψ s, (hψm hsD).2.2, hnp, Complex.ext (by simp [hrev]) (by simp [hh]), ?_⟩
    obtain ⟨hn0, hnim, hform⟩ := hφf _ hsρ (by simp) hs0'
    have hφim := hφreal _ hsρ (by simp)
    have hkey : ∀ d : Fin (4 * k), H.angle c.2 + (H.angle c.1 - H.angle c.2) / π *
        (SectorPuncture.upperLog (φ s)).im = H.angle d →
        u (ψ s) ∈ range (H.arc (Z.matching d)) := fun d hd' => by
      refine mem_arc_of_polar (hsrc _ hsD) ?_
      rw [show H.endChart (u (ψ s)) = f s from rfl, hform, Complex.norm_exp, Complex.ofReal_exp,
        ← Complex.exp_add, ← hd']
      congr 1
      apply Complex.ext <;> simp
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · rw [if_neg hneg.not_gt]
      refine hkey c.1 ?_
      rw [SectorPuncture.upperLog_im_of_neg hφim (by nlinarith [hsgn hs0])]
      field_simp
      ring
    · rw [if_pos hpos]
      refine hkey c.2 ?_
      rw [SectorPuncture.upperLog_im_of_pos hφim (by nlinarith [hsgn hs0]), mul_zero, add_zero]
  have hcont : ∀ s : ℝ, |s| < η → ContinuousAt h s := fun s hs => by
    obtain ⟨hsD, -, -, -⟩ := hη' s hs
    have hsP : ψ s ∉ Pm ∪ Pp := by
      rcases eq_or_ne (s : ℂ) 0 with h0 | h0
      · rw [h0, hψ0]
        exact hqP
      · exact fun h' => hpunct _ hsD h0 (.inl h')
    have h1 : ContinuousAt ψ (s : ℂ) := by
      have h2 : ContinuousAt (fun z : ℂ => ofComplex (z + x₀)) (s : ℂ) :=
        (continuous_ofComplex.comp (by fun_prop)).continuousAt
      exact (e.continuousAt_symm (htarget _ hsD)).comp_of_eq h2 rfl
    exact Complex.continuous_im.continuousAt.comp
      ((hc.continuous.2.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds hsP)).comp_of_eq
        (h1.comp Complex.continuous_ofReal.continuousAt) rfl)
  have hη2 : |η / 2| < η := by rw [abs_of_pos] <;> linarith
  constructor
  · have h1 : h 0 < h (η / 2) := hmono' (hη' 0 (by simpa using hη)).2.2.1
      (hη' _ hη2).2.2.1 (by linarith)
    rw [h0η] at h1
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo (f := h) (a := 0) (b := η / 2) (by linarith)
      (fun s hs => (hcont s (by rw [abs_of_nonneg hs.1]; linarith [hs.2])).continuousWithinAt)
      (by rwa [h0η])
    simpa [hs.1] using hpoint s (by rw [abs_of_pos hs.1]; linarith [hs.2]) hs.1.ne'
  · have h1 : h (-(η / 2)) < h 0 := hmono' (hη' _ (by rwa [abs_neg])).2.2.1
      (hη' 0 (by simpa using hη)).2.2.1 (by linarith)
    rw [h0η] at h1
    filter_upwards [Ioo_mem_nhdsLT h1] with t ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo (f := h) (a := -(η / 2)) (b := 0) (by linarith)
      (fun s hs => (hcont s (by rw [abs_of_nonpos hs.2]; linarith [hs.1])).continuousWithinAt)
      (by rwa [h0η])
    simpa [hs.2.not_gt] using hpoint s (by rw [abs_of_neg hs.2]; linarith [hs.1]) hs.2.ne

/-- The arcs on one side of the height `T`: those met over `T` and, one for each puncture there,
those met near it; they are different. -/
theorem eventually_arcsAt_eq (hc : H.IsCurve J x y ρs Pm Pp E u v) {T : ℝ}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {g : Fin (4 * k) × Fin (4 * k) → X}
    (hg : BijOn g ↑ρ {q | q ∈ E ∧ v q = 1 + T * Complex.I})
    {f : Fin (4 * k) × Fin (4 * k) → Fin (2 * k)} {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] T)
    (hf : ∀ c ∈ ρ, ∀ M ∈ 𝓝 (g c), ∀ᶠ t : ℝ in l, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (f c))) :
    (∀ᶠ t in l, arcsAt (Z := Z) H Pm Pp E u v t = arcsAt (Z := Z) H Pm Pp E u v T ∪ f '' ↑ρ) ∧
      Disjoint (arcsAt (Z := Z) H Pm Pp E u v T) (f '' ↑ρ) := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  set A := arcsAt (Z := Z) H Pm Pp E u v T
  choose pA hpA hvA huA using fun i : A => i.2
  let pt : A ⊕ ρ → X := Sum.elim pA fun c => g c
  let lab : A ⊕ ρ → Fin (2 * k) := Sum.elim Subtype.val fun c => f c
  have hgE : ∀ c : ρ, g c ∈ E := fun c => (hg.mapsTo c.2).1
  have hinj : Function.Injective pt := by
    refine Function.Injective.sumElim (fun a b hab => Subtype.ext ?_)
      (fun a b hab => Subtype.ext (hg.injOn a.2 b.2 hab))
      fun a c hac => hpA a (.inr (hac ▸ hgE c))
    by_contra hne
    exact hpA a (.inr ((hc.eq_puncture_iff _).1
      ((H.arc_spec.2 _ _ hne).subset ⟨huA a, hab ▸ huA b⟩)))
  obtain ⟨W, hW, hdisj⟩ := (finite_range pt).t2_separation
  have hnear : ∀ j, ∀ᶠ t : ℝ in l, ∃ p ∈ W (pt j), p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (lab j)) := by
    rintro (i | c)
    · exact (hl.trans nhdsWithin_le_nhds) (eventually_exists_near hc (hpA i) (hvA i) (huA i)
        ((hW _).2.mem_nhds (hW _).1))
    · exact hf c c.2 _ ((hW _).2.mem_nhds (hW _).1)
  have hfree : ∀ᶠ t : ℝ in l, ∀ q ∈ E, v q ≠ 1 + t * Complex.I := by
    refine hl ?_
    filter_upwards [(((hc.punctures.1.subset subset_union_right).image fun q => (v q).im).sdiff
      (t := {T})).isClosed.isOpen_compl.mem_nhds (x := T) (by simp) |> mem_nhdsWithin_of_mem_nhds,
      self_mem_nhdsWithin] with t ht htT q hq hvq
    exact ht ⟨⟨q, hq, by simp [hvq]⟩, htT⟩
  have hall : ∀ᶠ t : ℝ in l, Function.Injective lab ∧
      range lab ⊆ arcsAt (Z := Z) H Pm Pp E u v t ∧
        (arcsAt (Z := Z) H Pm Pp E u v t).ncard = k := by
    filter_upwards [eventually_all.2 hnear, hfree] with t ht htE
    choose p hpW hpP hvp hup using ht
    refine ⟨fun a b hab => hinj ?_, ?_, ncard_arcsAt_of_noPuncture hc htE⟩
    · by_contra hne
      exact disjoint_left.1 (hdisj (mem_range_self a) (mem_range_self b) hne) (hpW a)
        ((hc.monotone t).2.2 (lab a) ⟨hpP a, hvp a, hup a⟩ ⟨hpP b, hvp b, hab ▸ hup b⟩ ▸ hpW b)
    · rintro _ ⟨j, rfl⟩
      exact ⟨p j, hpP j, hvp j, hup j⟩
  have hlab : range lab = A ∪ f '' ↑ρ := by
    ext i
    simp [lab]
  have hk := ncard_arcsAt hc T
  rw [← hg.image_eq, hg.injOn.ncard_image, ncard_coe_finset] at hk
  constructor
  · filter_upwards [hall] with t ⟨hi, hsub, hcard⟩
    rw [← hlab, eq_comm]
    refine eq_of_subset_of_ncard_le hsub ?_ (toFinite _)
    rw [← image_univ, hi.injOn.ncard_image, ncard_univ, Nat.card_sum, Nat.card_coe_set_eq,
      Nat.card_eq_finsetCard, hcard, hk]
  · obtain ⟨t, hi, -⟩ := hall.exists
    rw [disjoint_left]
    rintro i hiA ⟨c, hcρ, rfl⟩
    exact Sum.inl_ne_inr (hi (a₁ := .inl ⟨f c, hiA⟩) (a₂ := .inr ⟨c, hcρ⟩) rfl)

/-- **Passing one height.** Above a height the curve meets the arcs it meets below, less those
of the initial points of the chords at the height, and those of their final points. -/
theorem exists_level_step (hc : H.IsCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {T : ℝ}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {g : Fin (4 * k) × Fin (4 * k) → X}
    (hg : BijOn g ↑ρ {q | q ∈ E ∧ v q = 1 + T * Complex.I})
    (hch : ∀ c ∈ ρ, H.HasChord u (g c) c) :
    ∃ B : Set (Fin (2 * k)), (∀ᶠ t in 𝓝[<] T, arcsAt (Z := Z) H Pm Pp E u v t = B) ∧
      ∀ᶠ t in 𝓝[>] T, arcsAt (Z := Z) H Pm Pp E u v t =
        (B \ (fun c => Z.matching c.1) '' (ρ : Set (Fin (4 * k) × Fin (4 * k)))) ∪
          (fun c => Z.matching c.2) '' (ρ : Set (Fin (4 * k) × Fin (4 * k))) := by
  have hside := fun c (hcρ : c ∈ ρ) M (hM : M ∈ 𝓝 (g c)) =>
    eventually_exists_near_sides hc hV hJ (hg.mapsTo hcρ).1 (hch c hcρ) (hg.mapsTo hcρ).2 hM
  obtain ⟨h₂, -⟩ := eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.2)
    (l := 𝓝[>] T) (nhdsWithin_mono _ fun t (ht : T < t) => ne_of_gt ht)
    fun c h M hM => (hside c h M hM).1
  obtain ⟨h₁, hd⟩ := eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.1)
    (l := 𝓝[<] T) (nhdsWithin_mono _ fun t (ht : t < T) => ne_of_lt ht)
    fun c h M hM => (hside c h M hM).2
  refine ⟨_, h₁, h₂.mono fun t ht => ?_⟩
  rw [ht, union_sdiff_right, hd.sdiff_eq_left]

/-- **The arcs along a curve.** The punctures lie at increasing heights with the sets of chords,
and between the heights the curve meets the arcs left after the sets below. -/
theorem exists_heights (hc : H.IsCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    ∃ τ : Fin ρs.length → ℝ, StrictMono τ ∧
      (∀ l : Fin ρs.length, ∃ g, BijOn g ↑ρs[(l : ℕ)] {q | q ∈ E ∧ v q = 1 + τ l * Complex.I} ∧
        ∀ c ∈ ρs[(l : ℕ)], H.HasChord u (g c) c) ∧
      ∀ m ≤ ρs.length, ∀ s : ℝ, (∀ l : Fin ρs.length, (l : ℕ) < m → τ l < s) →
        (∀ l : Fin ρs.length, m ≤ (l : ℕ) → s < τ l) → arcsAt (Z := Z) H Pm Pp E u v s =
          ↑(AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) (ρs.take m)) := by
  classical
  obtain ⟨τ, lab, hτ, hlab, hchord⟩ := hc.chords
  have hheight : ∀ q ∈ E, ∀ s : ℝ, v q = 1 + s * Complex.I → ∃ l, τ l = s := fun q hq s hs => by
    refine ⟨(lab ⟨q, hq⟩).1, ?_⟩
    have := congrArg Complex.im ((hchord ⟨q, hq⟩).1.symm.trans hs)
    simpa using this
  have hdef : ∀ c : Fin (4 * k) × Fin (4 * k), Nonempty X := fun c => by
    have hk : 0 < H.genus := by
      have := c.1.pos
      simp only [AnalyticBorderedDiagram.genus]
      omega
    exact ⟨((hc.monotone 0).1 ⟨0, hk⟩).choose⟩
  have hstep : ∀ l : Fin ρs.length, ∃ g, BijOn g ↑ρs[(l : ℕ)]
      {q | q ∈ E ∧ v q = 1 + τ l * Complex.I} ∧ ∀ c ∈ ρs[(l : ℕ)], H.HasChord u (g c) c := by
    intro l
    have hex : ∀ c ∈ ρs[(l : ℕ)], ∃ q : E, lab q = (l, c) := fun c hc' =>
      (hlab.surjOn (show (l, c) ∈ _ from hc')).imp fun q hq => hq.2
    refine ⟨fun c => if h : c ∈ ρs[(l : ℕ)] then (hex c h).choose.1
      else (hdef c).some,
      ⟨fun c hc' => ?_, fun c hc' d hd' hcd => ?_, fun q hq => ?_⟩, fun c hc' => ?_⟩
    · rw [Finset.mem_coe] at hc'
      simp only [dif_pos hc']
      refine ⟨(hex c hc').choose.2, ?_⟩
      rw [(hchord _).1, (hex c hc').choose_spec]
    · rw [Finset.mem_coe] at hc' hd'
      simp only [dif_pos hc', dif_pos hd'] at hcd
      have h1 := congrArg lab (Subtype.ext hcd)
      rw [(hex c hc').choose_spec, (hex d hd').choose_spec] at h1
      exact (Prod.ext_iff.1 h1).2
    · obtain ⟨hqE, hvq⟩ := hq
      have h1 : τ (lab ⟨q, hqE⟩).1 = τ l := by
        simpa using congrArg Complex.im ((hchord ⟨q, hqE⟩).1.symm.trans hvq)
      have h2 : (lab ⟨q, hqE⟩).2 ∈ ρs[(l : ℕ)] := by
        have h3 : (lab ⟨q, hqE⟩).2 ∈ ρs[((lab ⟨q, hqE⟩).1 : ℕ)] := hlab.mapsTo (mem_univ _)
        simpa only [hτ.injective h1] using h3
      refine ⟨_, h2, ?_⟩
      simp only [dif_pos h2]
      refine congrArg Subtype.val (hlab.injOn (mem_univ _) (mem_univ ⟨q, hqE⟩) ?_)
      rw [(hex _ h2).choose_spec]
      exact Prod.ext (hτ.injective h1).symm rfl
    · simp only [dif_pos hc']
      simpa only [(hex c hc').choose_spec] using (hchord (hex c hc').choose).2
  have hfree : ∀ {S : Set ℝ}, IsPreconnected S → (∀ l, τ l ∉ S) → ∀ {a b : ℝ}, a ∈ S → b ∈ S →
      arcsAt (Z := Z) H Pm Pp E u v a = arcsAt (Z := Z) H Pm Pp E u v b := fun hS hτS _ _ ha hb =>
    arcsAt_eq_of_noPuncture hc hS
      (fun q hq t ht hvq => by obtain ⟨l, rfl⟩ := hheight q hq t hvq; exact hτS l ht) ha hb
  have key : ∀ m ≤ ρs.length, ∀ s : ℝ, (∀ l : Fin ρs.length, (l : ℕ) < m → τ l < s) →
      (∀ l : Fin ρs.length, m ≤ (l : ℕ) → s < τ l) → arcsAt (Z := Z) H Pm Pp E u v s =
        ↑(AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) (ρs.take m)) := by
    intro m
    induction m with
    | zero =>
      intro _ s _ hs
      obtain ⟨a, ha, has⟩ := ((eventually_arcsAt_atBot hc).and (eventually_le_atBot s)).exists
      rw [hfree (S := Iic s) isPreconnected_Iic
        (fun l h => (hs l (Nat.zero_le _)).not_ge h) self_mem_Iic has, ha]
      rfl
    | succ m ih =>
      intro hm s hlo hhi
      set L : Fin ρs.length := ⟨m, hm⟩
      obtain ⟨g, hg, hch⟩ := hstep L
      obtain ⟨B, hB, hA⟩ := exists_level_step hc hV hJ hg hch
      have hbelow : ∀ᶠ t in 𝓝[<] τ L, ∀ l : Fin ρs.length, l < L → τ l < t :=
        eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hl =>
          mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hτ hl))
      obtain ⟨a, haB, hal, haT⟩ := (hB.and (hbelow.and self_mem_nhdsWithin)).exists
      have hBeq := ih (by omega) a (fun l hl => hal l hl) fun l hl =>
        lt_of_lt_of_le (haT : a < τ L) (hτ.monotone (show L ≤ l from hl))
      have hup : ∀ᶠ t in 𝓝[>] τ L, t < s :=
        (gt_mem_nhds (hlo L (Nat.lt_succ_self m))).filter_mono nhdsWithin_le_nhds
      obtain ⟨b, hbA, hbs, hTb⟩ := (hA.and (hup.and self_mem_nhdsWithin)).exists
      rw [← hfree (S := Icc b s) isPreconnected_Icc (fun l h => ?_) (left_mem_Icc.2 hbs.le)
        (right_mem_Icc.2 hbs.le), hbA, ← haB, hBeq, List.take_succ_eq_append_getElem hm,
        AnalyticBorderedDiagram.occupiedAfter, AnalyticBorderedDiagram.occupiedAfter,
        List.foldl_append]
      · simp [L]
      · rcases lt_or_ge (m : ℕ) l with hl | hl
        · exact (hhi l hl).not_ge h.2
        · exact ((hτ.monotone (show l ≤ L from hl)).trans_lt hTb).not_ge h.1
  exact ⟨τ, hτ, hstep, key⟩

end BorderedFloer.Isotopy.CurveOccupancy
