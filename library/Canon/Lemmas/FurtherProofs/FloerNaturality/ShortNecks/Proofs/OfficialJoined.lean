/-
Official connected sums are joined to short necks.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.MarkedSums
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ConcentricNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialPath
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialPositive
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlumbingPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveDatum
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusMarking

/-!
# Official connected sums and short necks

Let the discs of low index of the connected sums of a stabilisation datum with parameter at most `ε`
be cut out transversally.  For every small `l` the connected sum with parameter `ε` is marked by the
model of size `l`, and its path is joined to that of the connected sum with parameter `l / 48`,
which is a short neck.

## Main results

* `FurtherProofs.FloerNaturality.exists_isJoined_official`: the curve.
* `FurtherProofs.FloerNaturality.le_norm_centredLift_mem_nhds`: the set in which the torus has the
  given path is a neighbourhood of the crossing.
* `FurtherProofs.FloerNaturality.IsShortNeck.mono`: short necks for smaller sets.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The points far from the puncture are a neighbourhood of the crossing of the circles. -/
theorem le_norm_centredLift_mem_nhds : {y | 3 ≤ ‖centredLift y‖} ∈ 𝓝 (AngleTorus.mk 1 1) := by
  have hc : Continuous centredProj := AngleTorus.continuous_proj.comp (continuous_add_const _)
  have hn : AngleTorus.mk 1 1 ∉ centredProj '' closedBall 0 3 := by
    rintro ⟨v, hv, h⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1
      (show Circle.exp (v + (Real.pi + Real.pi * Complex.I)).re = 1 from congrArg Prod.fst h)
    have hm' : v.re + Real.pi = m * (2 * Real.pi) := by simpa using hm
    obtain ⟨h1, h2⟩ := abs_le.1 ((Complex.abs_re_le_norm v).trans (mem_closedBall_zero_iff.1 hv))
    have h3 : (0 : ℝ) < m ∧ (m : ℝ) < 1 :=
      ⟨by nlinarith [Real.pi_gt_three], by nlinarith [Real.pi_gt_three]⟩
    norm_cast at h3
    omega
  exact mem_of_superset (((isCompact_closedBall 0 3).image hc).isClosed.isOpen_compl.mem_nhds hn)
    fun y hy => not_lt.1 fun hlt => hy ⟨_, mem_closedBall_zero_iff.2 hlt.le,
      centredProj_centredLift y⟩

/-- A short neck for a set of the torus is one for its subsets. -/
theorem IsShortNeck.mono {D : PointedDiagram} {N : NeckPlace D}
    {c : BoundaryCoordinates D.Surface 1} {l b : ℝ} {hc : IsShrunkCoordinate c N.coord l}
    {A : AnalyticData D} {J : D.target.Path D.d} {U U' : Set AngleTorus} {K : ℝ≥0}
    {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {X : MarkedSurface (ModelSurface c)}
    {A' : AnalyticData (N.model hc)} {Q : (markedDiagram (N.model hc) X).target.Path (D.d + 1)}
    (h : IsShortNeck N hc A J U K b P X A' Q) (hU : U' ⊆ U) :
    IsShortNeck N hc A J U' K b P X A' Q where
  __ := h
  split s hs p hp := (h.split s hs p hp).imp fun _ hL =>
    ⟨hL.1, fun hp => hL.2.1 (image_mono (image_mono hU) hp), hL.2.2⟩

/-- The complex structure of a torus pulled back by a diffeomorphism that is a holomorphic chart
near the puncture. -/
theorem isTorusStructure_of_chart {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] {w : OpenPartialHomeomorph T ℂ} (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)
    (hball : closedBall 0 1 ⊆ w.target) {ψ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
    (hψ : ∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y : ℂ →L[ℝ] ℂ).det)
    (hψw : ∀ ζ ∈ closedBall (0 : ℂ) 1, ψ (centredProj ((3 : ℝ) * ζ)) = w.symm ζ) :
    IsTorusStructure (pulledStructure ψ) where
  isAlmostComplexPath := isAlmostComplexPath_pulledStructure ψ
  pos y _ hu := im_conj_mul_pulledStructure_pos ψ (hψ y) hu
  eq_I y hy u := by
    have hyπ : ‖centredLift y‖ < Real.pi := by linarith [Real.pi_gt_three]
    have hev : ψ =ᶠ[𝓝 y] w.symm ∘ (fun ζ : ℂ => ζ / 3) ∘ chartAt ℂ torusCenter := by
      filter_upwards [(continuousAt_centredLift hyπ).norm.eventually_lt_const
        (show ‖centredLift y‖ < 3 by linarith)] with y' hy'
      have h1 := hψw (centredLift y' / 3) (mem_closedBall_zero_iff.2 (by
        rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
        linarith))
      rwa [Complex.ofReal_ofNat, mul_div_cancel₀ _ three_ne_zero, centredProj_centredLift] at h1
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ y := by
      refine MDifferentiableAt.congr_of_eventuallyEq (MDifferentiableAt.comp (I' := 𝓘(ℂ)) y ?_
        (MDifferentiableAt.comp (I' := 𝓘(ℂ)) y ?_ (mdifferentiableAt_atlas
          (chart_mem_atlas ℂ torusCenter) (mem_chart_source_of_norm_lt hyπ)))) hev
      · refine ((contMDiffOn_symm_of_mem_maximalAtlas hw).contMDiffAt (w.open_target.mem_nhds
          (hball (mem_closedBall_zero_iff.2 ?_)))).mdifferentiableAt (by simp)
        show ‖centredLift y / 3‖ ≤ 1
        rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
        linarith
      · exact (differentiableAt_id.div_const 3).mdifferentiableAt
    refine MOV.injective_mfderiv ψ y ((mfderiv_pulledStructure ψ y u).trans ?_)
    exact (ModuliTransport.mfderiv_real_smul_I hd u).symm

variable {X : BasedThreeManifold} {n : AnalyticDiagram X.orientation} {hd : 0 < n.genus + 1 - 1}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {J : n.StructurePath}

/-- **Official connected sums are joined to short necks.**  Let the discs of low index of the
connected sums of `M` with parameter at most `ε` be cut out transversally, and let the disc of `N₁`
be concentric in that of `M`.  For every small `l` the connected sum with parameter `ε` is a surface
marked by the model of size `l`, with the old circles and the new ones, and its path is joined to a
short neck. -/
theorem exists_isJoined_official (M : StabilisationDatum n J)
    (N : NeckPlace (AnalyticBridge.pointed n hd))
    (hN : (N.coord.coord 0).source = M.chart.symm '' ball 0 1 ∧
      ∀ x ∈ (N.coord.coord 0).source, N.coord.coord 0 x = 4 * M.chart x)
    {N₁ : NeckPlace (AnalyticBridge.pointed n hd)} {r : ℝ}
    (hr : IsShrunkCoordinate N₁.coord N.coord r)
    {S : Set (AnalyticBridge.pointed n hd).Generator}
    (hS : ∀ x, x ∈ S ↔ ∃ y : n.spinGenerators s, y.1.1 = x.1) (ε : Ioo (0 : ℝ) (1 / 4))
    (hlow : ∀ ε' : Ioo (0 : ℝ) (1 / 4), ε' ≤ ε →
      HasRegularLowDiscs (M.lowerCurves ε') (M.upperCurves ε')
        {x' | ∃ x ∈ n.spinGenerators s, M.AppendsCrossing ε' id x.1 x'} (M.path ε'))
    {U : Set AngleTorus} (hU : ∀ y ∈ U, 3 ≤ ‖centredLift y‖) :
    ∃ (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) (K : ℝ≥0) (l₀ : ℝ), IsTorusStructure P ∧ 0 < l₀ ∧
      ∀ l < l₀, ∀ (c : BoundaryCoordinates n.Surface 1) (hc : IsShrunkCoordinate c N₁.coord l),
      ∃ (h : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.ConnectedSum ε)
        (ho : IsOrientationPreservingOn h univ)
        (p q : PositiveDatum (D := N₁.model hc) (N₁.generators hc S)),
        p.surface = ⟨M.ConnectedSum ε, h, ho⟩ ∧ HEq p.path (M.path ε) ∧
        (∀ x ∉ (N.coord.coord 0).source, h (oldMap c x) = M.oldPart ε x) ∧
        (h ∘ newMap c) '' range torusLower = M.newPart ε '' range M.lowerCircle ∧
        (h ∘ newMap c) '' range torusUpper = M.newPart ε '' range M.upperCircle ∧
        IsShortNeck N₁ hc (AnalyticBridge.data n hd) J U K l P q.surface q.data q.path ∧
        p.IsJoined q := by
  obtain ⟨ψ, hdet, hψl, hψu, hψw⟩ := exists_torus_diffeomorph M.isOfType
    M.isSmoothEmbedding_lowerCircle M.isSmoothEmbedding_upperCircle M.inter_eq M.positive
    M.torusChart_mem M.closedBall_subset_torusChart M.disjoint_torusDisc (r := 3) (by norm_num)
    Real.pi_gt_three
  have hVK : ∀ x : SymmetricProductSpace n.Surface (n.genus + 1 - 1),
      (∃ a ∈ points x, a ∈ M.chart.symm '' closedBall 0 1) → x ∈ n.nearDiagonal := fun x => by
    rintro ⟨a, ha, ha'⟩
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact M.mem_nearDiagonal p ⟨k, ha'⟩
  obtain ⟨K, hK⟩ := exists_isNeckData N₁ (AnalyticBridge.data n hd) fun x ⟨a, ha, ha'⟩ =>
    hVK x ⟨a, ha, image_mono ball_subset_closedBall (hN.1 ▸ ((hr.mem_source a).1 ha').1)⟩
  obtain ⟨K', -, hK'⟩ := exists_isNeckData_of_shrunk hr (AnalyticBridge.data n hd) K
  have hr0 := hr.pos
  have hr1 := hr.le_one
  refine ⟨pulledStructure ψ, K, min (min (1 / 64) r) (48 * ε),
    isTorusStructure_of_chart M.torusChart_mem M.closedBall_subset_torusChart hdet hψw,
    by have := ε.2.1; positivity, fun l hl c hc₁ => ?_⟩
  obtain ⟨hl, hlε⟩ := lt_min_iff.1 hl
  obtain ⟨hl, hlr⟩ := lt_min_iff.1 hl
  have hl0 := hc₁.pos
  have hl₁ : 64 * l ≤ 1 := by linarith
  have hl64 : 64 * (r * l) ≤ 1 := by nlinarith
  have hc := isShrunkCoordinate_trans hr hc₁
  obtain ⟨A', -, hV, hA₁⟩ := hK l c hc₁ hl₁
  have hA' : IsNeckData N hc (AnalyticBridge.data n hd) K' A' := hK' _ l c hc hc₁ hl₁ hlr.le A' hA₁
  have hJ : (AnalyticBridge.data n hd).IsPath J :=
    IsNearlySymmetricPathFor.congr (M.isNearlySymmetric_interp 1) fun s hs =>
      (M.interp_of_one_le 1 le_rfl s hs).symm
  obtain ⟨ε', h, h0, h1, hle, ho, hfam, hold, hnew, hold0⟩ := exists_markedSums M.isPlumbing
    M.closedBall_subset M.closedBall_subset_torusChart hc hN.1 hN.2 (fun y _ => hdet y) hψw
    (ε := ε) (by nlinarith)
  subst h1
  -- the circles and the paths
  have hcirc : ∀ t, ∀ {a : Circle → AngleTorus} {b : Circle → M.Torus},
      Disjoint (torusCoordinates.coord 0).source (range a) → ψ '' range a = range b →
        (h t ∘ newMap c) '' range a = M.newPart (ε' t) '' range b := fun t a b ha hab => by
    rw [← hab, image_image]
    refine image_congr fun y hy => (hnew t y ?_).2
    have := (mem_torusCoordinates_source y).not.1 (disjoint_right.1 ha hy)
    linarith
  have hlower := fun t => hcirc t disjoint_torusCoord_source.1 hψl
  have hupper := fun t => hcirc t disjoint_torusCoord_source.2 hψu
  have hold' : ∀ t, ∀ x ∉ (N.coord.coord 0).source, h t (oldMap c x) = M.oldPart (ε' t) x :=
    fun t x hx => hold t x (hN.1 ▸ hx)
  have hpath := fun t => isPath_official M N hN hc hψw (ho t) hl64 hA' hV (hold' t) (hnew t)
  have hpos := fun t => isPositivePath_of_hasRegularLowDiscs M N hS hc (hlow _ (hle t)) (ho t)
    (hold' t) (hlower t) (hupper t) (hpath t)
  -- the curve
  have hsmooth : DependsSmoothly (E := Fin (n.genus + 1 - 1 + 1) → ℂ)
      (E' := fun _ : ℝ × ℝ => Fin (n.genus + 1 - 1 + 1) → ℂ)
      (Y := fun p => SymmetricProductSpace (M.ConnectedSum (ε' p.1)) (n.genus + 1 - 1 + 1))
      (fun p => SymmetricProductSpace.map (h p.1)) (fun p => M.path (ε' p.1) p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) (repeatedTuples (ModelSurface c) (n.genus + 1 - 1 + 1))ᶜ := by
    have : CompactSpace n.Surface := (AnalyticBridge.pointed n hd).isOfType.compactSpace
    have : CompactSpace M.Torus := M.isOfType.compactSpace
    have hr : Real.sqrt (ε' 1) < 1 / 2 :=
      (Real.sqrt_lt' (by norm_num)).2 (by linarith [(ε' 1).2.2])
    exact dependsSmoothly_joinedPath hψw hVK M.closedBall_subset M.closedBall_subset_torusChart
      (fun t => (ε' t).2) (le_max_left (1 / 4) (Real.sqrt (ε' 1))) (max_lt (by norm_num) hr)
      (fun t => (Real.sqrt_le_sqrt (hle t)).trans (le_max_right _ _)) (fun t => M.isPlumbing _)
      (fun t => M.isJoinedPath _) M.isNearlySymmetric_interp M.interp_of_le_half
      (AnalyticBridge.data n hd).toNearlySymmetricData.isOpen_nearDiagonal hold
      (fun t y hy => (hnew t y hy).2) hfam (hpath 0).1
  have hcont : ∀ t₀, IsContinuousCurve A'.nearDiagonal (fun t => ⟨M.ConnectedSum (ε' (t₀ + t)),
      h (t₀ + t), ho (t₀ + t)⟩) fun t => M.path (ε' (t₀ + t)) := fun t₀ => by
    have hsh : ContDiff ℝ ∞ fun t : ℝ => t₀ + t := contDiff_const.add contDiff_id
    have hfam' : IsSurfaceFamily univ fun t => h (t₀ + t) :=
      isSurfaceFamily_of_dependsSmoothly (fun t _ p => ho (t₀ + t) p (mem_univ p))
        (hfam.dependsSmoothly.comp_param (φ := fun t => t₀ + t) hsh (mapsTo_univ univ _))
    exact isContinuousCurve_of_dependsSmoothly (S := ModelSurface c)
      A'.toNearlySymmetricData.isOpen_nearDiagonal A'.toNearlySymmetricData.diagonal_subset hfam'
      (fun t s hs x hx v => (hpath (t₀ + t)).2.1 s hs x (nearDiagonal_markedData _ A' ▸ hx) v)
      (hsmooth.comp_param (φ := fun p : ℝ × ℝ => (t₀ + p.1, p.2)) (T' := univ ×ˢ Icc (0 : ℝ) 1)
        ((hsh.comp contDiff_fst).prodMk contDiff_snd) fun p hp => ⟨mem_univ _, hp.2⟩)
  have hshort := (isShortNeck_official M N hN hc hψw (ho 0) hl64 hA' h0 hU
    (mfderiv_pulledStructure ψ) hold0 (hnew 0) (hpath 0)).of_shrunk hr hJ
      (fun s hs x ⟨a, ha, ha'⟩ => hJ.2.1 s hs x (hVK x ⟨a, ha, image_mono ball_subset_closedBall
        (hN.1 ▸ ha'.1)⟩)) hA₁ le_rfl hl₁
  have hstep := PositiveDatum.IsStep.curve (S := N.generators hc S)
    (fun t => ⟨M.ConnectedSum (ε' t), h t, ho t⟩) A' (fun t => M.path (ε' t)) hcont hpath 1 0
      fun t _ => hpos t
  exact ⟨h 1, ho 1, _, _, rfl, HEq.rfl, hold' 1, hlower 1, hupper 1, hshort, .single hstep⟩

end FurtherProofs.FloerNaturality

end
