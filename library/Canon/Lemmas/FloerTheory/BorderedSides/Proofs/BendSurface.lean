/-
The surface of a bend of a placed side as the target of a cross map.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.LevelDisc
import Canon.Lemmas.BorderedFloer.Gluing.ArcBody
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendAdmissible
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendDiagram
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendIdentified
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SideFrames
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SideFunction
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo

/-!
# The surface of a bend of a placed side

The frontier of a bend of a placed side, made in the region of the basepoint, is a regular level
of a function.  As such it is a Riemann surface in which five eighths of the chart at the puncture
of the diagram give a holomorphic disc.  It is embedded, cooriented, and the target of a cross map
of the diagram with half the chart.

## Main results

* `FloerTheory.BorderedSides.IsPlaced.exists_bendSurface`: the surface and the cross map.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Canon Canon.BirthModel Bridge.Stable BorderedFloer Sutured
  Sutured.EndFlow FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {ι : P → Y} {U V : Set P} {e : H.Surface → P}
  {ψ : OpenPartialHomeomorph P Space}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ P] in
/-- The frontier of a bend of a placed side is compact. -/
theorem IsPlaced.isCompact_frontier_bend (h : IsPlaced H o φ ι U e)
    (hball : closedBall 0 128 ⊆ ψ.target)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0))
    (hout : ∀ y ∉ ψ.source, (y ∈ V ↔ y ∈ U)) : IsCompact (frontier V) := by
  have h46 : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  refine ((h.range_eq ▸ isCompact_range h.isEmbedding.continuous :
    IsCompact (frontier U)).union ((isCompact_closedBall _ _).image_of_continuousOn
      (ψ.continuousOn_symm.mono h46))).of_isClosed_subset isClosed_frontier fun y hy => ?_
  by_cases hyC : y ∈ ψ.symm '' closedBall 0 46
  · exact Or.inr hyC
  · exact Or.inl ((mem_frontier_iff_out hball hin hout fun hys => lt_of_not_ge fun hle =>
      hyC ⟨ψ y, mem_closedBall_zero_iff.2 hle, ψ.left_inv hys⟩).1 hy)

variable [CompactSpace Y]

/-- **The surface of a bend of a placed side**, embedded and cooriented, with a cross map of the
diagram with half the chart, fixed far out in the chart of the bend and outside it. -/
theorem IsPlaced.exists_bendSurface (hι : IsInteriorModel (n := 3) ι)
    (h : IsPlaced H o φ ι U e) (hU : IsLocallyFlat U)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P) (hball : closedBall 0 128 ⊆ ψ.target)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0))
    (hout : ∀ y ∉ ψ.source, (y ∈ V ↔ y ∈ U))
    (hW : ∀ x, e x ∈ ψ.source → x ∈ (BorderedSides.shrunk H).baseRegion ∧
      x ∉ H.endChart.symm '' closedBall 0 (5 / 8)) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : CompactSpace S) (e' : S → P) (f : OpenPartialHomeomorph H.Surface S) (q : H.Surface)
      (a b : Circle → S) (hf : IsCrossMap (BorderedSides.shrunk H) f q a b),
      Topology.IsEmbedding e' ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e' ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e' x)) ∧ range e' = frontier V ∧
      hf.stabilised.IsCooriented o (ι ∘ e') (ι '' Vᶜ) ∧ e q = ψ.symm 0 ∧
      (∀ u, e' (a u) = ψ.symm (BendLevel.ovalLoop 1 1 u)) ∧
      (∀ u, e' (b u) = ψ.symm (BendLevel.ovalLoop (-1) 2 u)) ∧
      ∀ x, (e x ∈ ψ.source → 71 ≤ ‖ψ (e x)‖) → x ∈ f.source ∧ e' (f x) = e x := by
  have hK := h.isCompact_frontier_bend hball hin hout
  obtain ⟨ρ, w, hρ, hw, hρV, hρpos⟩ :=
    exists_sideFunction hι (hU.of_isBend ⟨ψ, hψ, hball, hin, hout⟩) hK
  have hι' := hι.isOpenEmbedding
  obtain ⟨hp, hp0, htgt, hd, hd'⟩ := H.endChart_spec
  -- five eighths of the chart
  set g : ℂ → H.Surface := fun u => H.endChart.symm (((5 / 8 : ℝ) : ℂ) * u) with hg
  set Ψ : ℂ → Y := fun u => ι (e (g u)) with hΨ
  have hball' : ∀ u ∈ ball (0 : ℂ) 1, ((5 / 8 : ℝ) : ℂ) * u ∈ ball (0 : ℂ) (5 / 8) :=
    fun u hu => by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      exact mul_lt_of_lt_one_right (by norm_num) (mem_ball_zero_iff.1 hu)
  have ht : ∀ u ∈ ball (0 : ℂ) 1, ((5 / 8 : ℝ) : ℂ) * u ∈ H.endChart.target := fun u hu =>
    htgt ▸ ball_subset_ball (by norm_num) (hball' u hu)
  set D : Set H.Surface := H.endChart.symm '' ball 0 (5 / 8)
  have hgD : ∀ u ∈ ball (0 : ℂ) 1, g u ∈ D := fun u hu => mem_image_of_mem _ (hball' u hu)
  have hDo : IsOpen D := H.endChart.isOpen_image_symm_of_subset_target isOpen_ball
    (htgt ▸ ball_subset_ball (by norm_num))
  have hDout : ∀ x ∈ D, e x ∉ ψ.source := fun x hx hs =>
    (hW x hs).2 (image_mono ball_subset_closedBall hx)
  have hDzero : ∀ x ∈ D, ρ (ι (e x)) = 0 := fun x hx => (hρV _).2.1
    ((mem_frontier_iff_out hball hin hout fun hs => absurd hs (hDout x hx)).2
      (h.range_eq ▸ mem_range_self x))
  have hDpos : ∀ x ∈ D, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ρ (ι (e x)) (w (ι (e x)))) :=
    fun x hx => hρpos _ (hι.mem_interior _) (hDzero x hx)
  have hge : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (ι ∘ e) := hι.contMDiff.comp h.contMDiff
  have hgs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (ball 0 1) :=
    (BorderedFloer.Gluing.contMDiffOn_endChart (H := H)).2.comp
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn ht
  have hgdet : ∀ u ∈ ball (0 : ℂ) 1, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g u : ℂ →L[ℝ] ℂ).det := by
    intro u hu
    have hm : H.endChart.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := ⟨hd, hd'⟩
    have hl : HasFDerivAt (fun v : ℂ => ((5 / 8 : ℝ) : ℂ) * v)
        (((5 / 8 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) u :=
      (hasFDerivAt_id u).const_mul _
    refine BP.det_mfderiv_comp_pos (g := H.endChart.symm)
      (f := fun v : ℂ => ((5 / 8 : ℝ) : ℂ) * v)
      (hl.restrictScalars ℝ).differentiableAt.mdifferentiableAt
      (((BorderedFloer.Gluing.contMDiffOn_endChart (H := H)).2.contMDiffAt
        (H.endChart.open_target.mem_nhds (ht u hu))).mdifferentiableAt (by simp))
      (BP.det_mfderiv_pos_of_complex hl.differentiableAt.mdifferentiableAt ?_)
      (BP.det_mfderiv_pos_of_complex (hm.mdifferentiableAt_symm (ht u hu))
        (hm.symm.mfderiv_injective (ht u hu)))
    rw [mfderiv_eq_fderiv, hl.fderiv]
    exact fun (x y : ℂ) hxy => mul_left_cancel₀ (a := ((5 / 8 : ℝ) : ℂ))
      (Complex.ofReal_ne_zero.2 (by norm_num)) hxy
  have hΨs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ Ψ (ball 0 1) := hge.comp_contMDiffOn hgs
  have hdΨ : ∀ u ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ e) (g u)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g u) :=
    fun u hu => mfderiv_comp u (hge.mdifferentiableAt (by simp))
      ((hgs.contMDiffAt (isOpen_ball.mem_nhds hu)).mdifferentiableAt (by simp))
  have hΨzero : ∀ u ∈ ball (0 : ℂ) 1, ρ (Ψ u) = 0 := fun u hu => hDzero _ (hgD u hu)
  -- its frames
  have hnear : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → IsPositiveFrame o (Ψ u) ![w (Ψ u),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u Complex.I] := by
    intro u hu hu0
    have hne : g u ≠ H.puncture := fun he => by
      have h1 := congrArg H.endChart he
      rw [hg, H.endChart.right_inv (ht u hu), hp0, mul_eq_zero] at h1
      exact hu0 (h1.resolve_left (Complex.ofReal_ne_zero.2 (by norm_num)))
    have hside : ∀ᶠ p in 𝓝[ι '' Uᶜ] (ι (e (g u))), 0 ≤ ρ p := by
      have h46 : closedBall (0 : Space) 46 ⊆ ψ.target :=
        (closedBall_subset_closedBall (by norm_num)).trans hball
      have hC : IsClosed (ψ.symm '' closedBall (0 : Space) 46) :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          (ψ.continuousOn_symm.mono h46)).isClosed
      have hN : ι '' (ψ.symm '' closedBall (0 : Space) 46)ᶜ ∈ 𝓝 (ι (e (g u))) :=
        (hι'.isOpenMap _ hC.isOpen_compl).mem_nhds
          (mem_image_of_mem ι fun ⟨p, hpb, hpe⟩ =>
            hDout _ (hgD u hu) (hpe ▸ ψ.map_target (h46 hpb)))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN]
      rintro _ ⟨y, hyU, rfl⟩ ⟨y', hy', hyy⟩
      obtain rfl := hι'.injective hyy
      refine not_lt.1 fun hlt => hyU ((mem_iff_of_notMem_core hin hout fun hys =>
        le_of_not_gt fun hle => hy' ?_).1 ((hρV y').1.2 hlt))
      exact ⟨ψ y', mem_closedBall_zero_iff.2 hle.le, ψ.left_inv hys⟩
    have hfr := isPositiveFrame_of_isCooriented (w := w) h.oriented hρ hne
      (hge.mdifferentiableAt (by simp))
      (eventually_of_mem (hDo.mem_nhds (hgD u hu)) hDzero) hside (hDpos _ (hgD u hu))
    rw [hdΨ u hu]
    exact (isPositiveFrame_map_iff hfr _).2 (hgdet u hu)
  have hframes : ∀ u ∈ ball (0 : ℂ) 1, IsPositiveFrame o (Ψ u) ![w (Ψ u),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u Complex.I] := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · refine isPositiveFrame_of_punctured isOpen_ball hu hΨs hw hρ
        (eventually_of_mem (isOpen_ball.mem_nhds hu) hΨzero) (hDpos _ (hgD _ hu)) ?_ ?_
      · rw [hdΨ 0 hu]
        refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ e) (g 0)) ?_
          ((fun (L : ℂ →L[ℝ] ℂ) (hL : L.det ≠ 0) =>
            (L.toContinuousLinearEquivOfDetNeZero hL).injective) _ (hgdet 0 hu).ne')
        rw [mfderiv_comp (g 0) (hι.contMDiff.mdifferentiableAt (by simp))
          (h.contMDiff.mdifferentiableAt (by simp))]
        exact (hι.injective_mfderiv _).comp (h.injective_mfderiv _)
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hu)] with v hv hvb
        exact hnear v hvb hv
    · exact hnear u hu hu0
  have hΨi : InjOn Ψ (ball 0 1) := fun u hu v hv huv =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num : (5 / 8 : ℝ) ≠ 0))
      (H.endChart.symm.injOn (ht u hu) (ht v hv) (h.isEmbedding.injective (hι'.injective huv)))
  obtain ⟨cs, hR, hvs, hvi, hvf, -, e₀, he₀t, he₀Ψ, he₀d, he₀d'⟩ := exists_levelSurface_disc
    (o := o) hρ hw hρpos hΨs (fun u hu => ⟨hι.mem_interior _, hΨzero u hu⟩) hΨi hframes
    (show (4 / 5 : ℝ) < 1 by norm_num)
  -- the level as a surface of the interior
  let S : Type := {p : Y | p ∈ (𝓡∂ 3).interior Y ∧ ρ p = 0}
  let tS : TopologicalSpace S := inferInstanceAs
    (TopologicalSpace {p : Y | p ∈ (𝓡∂ 3).interior Y ∧ ρ p = 0})
  let cS : ChartedSpace ℂ S := cs
  have hRS : RiemannSurface S := hR
  have hlevel : {p : Y | p ∈ (𝓡∂ 3).interior Y ∧ ρ p = 0} = ι '' frontier V := by
    ext p
    refine ⟨fun ⟨hpi, hp'⟩ => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := hι.range_eq ▸ hpi
      exact mem_image_of_mem ι ((hρV y).2.2 hp')
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hι.mem_interior y, (hρV y).2.1 hy⟩
  have hcS : CompactSpace S :=
    isCompact_iff_compactSpace.1 (hlevel ▸ hK.image hι'.continuous)
  have hto : ∀ z : S, ∃ y, ι y = (z : Y) := fun z => by
    obtain ⟨y, -, hy⟩ := hlevel.subset z.2
    exact ⟨y, hy⟩
  choose e' he' using hto
  have hιe' : ι ∘ e' = ((↑) : S → Y) := funext he'
  have hcont : Continuous e' :=
    hι'.isEmbedding.isInducing.continuous_iff.2 (hιe' ▸ continuous_subtype_val)
  have he's : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e' := fun z => by
    refine ((hι.isLocalDiffeomorph (e' z)).contMDiffAt_comp_iff_left (f := e')
      hcont.continuousAt).1 ?_
    rw [hιe']
    exact hvs z
  have he'i : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e' z) := fun z => by
    have hz := hvi z
    rw [show ((↑) : S → Y) = ι ∘ e' from hιe'.symm,
      mfderiv_comp z (hι.contMDiff.mdifferentiableAt (by simp))
        (he's.mdifferentiableAt (by simp))] at hz
    exact fun v v' hvv => hz (congrArg (mfderiv (𝓡 3) (𝓡∂ 3) ι (e' z)) hvv)
  have he'emb : Topology.IsEmbedding e' := .of_comp hcont hι'.continuous
    (hιe' ▸ Topology.IsEmbedding.subtypeVal)
  have he'r : range e' = frontier V := by
    refine hι'.injective.image_injective ?_
    rw [← range_comp, hιe', Subtype.range_coe]
    exact hlevel
  obtain ⟨q, f, a, b, hq, hfs, hft, hfsm, hfsm', hae, hbe, ha, hb, hinter, hcross, hfix⟩ :=
    exists_surfaceIdentification hψ hball hin hout h.isEmbedding h.contMDiff h.injective_mfderiv
      h.range_eq he'emb he's he'i he'r
  have hqs : e q ∈ ψ.source :=
    hq ▸ ψ.map_target (hball (mem_closedBall_self (by norm_num)))
  -- in the half chart the identification is the disc
  set c : OpenPartialHomeomorph H.Surface ℂ := H.shrunkChart half_mem_Ioc.1.ne'
  have hct : c.target = ball 0 1 := H.shrunkChart_target half_mem_Ioc
  have hcg : ∀ z : ℂ, c.symm z = g (((4 / 5 : ℝ) : ℂ) * z) := fun z => by
    refine (H.shrunkChart_symm_apply half_mem_Ioc.1.ne' z).trans (congrArg H.endChart.symm ?_)
    rw [← mul_assoc, ← Complex.ofReal_mul]
    norm_num
  have h45 : ∀ z ∈ ball (0 : ℂ) 1, ((4 / 5 : ℝ) : ℂ) * z ∈ e₀.target := fun z hz => by
    rw [he₀t, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    exact mul_lt_of_lt_one_right (by norm_num) (mem_ball_zero_iff.1 hz)
  have h45' : ∀ z ∈ ball (0 : ℂ) 1, ((4 / 5 : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz =>
    ball_subset_ball (by norm_num) (he₀t ▸ h45 z hz : _ ∈ ball (0 : ℂ) (4 / 5))
  have hcs : c.source ⊆ D := fun x hx => by
    rw [← c.left_inv hx, hcg]
    exact hgD _ (h45' _ (hct ▸ c.map_source hx))
  have hfixD : ∀ x ∈ D, x ∈ f.source ∧ e' (f x) = e x := fun x hx =>
    hfix x fun hs => absurd hs (hDout x hx)
  have hfc : ∀ z ∈ ball (0 : ℂ) 1, f (c.symm z) = e₀.symm (((4 / 5 : ℝ) : ℂ) * z) := fun z hz => by
    refine Subtype.ext ?_
    rw [he₀Ψ _ (h45 z hz), ← he', (hfixD _ (hcg z ▸ hgD _ (h45' z hz))).2, hcg]
  have hholo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f ∘ c.symm) c.target := by
    have hl : Differentiable ℂ fun z : ℂ => ((4 / 5 : ℝ) : ℂ) * z := differentiable_id.const_mul _
    rw [hct]
    exact (he₀d'.comp (hl.mdifferentiable.mdifferentiableOn (s := ball (0 : ℂ) 1)) h45).congr hfc
  have hholo' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c ∘ f.symm) (f '' c.source) := by
    have hl : Differentiable ℂ fun z : ℂ => ((5 / 4 : ℝ) : ℂ) * z := differentiable_id.const_mul _
    have hval : ∀ x ∈ c.source, f x ∈ e₀.source ∧ c x = ((5 / 4 : ℝ) : ℂ) * e₀ (f x) := by
      intro x hx
      have hz : c x ∈ ball (0 : ℂ) 1 := hct ▸ c.map_source hx
      have hfx : f x = e₀.symm (((4 / 5 : ℝ) : ℂ) * c x) := by rw [← hfc _ hz, c.left_inv hx]
      rw [hfx, e₀.right_inv (h45 _ hz), ← mul_assoc, ← Complex.ofReal_mul]
      exact ⟨e₀.map_target (h45 _ hz), by norm_num⟩
    refine ((hl.mdifferentiable.comp_mdifferentiableOn he₀d).mono ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hval x hx).1
    · rintro _ ⟨x, hx, rfl⟩
      show c (f.symm (f x)) = _
      rw [f.left_inv (hfixD x (hcs hx)).1]
      exact (hval x hx).2
  -- it keeps the orientation at the puncture, so everywhere
  obtain ⟨hcp, hcd, hcd'⟩ : H.puncture ∈ c.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) c c.source ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) c.symm c.target :=
    ⟨(BorderedSides.shrunk H).endChart_spec.1, (BorderedSides.shrunk H).endChart_spec.2.2.2.1,
      (BorderedSides.shrunk H).endChart_spec.2.2.2.2⟩
  have hor : IsOrientationPreservingOn f f.source := by
    have hfp : H.puncture ∈ f.source := (hfixD _ (hcs hcp)).1
    have hconn : IsPreconnected f.source := by
      rw [hfs, compl_eq_univ_sdiff]
      exact MOV.isPreconnected_sdiff_singleton isOpen_univ isPreconnected_univ q
    refine MOV.isOrientationPreservingOn_of_isPreconnected f hfsm hfsm' hconn hfp ?_
    set χ := f.symm.trans c
    have hχ : χ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := ⟨hholo'.mono fun y hy =>
      ⟨_, hy.2, f.right_inv hy.1⟩, hholo.mono inter_subset_left⟩
    have hcm : c.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := ⟨hcd, hcd'⟩
    have hct' : c H.puncture ∈ χ.target := by
      refine ⟨c.map_source hcp, ?_⟩
      show c.symm (c H.puncture) ∈ f.source
      rwa [c.left_inv hcp]
    have hev : (f : H.Surface → S) =ᶠ[𝓝 H.puncture] χ.symm ∘ c :=
      eventually_of_mem (c.open_source.mem_nhds hcp) fun x hx =>
        (congrArg f (c.left_inv hx)).symm
    rw [hev.mfderiv_eq]
    exact BP.det_mfderiv_comp_pos
      ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn c.open_source
        hcd).contMDiffAt (c.open_source.mem_nhds hcp) |>.mdifferentiableAt (by simp))
      ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn χ.open_target
        hχ.2).contMDiffAt (χ.open_target.mem_nhds hct') |>.mdifferentiableAt (by simp))
      (BP.det_mfderiv_pos_of_complex (hcm.mdifferentiableAt hcp) (hcm.mfderiv_injective hcp))
      (BP.det_mfderiv_pos_of_complex (hχ.mdifferentiableAt_symm hct')
        (hχ.symm.mfderiv_injective hct'))
  have hf : IsCrossMap (BorderedSides.shrunk H) f q a b :=
    ⟨(hW q hqs).1, fun hqc => hDout q (hcs hqc) hqs, hfs, hft, hfsm, hfsm', hor, hae, hbe,
      ⟨_, hinter⟩, hcross, hholo, hholo'⟩
  refine ⟨S, tS, cS, hRS, hcS, e', f, q, a, b, hf, he'emb, he's, he'i, he'r, ?_, hq, ha, hb, hfix⟩
  refine isCooriented_of_isPositiveFrame (H := hf.stabilised) hι (f := ρ) (w := w)
    (fun y hy hyV => lt_asymm hy ((hρV y).1.1 hyV)) hρ (fun z => he' z ▸ z.2.2)
    (fun z => hρpos _ (hι.mem_interior _) (he' z ▸ z.2.2)) fun z => ?_
  show IsPositiveFrame o ((ι ∘ e') z) ![w ((ι ∘ e') z),
    mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ e') z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ e') z Complex.I]
  rw [hιe']
  exact hvf z

end FloerTheory.BorderedSides

end
