/-
A graph in a bordism drawn in a given chart.
-/
import Canon.DGGPR.Proofs.Local.Redraw
import Canon.Homfly.GraphBasis.Proofs.Spanning.DrawnSubstitution
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.EndModel
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# A graph read in a chart

A graph in a bordism whose inner points are in the image of an open part of the open cube, which
reaches the marked points of both ends straight, is drawn there by a smooth map of space.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_chartReading`: the map of space.
-/

open BordismB CategoryTheory DGGPR DGGPR.Gluing DGGPR.Spanning Filter Manifold Metric
  MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set
open CGP (nearLevel mem_nearLevel_iff)
open SkeinStructure.GraphBasis (CarriesEnd figure_eq_image_innerFigure image_map innerFigure)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {V : Set (ℝ × ℝ × ℝ)}
  {χ : ℝ × ℝ × ℝ → W.carrier}

/-- **One chart in another**: where the chart of a graph takes values in the image of an embedding
of an open set of space, it is the embedding after a map of space that keeps the orientation. -/
theorem exists_chartLift (hV : IsOpen V)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ V) (hχi : InjOn χ V)
    (hχo : ∀ p ∈ V, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation χ p) (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty) :
    IsOpen (T.nhd ∩ openCube ∩ T.chart h ⁻¹' (χ '' V)) ∧
    ∃ L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContDiffOn ℝ ∞ L (T.nhd ∩ openCube ∩ T.chart h ⁻¹' (χ '' V)) ∧
      ∀ p ∈ T.nhd ∩ openCube ∩ T.chart h ⁻¹' (χ '' V),
        L p ∈ V ∧ χ (L p) = T.chart h p ∧
          0 < det3 (fderiv ℝ L p (1, 0, 0)) (fderiv ℝ L p (0, 1, 0))
            (fderiv ℝ L p (0, 0, 1)) := by
  set φ := T.chart h
  set O := T.nhd ∩ openCube ∩ φ ⁻¹' (χ '' V)
  have hloc : ∀ v ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ v := fun v hv =>
    (hχo v hv).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hV.mem_nhds hv) fun y hy => hχ.contMDiffAt (hV.mem_nhds hy))
  have hO : IsOpen O := ((T.contMDiffOn_chart h).continuousOn.mono
    inter_subset_left).isOpen_inter_preimage (T.isOpen_nhd.inter isOpen_openCube)
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hV hloc)
  set I := Function.invFunOn χ V
  refine ⟨hO, I ∘ φ, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, hv, e⟩ := hp.2
    have hI : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ I (φ p) :=
      e ▸ Manifold.isLocalDiffeomorphAt_invFunOn hV hχi hv (hloc v hv)
    exact (hI.contMDiffAt.comp p ((T.contMDiffOn_chart h).contMDiffAt
      (T.isOpen_nhd.mem_nhds hp.1.1))).contDiffAt.contDiffWithinAt
  · intro p hp
    obtain ⟨v, hv, e⟩ := hp.2
    have hIv : I (χ v) = v := hχi.leftInvOn_invFunOn hv
    have hLp : (I ∘ φ) p = v := by rw [Function.comp_apply, ← e, hIv]
    have hI : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ I (χ v) :=
      Manifold.isLocalDiffeomorphAt_invFunOn hV hχi hv (hloc v hv)
    refine ⟨hLp.symm ▸ hv, by rw [hLp, e], DGGPR.Spanning.det3_pos_of_preservesAt ?_⟩
    refine Manifold.Orientation.PreservesAt.comp (g := I) ?_ (T.preservesAt_chart h p hp.1.1)
      (e ▸ hI.mdifferentiableAt (by simp)) (T.mdifferentiableAt_chart h hp.1.1)
    rw [← e]
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := χ) (ψ := I) (w := v) (hχo v hv)
      ((Manifold.Orientation.preservesAt_id _ v).congr_of_eventuallyEq
        (eventually_of_mem (hV.mem_nhds hv) fun y hy => (hχi.leftInvOn_invFunOn hy).symm))
      (hI.mdifferentiableAt (by simp)) ((hloc v hv).mdifferentiableAt (by simp))

/-- **The reading.** A map of space draws a graph in a chart that reaches its marked points and
carries its ends to the given points of the faces. -/
theorem exists_chartReading (hV : IsOpen V) (hVc : V ⊆ openCube)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ V) (hχi : InjOn χ V)
    (hχo : ∀ p ∈ V, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation χ p) {A' B' : Boundary C}
    (hbot : ∀ b ∈ A'.pts, ∃ p ∈ S.marks, IsProductEnd W.inCollar V χ false b p)
    (hbot' : ∀ p ∈ S.marks, ∃ b ∈ A'.pts, IsProductEnd W.inCollar V χ false b p)
    (htop : ∀ b ∈ B'.pts, ∃ p ∈ S'.marks, IsProductEnd W.outCollar V χ true b p)
    (htop' : ∀ p ∈ S'.marks, ∃ b ∈ B'.pts, IsProductEnd W.outCollar V χ true b p)
    (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty)
    (hT : ∀ x ∈ T.diagram.support ∩ openCube, T.chart h x ∈ χ '' V) :
    ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Θ ∧ InjOn Θ T.diagram.support ∧
      (∀ x ∈ T.diagram.support, x ∈ openCube → Θ x ∈ V) ∧
      (∀ x ∈ T.diagram.support, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
        (fderiv ℝ Θ x (0, 0, 1))) ∧
      (∀ top, ∀ a ∈ (if top then T.top else T.bottom).pts,
        ∃ b ∈ (if top then B' else A').pts, CarriesEnd Θ top a b) ∧
      (∀ top, ∀ b ∈ (if top then B' else A').pts,
        ∃ a ∈ (if top then T.top else T.bottom).pts,
          Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top)) ∧
      T.figure = Figure.image (𝓡∂ (2 + 1)) χ ((innerFigure T.diagram.figure).map Θ) := by
  classical
  set D := T.diagram
  obtain ⟨hO, L, hL, hLs⟩ := exists_chartLift hV hχ hχi hχo T h
  set O := T.nhd ∩ openCube ∩ T.chart h ⁻¹' (χ '' V) with hOdef
  obtain ⟨ε₀, -, a₀, ha₀, ha₀i, ha₀s, hg₀, -⟩ := exists_bottomGerms T
  obtain ⟨ε₁, -, a₁, ha₁, ha₁i, ha₁s, hg₁, -⟩ := exists_topGerms T
  choose η hη hvert hplq hcov using fun top => D.exists_nearFace top
  have : Finite ↥S.marks := S.finite_marks.to_subtype
  have : Finite ↥S'.marks := S'.finite_marks.to_subtype
  -- the ends of the graph
  set tp : ↥S.marks ⊕ ↥S'.marks → Bool := Sum.elim (fun _ => false) fun _ => true
  set a : ↥S.marks ⊕ ↥S'.marks → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool := Sum.elim a₀ a₁
  have ha : ∀ i, a i ∈ (if tp i then T.top else T.bottom).pts := by
    rintro (i | i)
    exacts [ha₀ ▸ mem_range_self i, ha₁ ▸ mem_range_self i]
  have hai : ∀ i j, tp i = tp j → (a i).1 = (a j).1 → i = j := by
    rintro (i | i) (j | j) htp e <;> simp only [tp, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at htp
    · exact congrArg Sum.inl (ha₀i (T.bottom.position_injective _ (ha (.inl i)) _ (ha (.inl j)) e))
    · exact congrArg Sum.inr (ha₁i (T.top.position_injective _ (ha (.inr i)) _ (ha (.inr j)) e))
  have haall : ∀ top, ∀ x ∈ (if top then T.top else T.bottom).pts, ∃ i, tp i = top ∧ a i = x := by
    rintro (_ | _) x hx
    · obtain ⟨i, rfl⟩ := ha₀.superset hx
      exact ⟨.inl i, rfl, rfl⟩
    · obtain ⟨i, rfl⟩ := ha₁.superset hx
      exact ⟨.inr i, rfl, rfl⟩
  -- a common scale
  obtain ⟨r, hr0, hr1, hrη, hrsep⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ (∀ top, r ≤ η top) ∧
      ∀ i j, tp i = tp j → i ≠ j → 2 * r < dist (a i).1 (a j).1 := by
    have hle : ∀ x : ℝ, 0 < x → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < x := fun x hx =>
      nhdsWithin_le_nhds (Iio_mem_nhds hx)
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, tp i = tp j → i ≠ j →
        2 * r < dist (a i).1 (a j).1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : tp i = tp j ∧ i ≠ j
      · have hd : 0 < dist (a i).1 (a j).1 := dist_pos.2 fun e => hij.2 (hai i j hij.1 e)
        filter_upwards [hle _ (half_pos hd)] with r hr _ _
        linarith
      · exact Eventually.of_forall fun r h1 h2 => absurd ⟨h1, h2⟩ hij
    obtain ⟨r, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hle (1 / 2) (by norm_num)).and
      (eventually_all.2 fun top => hle (η top) (hη top).1)).and h1).and
        self_mem_nhdsWithin |>.exists
    exact ⟨r, h4, h1.le, fun top => (h2 top).le, h3⟩
  -- the models at the ends
  have hφd : ∀ x ∈ T.nhd, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) x :=
    fun x hx => T.mdifferentiableAt_chart h hx
  have hχd : ∀ z ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z) := by
    intro z hz
    obtain ⟨A, hA, -⟩ := hχo z hz
    rw [show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z : ℝ × ℝ × ℝ → _) = A from
      funext fun v => (hA v).symm]
    exact A.injective
  obtain ⟨b₀, hb₀, hb₀i, M₀⟩ := exists_faceModels (top := false) (D := D) (A' := A') (B' := B')
    S.injOn_pt W.isLocalDiffeomorph_inCollar W.injective_inCollar hφd hV hχ hχd hχi ha₀ ha₀s
    (fun i => (hg₀ i).2) hbot hbot' hOdef hO hL hLs hr0
  obtain ⟨b₁, hb₁, hb₁i, M₁⟩ := exists_faceModels (top := true) (D := D) (A' := A') (B' := B')
    S'.injOn_pt W.isLocalDiffeomorph_outCollar W.injective_outCollar hφd hV hχ hχd hχi ha₁ ha₁s
    (fun i => (hg₁ i).2) htop htop' hOdef hO hL hLs hr0
  set b : ↥S.marks ⊕ ↥S'.marks → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool := Sum.elim b₀ b₁
  have hM : ∀ i, Nonempty (EndModel D.figure.1 (T.chart h) χ O L (tp i) (a i) (b i) r) := by
    rintro (i | i)
    exacts [M₀ i, M₁ i]
  have hb : ∀ i, b i ∈ (if tp i then B' else A').pts := by
    rintro (i | i)
    exacts [hb₀ ▸ mem_range_self i, hb₁ ▸ mem_range_self i]
  have hbi : ∀ i j, tp i = tp j → (b i).1 = (b j).1 → i = j := by
    rintro (i | i) (j | j) htp e <;> simp only [tp, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at htp
    · exact congrArg Sum.inl (hb₀i (A'.position_injective _ (hb (.inl i)) _ (hb (.inl j)) e))
    · exact congrArg Sum.inr (hb₁i (B'.position_injective _ (hb (.inr i)) _ (hb (.inr j)) e))
  have hball : ∀ top, ∀ x ∈ (if top then B' else A').pts, ∃ i, tp i = top ∧ b i = x := by
    rintro (_ | _) x hx
    · obtain ⟨i, rfl⟩ := hb₀.superset hx
      exact ⟨.inl i, rfl, rfl⟩
    · obtain ⟨i, rfl⟩ := hb₁.superset hx
      exact ⟨.inr i, rfl, rfl⟩
  let M := fun i => (hM i).some
  -- the map on boxes round the ends and off them
  let Box : ↥S.marks ⊕ ↥S'.marks → Set (ℝ × ℝ × ℝ) := fun i =>
    {x | (x.1, x.2.1) ∈ ball (a i).1 (M i).radius ∧ depth (tp i) x < (M i).width}
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    if hx : ∃ i, x ∈ Box i then (M hx.choose).map x else L x
  have hBoxo : ∀ i, IsOpen (Box i) := fun i => (isOpen_ball.preimage (by fun_prop)).inter
    (isOpen_lt (continuous_depth _) continuous_const)
  have hfar : ∀ (t t' : Bool) (x : ℝ × ℝ × ℝ), depth t x < r → depth t' x < r → t = t' := by
    intro t t' x h1 h2
    have h3 : depth true x + depth false x = 1 := by simp [depth, outward, level]
    cases t <;> cases t' <;> first | rfl | (exfalso; linarith)
  have huniq : ∀ x i j, x ∈ Box i → x ∈ Box j → i = j := fun x i j hi hj => by
    by_contra hne
    have htp := hfar _ _ x (hi.2.trans_le (M i).width_le) (hj.2.trans_le (M j).width_le)
    have h1 := dist_triangle_left (a i).1 (a j).1 (x.1, x.2.1)
    have h2 := (mem_ball.1 hi.1).trans_le (M i).radius_mem.2
    have h3 := (mem_ball.1 hj.1).trans_le (M j).radius_mem.2
    linarith [hrsep i j htp hne]
  have hΦbox : ∀ i, ∀ x ∈ Box i, Φ x = (M i).map x := fun i x hx => by
    simp only [Φ, dif_pos (⟨i, hx⟩ : ∃ i, x ∈ Box i)]
    rw [huniq x _ i (Exists.choose_spec (⟨i, hx⟩ : ∃ i, x ∈ Box i)) hx]
  let low : ↥S.marks ⊕ ↥S'.marks → Set (ℝ × ℝ × ℝ) := fun i =>
    {x | (x.1, x.2.1) ∉ closedBall (a i).1 (M i).radius ∨ (M i).inner < depth (tp i) x}
  set N := O ∩ ⋂ i, low i
  have hNo : IsOpen N := hO.inter (isOpen_iInter_of_finite fun i =>
    (isClosed_closedBall.isOpen_compl.preimage (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1))
      (by fun_prop)).union (isOpen_lt continuous_const (continuous_depth _)))
  have hΦN : ∀ x ∈ N, Φ x = L x := fun x hx => by
    by_cases hb : ∃ i, x ∈ Box i
    · obtain ⟨i, hi⟩ := hb
      have hin := (mem_iInter.1 hx.2 i).resolve_left fun hn => hn (ball_subset_closedBall hi.1)
      rw [hΦbox i x hi]
      exact ((M i).eq_lift x hi.1 ⟨hin.le, hi.2⟩).2
    · simp only [Φ, dif_neg hb]
  set Nb := N ∪ ⋃ i, Box i
  have hevBox : ∀ i, ∀ x ∈ Box i, Φ =ᶠ[𝓝 x] (M i).map := fun i x hx =>
    eventually_of_mem ((hBoxo i).mem_nhds hx) (hΦbox i)
  have hevN : ∀ x ∈ N, Φ =ᶠ[𝓝 x] L := fun x hx => eventually_of_mem (hNo.mem_nhds hx) hΦN
  have hΦs : ∀ x ∈ Nb, ContDiffAt ℝ ∞ Φ x := by
    rintro x (hx | hx)
    · exact (hL.contDiffAt (hO.mem_nhds hx.1)).congr_of_eventuallyEq (hevN x hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ((M i).contDiffOn_map.contDiffAt ((hBoxo i).mem_nhds hi)).congr_of_eventuallyEq
        (hevBox i x hi)
  -- the points of the drawing
  have hseg : ∀ x ∈ D.support, x ∈ openCube → ∀ top, depth top x < r →
      ∃ i, tp i = top ∧ (x.1, x.2.1) = (a i).1 := fun x hx hc top hz => by
    have hd := hz.trans_le (hrη top)
    rcases hx with hx | hx
    · obtain ⟨ρ', s, hs, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨e, he, e1, e2, -⟩ := hvert top ρ' s hs hc hd
      obtain ⟨i, hi, rfl⟩ := haall top e he
      exact ⟨i, hi, Prod.ext e1 e2⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact absurd hd (not_lt.2 (hplq top c q hq))
  let End : ↥S.marks ⊕ ↥S'.marks → Set ℝ := fun i =>
    {z | z ∈ nearLevel (tp i) (M i).width ∨ z = level (tp i)}
  have hEnd : ∀ i, ∀ z ∈ End i, outward (tp i) * (level (tp i) - z) < (M i).width := by
    rintro i z (hz | rfl)
    · exact hz.2
    · simpa using (M i).inner_mem.1.trans (M i).inner_mem.2
  have hcase : ∀ x ∈ D.support,
      (∃ i, ∃ z ∈ End i, x = ((a i).1.1, (a i).1.2, z)) ∨
        (x ∈ openCube ∧ x ∈ N ∧
          ¬∃ i, ∃ z ∈ nearLevel (tp i) (M i).width, x = ((a i).1.1, (a i).1.2, z)) := by
    intro x hx
    rcases mem_openCube_or_face D hx with hc | ⟨top, e, he, rfl⟩
    swap
    · obtain ⟨i, rfl, rfl⟩ := haall top e he
      exact Or.inl ⟨i, _, Or.inr rfl, rfl⟩
    by_cases hA : ∃ i, ∃ z ∈ nearLevel (tp i) (M i).width, x = ((a i).1.1, (a i).1.2, z)
    · obtain ⟨i, z, hz, rfl⟩ := hA
      exact Or.inl ⟨i, z, Or.inl hz, rfl⟩
    refine Or.inr ⟨hc, ⟨⟨⟨T.support_subset_nhd ⟨hx, hc⟩, hc⟩, hT x ⟨hx, hc⟩⟩,
      mem_iInter.2 fun i => ?_⟩, hA⟩
    by_cases hz : (M i).inner < depth (tp i) x
    · exact Or.inr hz
    have hlt : depth (tp i) x < (M i).width := (not_lt.1 hz).trans_lt (M i).inner_mem.2
    obtain ⟨j, hj, hj'⟩ := hseg x hx hc _ (hlt.trans_le (M i).width_le)
    by_cases hij : i = j
    · subst hij
      refine absurd ⟨i, x.2.2, ⟨hc.2, hlt⟩, ?_⟩ hA
      rw [← hj']
    · refine Or.inl fun hmem => ?_
      rw [hj'] at hmem
      have h1 := (mem_closedBall'.1 hmem).trans (M i).radius_mem.2
      linarith [hrsep i j hj.symm hij]
  have hAbox : ∀ i, ∀ z ∈ End i, ((a i).1.1, (a i).1.2, z) ∈ Box i := fun i z hz =>
    ⟨mem_ball_self (M i).radius_mem.1, hEnd i z hz⟩
  have hsub : D.support ⊆ Nb := fun x hx => by
    rcases hcase x hx with ⟨i, z, hz, rfl⟩ | ⟨-, hN', -⟩
    exacts [Or.inr (mem_iUnion.2 ⟨i, hAbox i z hz⟩), Or.inl hN']
  -- extended to space
  obtain ⟨c, hc, -, hc1, K, hK, hKN, hc0⟩ := Manifold.exists_contDiff_eq_one_near
    D.isCompact_support (hNo.union (isOpen_iUnion hBoxo)) hsub
  set Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => c x • Φ x
  have hΘs : ContDiff ℝ ∞ Θ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ K
    · exact hc.contDiffAt.smul (hΦs x (hKN hx))
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [Θ, hc0 y hy]
  have hevΘ : ∀ x ∈ D.support, Θ =ᶠ[𝓝 x] Φ := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hc1 x hx] with y hy
    simp [Θ, hy]
  have hΘA : ∀ i, ∀ z ∈ End i, ((a i).1.1, (a i).1.2, z) ∈ D.support →
      Θ =ᶠ[𝓝 (((a i).1.1, (a i).1.2, z) : ℝ × ℝ × ℝ)] (M i).map := fun i z hz hx =>
    (hevΘ _ hx).trans (hevBox i _ (hAbox i z hz))
  have hΘB : ∀ x ∈ D.support, x ∈ N → Θ =ᶠ[𝓝 x] L := fun x hx hN' =>
    (hevΘ x hx).trans (hevN x hN')
  have hface : ∀ (top : Bool) (q : ℝ × ℝ), ((q.1, q.2, level top) : ℝ × ℝ × ℝ) ∉ openCube :=
    fun top q hq => by
      have := hq.2
      cases top <;> simp [level] at this
  have hAV : ∀ i, ∀ z ∈ nearLevel (tp i) (M i).width, (M i).map ((a i).1.1, (a i).1.2, z) ∈ V :=
    fun i z hz => by
      obtain ⟨z', -, hm', e⟩ := (M i).exists_lift z hz
      exact e ▸ (hLs _ hm').1
  have hinner : ∀ x ∈ D.support, x ∈ openCube → Θ x ∈ V := fun x hx hxc => by
    rcases hcase x hx with ⟨i, z, hz | rfl, rfl⟩ | ⟨-, hN', -⟩
    · rw [(hΘA i z (Or.inl hz) hx).self_of_nhds]
      exact hAV i z hz
    · exact absurd hxc (hface _ _)
    · rw [(hΘB x hx hN').self_of_nhds]
      exact (hLs x hN'.1).1
  have hmem1 : ∀ i, ((a i).1.1, (a i).1.2, level (tp i)) ∈ D.support := fun i => by
    obtain ⟨e, -, h⟩ := D.boundary_covered (tp i) (a i) (ha i)
    exact h ▸ D.strand_mem_support _ (level_mem_Icc _)
  refine ⟨Θ, hΘs, fun x hx y hy e => ?_, hinner, fun x hx => ?_, fun top x hx => ?_,
    fun top y hy => ?_, ?_⟩
  · -- injective
    have hseg : ∀ i, ∀ z ∈ End i, ((a i).1.1, (a i).1.2, z) ∈ D.support → ∀ y ∈ N,
        y ∈ D.support → (¬∃ i, ∃ z ∈ nearLevel (tp i) (M i).width,
          y = ((a i).1.1, (a i).1.2, z)) → Θ ((a i).1.1, (a i).1.2, z) ≠ Θ y := by
      intro i z hz hx y hyN hy hA e
      rw [(hΘA i z hz hx).self_of_nhds, (hΘB y hy hyN).self_of_nhds] at e
      rcases hz with hz | rfl
      · obtain ⟨z', hz', hm', e'⟩ := (M i).exists_lift z hz
        refine hA ⟨i, z', hz', T.injOn_chart h hyN.1.1.1 hm'.1.1 ?_⟩
        rw [← (hLs y hyN.1).2.1, ← (hLs _ hm').2.1, e', e]
      · rw [(M i).carriesEnd.2.1] at e
        exact hface _ _ (e ▸ hVc (hLs y hyN.1).1)
    rcases hcase x hx with ⟨i, z, hz, rfl⟩ | ⟨-, hxN, hxA⟩ <;>
      rcases hcase y hy with ⟨j, w, hw, rfl⟩ | ⟨-, hyN, hyA⟩
    · have e' := ((hΘA i z hz hx).self_of_nhds.symm.trans e).trans (hΘA j w hw hy).self_of_nhds
      obtain rfl : i = j := by
        rcases hz with hz | rfl <;> rcases hw with hw | rfl
        · obtain ⟨z', hz', hm', e1⟩ := (M i).exists_lift z hz
          obtain ⟨w', hw', hn', e2⟩ := (M j).exists_lift w hw
          have e3 : (((a i).1.1, (a i).1.2, z') : ℝ × ℝ × ℝ) = ((a j).1.1, (a j).1.2, w') :=
            T.injOn_chart h hm'.1.1 hn'.1.1
              (by rw [← (hLs _ hm').2.1, ← (hLs _ hn').2.1, e1, e2, e'])
          exact huniq _ i j (hAbox i z' (Or.inl hz')) (e3 ▸ hAbox j w' (Or.inl hw'))
        · rw [(M j).carriesEnd.2.1] at e'
          exact absurd (e' ▸ hVc (hAV i z hz)) (hface _ _)
        · rw [(M i).carriesEnd.2.1] at e'
          exact absurd (e' ▸ hVc (hAV j w hw)) (hface _ _)
        · rw [(M i).carriesEnd.2.1, (M j).carriesEnd.2.1] at e'
          simp only [Prod.mk.injEq] at e'
          refine hbi i j ?_ (Prod.ext e'.1 e'.2.1)
          have := e'.2.2
          cases hti : tp i <;> cases htj : tp j <;> simp [hti, htj, level] at this ⊢
      rw [(M i).map_line, (M i).map_line] at e'
      rw [(M i).injOn_height (hEnd i z hz) (hEnd i w hw) (congrArg (fun x => x.2.2) e')]
    · exact absurd e (hseg i z hz hx y hyN hy hyA)
    · exact absurd e.symm (hseg j w hw hy x hxN hx hxA)
    · rw [(hΘB x hx hxN).self_of_nhds, (hΘB y hy hyN).self_of_nhds] at e
      refine T.injOn_chart h hxN.1.1.1 hyN.1.1.1 ?_
      rw [← (hLs x hxN.1).2.1, ← (hLs y hyN.1).2.1, e]
  · -- positive frames
    rcases hcase x hx with ⟨i, z, hz, rfl⟩ | ⟨-, hN', -⟩
    · rw [(hΘA i z hz hx).fderiv_eq]
      exact (M i).det_pos z (hEnd i z hz)
    · rw [(hΘB x hx hN').fderiv_eq]
      exact (hLs x hN'.1).2.2
  · -- the ends
    obtain ⟨i, rfl, rfl⟩ := haall top x hx
    exact ⟨b i, hb i, (M i).carriesEnd.congr (hΘA i _ (Or.inr rfl) (hmem1 i))⟩
  · obtain ⟨i, rfl, rfl⟩ := hball top y hy
    exact ⟨a i, ha i, ((hΘA i _ (Or.inr rfl) (hmem1 i)).self_of_nhds).trans
      (M i).carriesEnd.2.1⟩
  · -- the figure
    have hΘd : ∀ x, DifferentiableAt ℝ Θ x := fun x => hΘs.differentiable (by simp) x
    have hFin : ∀ z ∈ (innerFigure D.figure).1, z.1 ∈ D.support ∩ openCube := fun z hz =>
      ⟨D.fst_mem_support_of_mem_figure hz.1, hz.2⟩
    rw [image_map χ (innerFigure D.figure) (fun z _ => hΘd _) fun z hz =>
      (hχ.contMDiffAt (hV.mem_nhds (hinner _ (hFin z hz).1 (hFin z hz).2))).mdifferentiableAt
        (by simp), figure_eq_image_innerFigure T h]
    have hpush : ∀ x ∈ D.support, x ∈ N → χ ∘ Θ =ᶠ[𝓝 x] T.chart h := fun x hx hN' => by
      filter_upwards [hΘB x hx hN', hO.mem_nhds hN'.1] with y hy hyO
      rw [Function.comp_apply, hy, (hLs y hyO).2.1]
    let seg : ↥S.marks ⊕ ↥S'.marks → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
      fun i => {w ∈ D.figure.1 | ∃ z ∈ nearLevel (tp i) (M i).width,
        w.1 = ((a i).1.1, (a i).1.2, z)}
    have hsegim : ∀ i, pushPoint (χ ∘ Θ) '' seg i = pushPoint (T.chart h) '' seg i := fun i =>
      (M i).image_segment Θ fun z hz => hΘA i z (Or.inl hz) (by
        obtain ⟨ρ, s, hs, e⟩ := hcov (tp i) (a i) (ha i) (depth (tp i) (0, 0, z))
          ⟨depth_pos (tp i) (z := (1 / 2, 1 / 2, z)) ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num,
            by norm_num⟩, hz.1⟩, hz.2.trans_le ((M i).width_le.trans (hrη _))⟩
        have : level (tp i) - outward (tp i) * depth (tp i) (0, 0, z) = z := by
          cases tp i <;> simp [depth, outward, level]
        rw [this] at e
        exact e ▸ D.strand_mem_support ρ (Ioo_subset_Icc_self hs))
    have hsegin : ∀ i, seg i ⊆ (innerFigure D.figure).1 := fun i w hw => by
      obtain ⟨hw, z, hz, e⟩ := hw
      exact ⟨hw, e ▸ ⟨(if tp i then T.top else T.bottom).mem_openSquare _ (ha i), hz.1⟩⟩
    refine Prod.ext (Set.ext fun x => ?_) ?_
    · show x ∈ pushPoint (T.chart h) '' _ ↔ x ∈ pushPoint (χ ∘ Θ) '' _
      have split : ∀ w ∈ (innerFigure D.figure).1,
          (∃ i, w ∈ seg i) ∨ pushPoint (χ ∘ Θ) w = pushPoint (T.chart h) w := fun w hw => by
        rcases hcase w.1 (hFin w hw).1 with ⟨i, z, hz | rfl, e⟩ | ⟨-, hN', -⟩
        · exact Or.inl ⟨i, hw.1, z, hz, e⟩
        · exact absurd (e ▸ hw.2) (hface _ _)
        · exact Or.inr (pushPoint_congr w (hpush _ (hFin w hw).1 hN'))
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases split w hw with ⟨i, hi⟩ | e
        · exact image_mono (hsegin i)
            ((hsegim i).symm.subset (mem_image_of_mem (pushPoint (T.chart h)) hi))
        · exact ⟨w, hw, e⟩
      · rintro ⟨w, hw, rfl⟩
        rcases split w hw with ⟨i, hi⟩ | e
        · exact image_mono (hsegin i)
            ((hsegim i).subset (mem_image_of_mem (pushPoint (χ ∘ Θ)) hi))
        · exact ⟨w, hw, e.symm⟩
    · have e : ∀ w ∈ D.figure.2, (χ ∘ Θ) ∘ w.1 = T.chart h ∘ w.1 := by
        rintro w ⟨j, rfl⟩
        funext q
        have hx := D.plaque_mem_support j q.2
        rcases hcase _ hx with ⟨i, z, hz, e⟩ | ⟨-, hN', -⟩
        · refine absurd (hplq (tp i) j q.1 q.2) (not_le.2 ?_)
          rw [e]
          exact (hEnd i z hz).trans_le ((M i).width_le.trans (hrη _))
        · exact (hpush _ hx hN').self_of_nhds
      refine Set.ext fun w => ?_
      show (∃ w₀ ∈ (innerFigure D.figure).2, _) ↔ ∃ w₀ ∈ (innerFigure D.figure).2, _
      refine exists_congr fun w₀ => and_congr_right fun hw₀ => ?_
      rw [e w₀ hw₀]

end FurtherTheorems.GeneralisedOrbifolds

end
