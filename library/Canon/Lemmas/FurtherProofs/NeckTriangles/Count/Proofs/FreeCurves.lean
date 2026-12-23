/-
The discs and triangles of a long neck away from the region of the neck.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.PathCounts
import Canon.Lemmas.FurtherProofs.NeckTriangles.Loops.Regions
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ConfinedDiscs

/-!
# Curves that avoid the region of a long neck

A disc or triangle of the model of a stabilised triple that has multiplicity zero in the region of
the neck passes no point of this region.  So it has no point on the neck and one on the torus, near
the cross, and it is in the image of `Θ`, whatever its index and the parameters are.  A disc or
triangle of the triple that has multiplicity zero there avoids the coordinate disc.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.disc_mem_target`,
  `FurtherProofs.NeckTriangles.IsNeckTriple.triangle_mem_target`: the model.
* `FurtherProofs.NeckTriangles.TripleSetup.disc_notMem_source`,
  `FurtherProofs.NeckTriangles.TripleSetup.triangle_notMem_source`: the triple.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- Near the cross there is a closed set about it whose complement in the torus is connected. -/
theorem exists_isClosed_crossNbhd : ∃ E : Set AngleTorus, IsClosed E ∧ IsPreconnected Eᶜ ∧
    crossNbhd (1 / 2) ⊆ E ∧ E ⊆ crossNbhd 1 := by
  have hπ := Real.pi_gt_three
  set A : Set Circle := Circle.exp '' Ioo (3 / 4) (2 * π - 3 / 4) with hA
  have hout : ∀ x : ℝ, |x| < 1 / 2 → Circle.exp x ∉ A := by
    rintro x hx ⟨y, hy, he⟩
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 he
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    rcases le_or_gt m 0 with hm | hm
    · have : (m : ℝ) ≤ 0 := Int.cast_nonpos.2 hm
      nlinarith [hy.1]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [hy.2]
  have hin : ∀ p ∉ A, ∃ x : ℝ, |x| < 1 ∧ Circle.exp x = p := by
    intro p hp
    refine ⟨_, ?_, Circle.exp_arg p⟩
    by_contra! h
    obtain ⟨h1, h2⟩ := Complex.arg_mem_Ioc (p : ℂ)
    rcases le_abs.1 h with h | h
    · exact hp ⟨_, ⟨by linarith, by linarith⟩, Circle.exp_arg p⟩
    · exact hp ⟨_ + 2 * π, ⟨by linarith, by linarith⟩,
        (Circle.periodic_exp _).trans (Circle.exp_arg p)⟩
  refine ⟨((fun e : AngleTorus => e.1) ⁻¹' A ∩ (fun e : AngleTorus => e.2) ⁻¹' A)ᶜ, ?_, ?_, ?_, ?_⟩
  · have hAo : IsOpen A := isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
    exact ((hAo.preimage AngleTorus.continuous_fst).inter
      (hAo.preimage AngleTorus.continuous_snd)).isClosed_compl
  · have e : (((fun e : AngleTorus => e.1) ⁻¹' A ∩ (fun e : AngleTorus => e.2) ⁻¹' A)ᶜ)ᶜ =
        (fun q : Circle × Circle => AngleTorus.mk q.1 q.2) '' A ×ˢ A := by
      rw [compl_compl]
      exact Subset.antisymm (fun e he => ⟨(e.1, e.2), he, rfl⟩) (by rintro _ ⟨q, hq, rfl⟩; exact hq)
    have hAc : IsPreconnected A := isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn
    rw [e]
    exact (hAc.prod hAc).image _
      (AngleTorus.continuous_mk continuous_fst continuous_snd).continuousOn
  · rintro _ ⟨z, hz | hz, rfl⟩ ⟨h1, h2⟩
    exacts [hout _ hz h1, hout _ hz h2]
  · intro e he
    rcases not_and_or.1 he with h | h
    · obtain ⟨x, hx, hxe⟩ := hin _ h
      exact ⟨⟨x, (e.2 : ℂ).arg⟩, Or.inl hx, Prod.ext hxe (Circle.exp_arg _)⟩
    · obtain ⟨x, hx, hxe⟩ := hin _ h
      exact ⟨⟨(e.1 : ℂ).arg, x⟩, Or.inr hx, Prod.ext (Circle.exp_arg _) hxe⟩

section Region

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {T : MarkedCircles}

/-- **The region of the neck.**  A function that is constant on the regions of the model has one
value at the old points of the region of the disc and at the points of the torus off the cross. -/
theorem eq_of_mem_neckRegion (hT : ∀ i, range (T.circle i) ⊆ crossNbhd (1 / 2)) {Z : Type*}
    {g : ModelSurface c → Z} (hg : ∀ p q, p ∈ connectedComponentIn
      (circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem))ᶜ q → g p = g q) {w : D.Surface}
    (hw : w ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0)) (hws : w ∉ (c.coord 0).source) :
    (∀ x ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0), x ∉ (c.coord 0).source →
      g (oldMap c x) = g (oldMap c w)) ∧
      ∀ e ∈ (newMap c).source, e ∉ crossNbhd 1 → g (newMap c e) = g (oldMap c w) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨E, hE, hEc, hTE, hE1⟩ := exists_isClosed_crossNbhd
  have hpun : Disjoint (torusCoordinates.coord 0).source E :=
    (disjoint_torusCoord_source_crossNbhd (by norm_num)).mono_right hE1
  have hclosed : IsClosed (circleUnion D) := isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed
  have key : ∀ x ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0), x ∉ (c.coord 0).source →
      ∀ e ∈ (newMap c).source, e ∉ crossNbhd 1 → g (oldMap c x) = g (newMap c e) := by
    intro x hx hxs e he hec
    refine hg _ _ (connectedComponentIn_mono _ ?_ (oldMap_mem_connectedComponentIn hc hclosed
      (hdis.mono_right subset_union_left) hE hpun hEc hx hxs he fun h => hec (hE1 h)))
    rw [circleUnion_modelMultiDiagram]
    exact compl_subset_compl.2 (union_subset_union_right _ (image_mono
      (iUnion_subset fun i => (hT i).trans hTE)))
  have h1 : (1 : ℂ) ∈ (torusCoordinates.coord 0).target := by
    rw [torusCoordinates_target]
    simp
  have hs := (torusCoordinates.coord 0).map_target h1
  have he₀ : (torusCoordinates.coord 0).symm 1 ∈ (newMap c).source := by
    rw [newMap_source c hc]
    rintro ⟨ζ, hζ, he⟩
    have hζt : ζ ∈ (torusCoordinates.coord 0).target := by
      rw [torusCoordinates_target]
      exact closedBall_subset_ball (by norm_num) hζ
    rw [(torusCoordinates.coord 0).symm.injOn hζt h1 he, mem_closedBall_zero_iff, norm_one] at hζ
    norm_num at hζ
  have hec₀ := disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (η := 1) (by norm_num)) hs
  exact ⟨fun x hx hxs => (key x hx hxs _ he₀ hec₀).trans (key w hw hws _ he₀ hec₀).symm,
    fun e he hec => (key w hw hws e he hec).symm⟩

end Region

section Tuples

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {d : ℕ} {c₀ c : BoundaryCoordinates X 1} {B t : ℝ} {β : ℂ → ℝ}

/-- **Tuples that avoid the band are split** when one of them is. -/
theorem IsNeckCoordinate.mem_splitTuples_of_notMem [Nonempty X] (hC : IsNeckCoordinate c₀ B t c β)
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : Y → SymmetricProductSpace (ModelSurface c) (d + 1)} (hf : Continuous f)
    (hband : ∀ z, ∀ a ∈ points (f z), a ∉ neckBand c c₀ (t ^ 4) 2) {z₀ : Y}
    (h₀ : f z₀ ∈ splitTuples c c₀ t d) (z : Y) : f z ∈ splitTuples c c₀ t d := by
  classical
  obtain ⟨-, -, -, h4, h5⟩ := hC.radii
  have hρ3 := hC.four_mul_le_cube
  refine (mem_splitChart_target_iff _ _ _).2 ⟨fun a ha => ?_, ?_⟩
  · rcases hC.shrunk.cases_innerSide hρ3 a with h | ⟨b, hb, rfl, hbout⟩
    · exact Or.inr h
    · refine Or.inl ((outerPiece c c₀ (t ^ 3)).map_source
        ((hC.shrunk.mem_outerPiece_source hρ3 (by linarith)).2 fun h => ?_))
      rcases h.2.lt_or_eq with hlt | heq
      · exact hbout ⟨h.1, hlt⟩
      · exact hband z _ ha ((oldMap_mem_neckBand_iff hb).2
          ⟨h.1, by rw [heq]; exact h4, by rw [heq]; linarith⟩)
  · have e := countP_eq_of_isPreconnected isPreconnected_univ hf.continuousOn
      (isOpen_innerSide c c₀ (t ^ 3)) (fun w _ a ha hfr => by
        obtain ⟨b, ⟨hb, hb₀, hbs⟩, rfl⟩ := hC.shrunk.frontier_innerSide hρ3 (by linarith) hfr
        have hbn : ‖c₀.coord 0 b‖ = t ^ 3 := mem_sphere_zero_iff_norm.1 hbs
        exact hband w _ ha ((oldMap_mem_neckBand_iff hb).2 ⟨hb₀, hbn ▸ h4, by linarith⟩))
      (mem_univ z) (mem_univ z₀)
    convert e.trans (by convert ((mem_splitChart_target_iff _ _ _).1 h₀).2)

/-- The sum of a split tuple is the point inside, when this is a point of the torus. -/
theorem IsNeckCoordinate.torusSum_eq_of_innerPoint (hC : IsNeckCoordinate c₀ B t c β)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)} (hy : y ∈ splitTuples c c₀ t d)
    {e : AngleTorus} (he : e ∈ (newMap c).source) (hye : innerPoint c c₀ t y = newMap c e) :
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y = e := by
  set Φ := splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _)
  rw [← Φ.right_inv hy, hC.torusSum_split (Φ.map_target hy)]
  exact (congrArg _ hye).trans (pinchMap_newMap c _ he)

end Tuples

section Triple

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- The points of the coordinate disc are off the circles. -/
theorem TripleSetup.notMem_circleUnion (S : TripleSetup Δ J K V T) {a : D.Surface}
    (ha : a ∈ (S.coord.coord 0).source) : a ∉ circleUnion D := fun h =>
  disjoint_left.1 S.disjoint ha (Or.inl h)

/-- They are in one region. -/
theorem TripleSetup.mem_region (S : TripleSetup Δ J K V T) {a : D.Surface}
    (ha : a ∈ (S.coord.coord 0).source) :
    a ∈ connectedComponentIn (circleUnion D)ᶜ (S.coord.point 0) := by
  rw [← connectedComponentIn_eq (S.source_subset (S.coord.point_mem 0))]
  exact S.source_subset ha

/-- **Triangles that are nowhere in the region of the neck avoid its disc.** -/
theorem TripleSetup.triangle_notMem_source (S : TripleSetup Δ J K V T) {w : D.Surface}
    (hw : w ∈ connectedComponentIn (circleUnion D)ᶜ (S.coord.point 0)) {x : D.Generator 0 1}
    {y : D.Generator 1 2} {v : D.Generator 0 2} {ψ : D.TriClass x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) (h0 : IsTriangleMultiplicity w ψ 0)
    (z : closedBall (0 : ℂ) 1) : ∀ a ∈ points (u z), a ∉ (S.coord.coord 0).source := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro a ha has
  obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities ψ
  have hoff : ∀ p ∉ circleUnion D, ∀ a k, p ∉ range (D.curve a k) := fun q hq a k =>
    D.notMem_circle hq a k
  have haD := S.notMem_circleUnion has
  have hwD := connectedComponentIn_subset _ _ hw
  have hga : g a = 0 := by
    rw [eq_of_mem_connectedComponentIn hg (S.mem_region has),
      ← eq_of_mem_connectedComponentIn hg hw]
    exact (existsUnique_isTriangleMultiplicity (hoff _ hwD 0) (hoff _ hwD 1) (hoff _ hwD 2)
      ψ).unique (hg _ (hoff _ hwD 0) (hoff _ hwD 1) (hoff _ hwD 2)) h0
  obtain ⟨hW, rfl, -, -⟩ := id hu
  have hz : (z : ℂ) ∈ ball (0 : ℂ) 1 := by
    by_contra hz
    have hn : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2)
      (not_lt.1 fun h' => hz (mem_ball_zero_iff.2 h'))
    obtain ⟨-, -, -, h₀, h₁, h₂⟩ := hW
    rcases le_total 0 (z : ℂ).re with hre | hre
    · exact S.notMem_source_of_mem_torus (h₀ z hn hre) a ha has
    rcases le_total (z : ℂ).im 0 with him | him
    · exact S.notMem_source_of_mem_torus (h₁ z hn hre him) a ha has
    · exact S.notMem_source_of_mem_torus (h₂ z hn hre him) a ha has
  obtain ⟨-, τ, -, hfam⟩ := S.regular_family
  obtain ⟨hfin, hle⟩ := finite_and_ncard_le_of_component (D := D)
    (V := {y | ∃ a ∈ points y, a ∈ (S.coord.coord 0).source})
    (Bubble.isOpen_setOf_exists_mem (S.coord.coord 0).open_source)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) a) (chartAt ℂ a).open_source Subset.rfl
    (mem_chart_source ℂ a) haD hW (hg a (hoff a haD 0) (hoff a haD 1) (hoff a haD 2))
    (isHolomorphicIn_of_mem_triangleModuli hu fun y hy q hq ξ =>
      (hfam.2.1 y ⟨ball_subset_closedBall hy, fun hv => by
        rcases hv with rfl | rfl | rfl <;> simp at hy⟩).1.2.2.1 0 (by simp) q
          (S.mem_nearDiagonal q hq) ξ) fun y hy hyp => Or.inl ⟨a, hyp, has⟩
  rw [hga] at hle
  exact ((ncard_eq_zero hfin).1 (by omega)).subset
    ⟨hz, by rwa [diskExtension, dif_pos z.2]⟩

/-- **Discs that are nowhere in the region of the neck avoid its disc.** -/
theorem TripleSetup.disc_notMem_source (S : TripleSetup Δ J K V T) {w : D.Surface}
    (hw : w ∈ connectedComponentIn (circleUnion D)ᶜ (S.coord.point 0)) {i j : Fin 3} (hij : i < j)
    {x y : D.Generator i j} {φ : D.DiscClass x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 y.1 φ)
    (h0 : IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) w φ 0)
    (z : closedBall (0 : ℂ) 1) : ∀ a ∈ points (u z), a ∉ (S.coord.coord 0).source := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro a ha has
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have haD := S.notMem_circleUnion has
  have hcl : ∀ i k, IsClosed (range (D.curve i k)) := fun i k =>
    (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed
  have hreg : ∀ p ∈ connectedComponentIn (circleUnion D)ᶜ (S.coord.point 0),
      g p = g (S.coord.point 0) := fun p hp =>
    hg.eq_of_mem_connectedComponentIn (hcl i) (hcl j) (mem_offCurves_of_notMem_circleUnion
      (S.notMem_circleUnion (S.coord.point_mem 0))) (connectedComponentIn_mono _
        (fun a ha => mem_offCurves_of_notMem_circleUnion ha) hp)
  have hga : g a = 0 := by
    rw [hreg a (S.mem_region has), ← hreg w hw]
    exact ((hg _ (mem_offCurves_of_notMem_circleUnion (connectedComponentIn_subset _ _ hw))
      _).1 h0).symm
  obtain ⟨-, hW, hcls, -⟩ := id hu
  have hz : (z : ℂ) ∈ ball (0 : ℂ) 1 := by
    by_contra hz
    have hn : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2)
      (not_lt.1 fun h' => hz (mem_ball_zero_iff.2 h'))
    rcases le_total 0 (z : ℂ).re with hre | hre
    exacts [S.notMem_source_of_mem_torus (hW.2.2.1 z hn hre) a ha has,
      S.notMem_source_of_mem_torus (hW.2.2.2 z hn hre) a ha has]
  obtain ⟨hfin, hle⟩ := finite_and_ncard_preimage_le_of_component (S := D.Surface)
    (V := {y | ∃ a ∈ points y, a ∈ (S.coord.coord 0).source})
    (Bubble.isOpen_setOf_exists_mem (S.coord.coord 0).open_source)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) a) (chartAt ℂ a).open_source Subset.rfl
    (mem_chart_source ℂ a) (D.notMem_circle haD i) (D.notMem_circle haD j)
    ((hg a (mem_offCurves_of_notMem_circleUnion haD) _).2 rfl) hW hcls
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace (fun s hs q hq ξ =>
      (S.regular_path i j hij).1.2.1 s hs q (S.mem_nearDiagonal q hq) ξ) hu)
    fun y hy hyp => Or.inl ⟨a, hyp, has⟩
  rw [hga] at hle
  refine notMem_empty (Complex.equivRealProdCLM (stripInv z))
    (((ncard_eq_zero hfin).1 (by omega)).subset ⟨⟨⟨re_stripInv_pos (mem_ball_zero_iff.1 hz),
      re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩, mem_univ _⟩, ?_⟩)
  rwa [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply, StripDisc.stripMap_stripInv
    (fun h => by simp [h] at hz) (fun h => by simp [h] at hz), diskExtension, dif_pos z.2]

end Triple

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hT : ∀ i, range (T.circle i) ⊆ crossNbhd (1 / 2)) {w : D.Surface}
  (hw : w ∈ connectedComponentIn (circleUnion D)ᶜ (S.coord.point 0))
  (hws : w ∉ (S.coord.coord 0).source)
include h hT hw hws

/-- **Maps that avoid the region of the neck are pairs.** -/
theorem IsNeckTriple.mem_target_of_notMem {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hedge : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ ball (0 : ℂ) 1 → ∃ i,
      u z ∈ torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
    {g : ModelSurface c → ℤ} (hg : ∀ p q, p ∈ connectedComponentIn
      (circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem))ᶜ q → g p = g q)
    (h0 : g (oldMap c w) = 0) (hband : ∀ p ∈ neckBand c S.coord (t ^ 4) 2, g p = 0 →
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ball (0 : ℂ) 1 → p ∉ points (u z))
    (hin : (∀ z, u z ∈ splitTuples c S.coord t D.d) → ∀ p ∈ innerSide c S.coord (t ^ 3),
      p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) → g p = 0 →
        ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ball (0 : ℂ) 1 → p ∉ points (u z))
    (z : closedBall (0 : ℂ) 1) : u z ∈ Θ.target := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hcp := h.point_eq
  have hsub : (c.coord 0).source ⊆ (S.coord.coord 0).source := fun x hx =>
    ((h.shrunk.mem_source x).1 hx).1
  obtain ⟨hold, hnew⟩ := eq_of_mem_neckRegion (hc := hc) (hdis := hdis) hT hg (hcp.symm ▸ hw)
    fun h => hws (hsub h)
  have hreg : ∀ q ∈ (S.coord.coord 0).source,
      q ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0) := fun q hq => by
    rw [hcp, ← connectedComponentIn_eq (S.source_subset (S.coord.point_mem 0))]
    exact S.source_subset hq
  have hC := h.toIsNeckCoordinate
  have hout : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ ball (0 : ℂ) 1 →
      IsOuterNeckTuple c S.coord β t 2 (u z) := fun z hz => by
    obtain ⟨i, hi⟩ := hedge z hz
    exact (S.isEdgeTuple hi).isOuterNeckTuple hC (hT i)
  have hnb : ∀ z, ∀ a ∈ points (u z), a ∉ neckBand c S.coord (t ^ 4) 2 := fun z a ha hab => by
    by_cases hz : (z : ℂ) ∈ ball (0 : ℂ) 1
    swap
    · exact (hout z hz).notMem a ha hab
    obtain ⟨q, ⟨hq, hq₀, hqt, -⟩, rfl⟩ := id hab
    refine hband _ hab ((hold q (hreg q hq₀) fun h' => ?_).trans h0) z hz ha
    have := ((h.shrunk.mem_source q).1 h').2
    have := hC.four_mul_le_pow (m := 4) (by norm_num)
    linarith
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hsplit := hC.mem_splitTuples_of_notMem u.continuous hnb (z₀ := ⟨1, h1⟩)
    (hout ⟨1, h1⟩ (by simp)).split
  refine h.mem_target_one _ (hsplit z) ?_
  by_cases hz : (z : ℂ) ∈ ball (0 : ℂ) 1
  swap
  · exact crossNbhd_mono (by norm_num) (hout z hz).near
  obtain ⟨ha, hai, -⟩ := innerPoint_spec (hsplit z)
  by_contra hcr
  have hnone : ∀ i s, T.circle i s ∈ (newMap c).source := fun i s => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (T.isTorusSystem.notMem i s)
  have hone : ∀ q ∈ circleUnion D, q ∈ (oldMap c).source := fun q hq => by
    rw [oldMap_source]
    exact notMem_small_disc c fun h' => disjoint_left.1 hdis h' (Or.inl hq)
  obtain ⟨hoff, hg0⟩ : innerPoint c S.coord t (u z) ∉
      circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) ∧
        g (innerPoint c S.coord t (u z)) = 0 := by
    rw [circleUnion_modelMultiDiagram]
    by_cases hnt : innerPoint c S.coord t (u z) ∈ (newMap c).target
    · have hes := (newMap c).map_target hnt
      have hea := (newMap c).right_inv hnt
      have hec : (newMap c).symm (innerPoint c S.coord t (u z)) ∉ crossNbhd 1 := fun h' =>
        hcr (hC.torusSum_eq_of_innerPoint (hsplit z) hes hea.symm ▸ h')
      refine ⟨?_, hea ▸ (hnew _ hes hec).trans h0⟩
      rintro (⟨q, hq, hqa⟩ | ⟨e, he, hqa⟩)
      · exact disjoint_left.1 hdis (coord_of_oldMap_eq_newMap c (hone q hq) hes
          (hqa.trans hea.symm)).1 (Or.inl hq)
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 he
        rw [← (newMap c).injOn (hnone i s) hes (hqa.trans hea.symm)] at hec
        exact hec (crossNbhd_mono (by norm_num) (hT i ⟨s, rfl⟩))
    · rcases hai with h' | ⟨q, ⟨hq, hq₀, -⟩, hqa⟩
      · exact absurd h' hnt
      rw [← hqa] at hnt ⊢
      have hqc : q ∉ (c.coord 0).source := fun h' => hnt (oldMap_mem_newMap_target c hq h')
      refine ⟨?_, (hold q (hreg q hq₀) hqc).trans h0⟩
      rintro (⟨q', hq', he⟩ | ⟨e, he, hqa⟩)
      · rw [(oldMap c).injOn (hone q' hq') hq he] at hq'
        exact disjoint_left.1 S.disjoint hq₀ (Or.inl hq')
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 he
        exact hnt (hqa ▸ (newMap c).map_source (hnone i s))
  exact hin hsplit _ hai hoff hg0 z hz ha

/-- **Triangles that are nowhere in the region of the neck are pairs.** -/
theorem IsNeckTriple.triangle_mem_target
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
    {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2}
    {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
    {ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ triangleModuli
      𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) K' ψ')
    (h0 : IsTriangleMultiplicity (S := (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)
      (oldMap c w) ψ' 0) (z : closedBall (0 : ℂ) 1) : u z ∈ Θ.target := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities ψ'
  have hoff : ∀ p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem), ∀ a k,
      p ∉ range ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve a k) := fun q hq a k =>
    (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle hq a k
  have hwo : w ∈ (oldMap c).source := by
    rw [oldMap_source]
    exact notMem_small_disc c fun h' => hws ((h.shrunk.mem_source w).1 h').1
  have hwD := oldMap_notMem_circleUnion (hc := hc) (hdis := hdis) T.isTorusSystem hwo
    (connectedComponentIn_subset _ _ hw)
  have hgw : g (oldMap c w) = 0 := (existsUnique_isTriangleMultiplicity (hoff _ hwD 0)
    (hoff _ hwD 1) (hoff _ hwD 2) ψ').unique (hg _ (hoff _ hwD 0) (hoff _ hwD 1) (hoff _ hwD 2)) h0
  have hext : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z => by
    rw [diskExtension, dif_pos z.2]
  obtain ⟨hW, hcls, hsm, heq⟩ := id hu
  refine h.mem_target_of_notMem hT hw hws (fun z hz => ?_)
    (fun p q hpq => eq_of_mem_connectedComponentIn hg hpq) hgw (fun p hp hp0 z hz hpz => ?_)
    (fun hs p hpi hpD hp0 z hz hpz => ?_) z
  · have hn : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2)
      (not_lt.1 fun h' => hz (mem_ball_zero_iff.2 h'))
    obtain ⟨-, -, -, h₀, h₁, h₂⟩ := hW
    rcases le_total 0 (z : ℂ).re with hre | hre
    · exact ⟨0, h₀ z hn hre⟩
    rcases le_total (z : ℂ).im 0 with him | him
    exacts [⟨1, h₁ z hn hre him⟩, ⟨2, h₂ z hn hre him⟩]
  · obtain ⟨-, hfin, hle⟩ := h.ncard_band_le hu hg (Or.inr hp)
    rw [hp0] at hle
    exact ((ncard_eq_zero hfin).1 (by omega)).subset ⟨hz, (hext z).symm ▸ hpz⟩
  · have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    have hU := (isOpen_innerSide c S.coord (t ^ 3)).inter (chartAt ℂ p).open_source
    subst hcls
    have hone : ∀ y ∈ ball (0 : ℂ) 1, p ∈ points (diskExtension u y) → IsSingleComponent
        (chartAt ℂ p) (innerSide c S.coord (t ^ 3) ∩ (chartAt ℂ p).source) (diskExtension u) y := by
      intro y hy hyp
      refine isSingleComponent_innerPoint (K := C) (χ := χ) (β := β) (g' := Δ'.metric) (J := K)
        (J' := K') ?_ (hext ⟨y, ball_subset_closedBall hy⟩ ▸ hs _) hat hU inter_subset_left
        inter_subset_right ⟨p, hyp, hpi, mem_chart_source ℂ p⟩
      filter_upwards [isOpen_ball.mem_nhds hy] with a ha
      exact ⟨(h.structure_ball ha).toIsNeckStructure,
        (hsm.contMDiffAt (isOpen_ball.mem_nhds ha)).mdifferentiableAt (by simp), heq a ha⟩
    obtain ⟨hfin, hle⟩ := finite_and_ncard_le_of_component
      (D := modelMultiDiagram D c hc hdis T.isTorusSystem) (V := ∅) isOpen_empty hat hU
      inter_subset_right ⟨hpi, mem_chart_source ℂ p⟩ hpD hW
      (hg p (hoff p hpD 0) (hoff p hpD 1) (hoff p hpD 2))
      (isHolomorphicIn_of_mem_triangleModuli hu fun _ _ _ hq => hq.elim)
      fun y hy hyp => Or.inr (hone y hy hyp)
    rw [hp0] at hle
    exact ((ncard_eq_zero hfin).1 (by omega)).subset ⟨hz, (hext z).symm ▸ hpz⟩

/-- **Discs that are nowhere in the region of the neck are pairs.** -/
theorem IsNeckTriple.disc_mem_target {i j : Fin 3} (hij : i < j)
    {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j)
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')
    (h0 : IsClassMultiplicity (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c w) φ' 0)
    (z : closedBall (0 : ℂ) 1) : u z ∈ Θ.target := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨g, hg⟩ := exists_isDomain φ'
  have hoff : ∀ p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem), ∀ a k,
      p ∉ range ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve a k) := fun q hq a k =>
    (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle hq a k
  have hwo : w ∈ (oldMap c).source := by
    rw [oldMap_source]
    exact notMem_small_disc c fun h' => hws ((h.shrunk.mem_source w).1 h').1
  have hwD := oldMap_notMem_circleUnion (hc := hc) (hdis := hdis) T.isTorusSystem hwo
    (connectedComponentIn_subset _ _ hw)
  have hgw : g (oldMap c w) = 0 := ((hg _ (mem_offCurves_of_notMem_circleUnion hwD) _).1 h0).symm
  have htime : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ball (0 : ℂ) 1 →
      ∃ s ∈ Pinch.openStrip, stripForm u s = u z := fun z hz => by
    refine ⟨Complex.equivRealProdCLM (stripInv z), ⟨⟨re_stripInv_pos (mem_ball_zero_iff.1 hz),
      re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩, mem_univ _⟩, ?_⟩
    rw [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply, StripDisc.stripMap_stripInv
      (fun h => by simp [h] at hz) (fun h => by simp [h] at hz), diskExtension, dif_pos z.2]
  obtain ⟨-, hW, hcls, -⟩ := id hu
  refine h.mem_target_of_notMem hT hw hws (fun z hz => ?_) (fun p q hpq => ?_) hgw
    (fun p hp hp0 z hz hpz => ?_) (fun hs p hpi hpD hp0 z hz hpz => ?_) z
  · have hn : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2)
      (not_lt.1 fun h' => hz (mem_ball_zero_iff.2 h'))
    rcases le_total 0 (z : ℂ).re with hre | hre
    exacts [⟨i, hW.2.2.1 z hn hre⟩, ⟨j, hW.2.2.2 z hn hre⟩]
  · have hcl := fun i k => (isCompact_range (((modelMultiDiagram D c hc hdis
      T.isTorusSystem).isCurveFamily_curve i).continuous k)).isClosed
    exact hg.eq_of_mem_connectedComponentIn (hcl i) (hcl j) (mem_offCurves_of_notMem_circleUnion
      (connectedComponentIn_nonempty_iff.1 ⟨p, hpq⟩)) (connectedComponentIn_mono q
        (fun a ha => mem_offCurves_of_notMem_circleUnion ha) hpq)
  · obtain ⟨s, hs, hsz⟩ := htime z hz
    obtain ⟨hfin, hle⟩ := h.ncard_disc_band_le hij hu hg (Or.inr hp)
    rw [hp0] at hle
    exact ((ncard_eq_zero hfin).1 (by omega)).subset ⟨hs, hsz ▸ hpz⟩
  · obtain ⟨s, hsS, hsz⟩ := htime z hz
    have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    have hU := (isOpen_innerSide c S.coord (t ^ 3)).inter (chartAt ℂ p).open_source
    have hone : ∀ y ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ∈ points (stripForm u y) →
        IsSingleComponent (chartAt ℂ p) (innerSide c S.coord (t ^ 3) ∩ (chartAt ℂ p).source)
          (stripForm u ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm y) := by
      intro y hy hyp
      have hyy : Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm y) = y :=
        Complex.equivRealProdCLM.apply_symm_apply y
      have hys : (stripForm u ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm y) ∈
          splitTuples c S.coord t D.d := by
        have hball := ball_subset_closedBall (StripDisc.stripMap_mem_ball
          (w := Complex.equivRealProdCLM.symm y) (by simpa using hy.1))
        rw [Function.comp_apply, hyy, StripDisc.stripForm_eq, diskExtension, dif_pos hball]
        exact hs _
      refine isSingleComponent_innerPoint (K := C) (χ := χ) (β := β) (g' := Δ'.metric)
        (J := fun w => J i j w.re) (J' := fun w => J' i j w.re) ?_ hys hat hU inter_subset_left
        inter_subset_right ⟨p, by rwa [Function.comp_apply, hyy], hpi, mem_chart_source ℂ p⟩
      filter_upwards [(Complex.equivRealProdCLM.continuous.isOpen_preimage _
        (isOpen_Ioo.prod isOpen_univ)).mem_nhds (x := Complex.equivRealProdCLM.symm y)
          (by rwa [mem_preimage, hyy])] with w hw
      exact ⟨(h.solvesAt_stripForm hij hu hw).1.toIsNeckStructure,
        (h.solvesAt_stripForm hij hu hw).2⟩
    obtain ⟨hfin, hle⟩ := finite_and_ncard_preimage_le_of_component (S := ModelSurface c) (V := ∅)
      isOpen_empty hat hU inter_subset_right ⟨hpi, mem_chart_source ℂ p⟩ (hoff p hpD i)
      (hoff p hpD j) ((hg p (mem_offCurves_of_notMem_circleUnion hpD) _).2 rfl) hW hcls
      (Bubble.IsHolomorphicIn.of_mem_moduliSpace (fun _ _ _ hq => hq.elim) hu)
      fun y hy hyp => Or.inr (hone y hy hyp)
    rw [hp0] at hle
    exact ((ncard_eq_zero hfin).1 (by omega)).subset ⟨hsS, hsz ▸ hpz⟩

end FurtherProofs.NeckTriangles

end
