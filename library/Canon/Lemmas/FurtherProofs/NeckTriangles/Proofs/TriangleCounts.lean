/-
How often the triangles of a long neck pass a point of the neck or a disc of the torus.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.ChartTimes
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeTuples
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkTimes
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelStructure
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ClassBounds

/-!
# Counts on the triangles of a long neck

The tuples on the edges of a holomorphic triangle of a long neck have no point in the neck.  The
triangle passes a point of the two bands of the neck, or of a disc of the torus about a marked
point, no more than its multiplicity there says.

## Main results

* `FurtherProofs.NeckTriangles.TripleSetup.isEdgeTuple`: the edges.
* `FurtherProofs.NeckTriangles.IsNeckTriple.ncard_band_le`: the points of the bands.
* `FurtherProofs.NeckTriangles.IsNeckTriple.ncard_mark_le`: the points of the discs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- A holomorphic triangle is holomorphic where its structures are the complex structure. -/
theorem isHolomorphicIn_of_mem_triangleModuli {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ}
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {a b c : Set (SymmetricProductSpace S d)} {x y v : SymmetricProductSpace S d}
    {ψ : TriangleClass a b c x y v} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ) {V : Set (SymmetricProductSpace S d)}
    (hI : ∀ z ∈ ball (0 : ℂ) 1, ∀ q ∈ V, ∀ ξ : Fin d → ℂ, K z q ξ = Complex.I • ξ) :
    Bubble.IsHolomorphicIn V u := by
  obtain ⟨-, -, hsm, heq⟩ := hu
  exact ⟨hsm, fun z hz hzV => (heq z hz).trans (hI z hz _ hzV _)⟩

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}

/-- The tuples of the tori of the model have one point on the circle of the torus and the others
outside the coordinate disc. -/
theorem TripleSetup.isEdgeTuple (S : TripleSetup Δ J K V T) {i : Fin 3}
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ torus (S := ModelSurface c)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)) :
    IsEdgeTuple c S.coord (range (T.circle i)) y := by
  have hr := range_comp_modelMultiDiagram hc hdis T.isTorusSystem i
  refine isEdgeTuple_of_mem_torus (d := D.d) (a := range ∘ (modelMultiDiagram D c hc hdis
    T.isTorusSystem).curve i) ?_ (fun m => ?_) hy
  · refine ((congrFun hr (Fin.last D.d)).trans (Fin.snoc_last _ _)).subset.trans
      (image_mono (subset_inter Subset.rfl ?_))
    rintro _ ⟨s, rfl⟩
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (T.isTorusSystem.notMem i s)
  · refine ((congrFun hr m.castSucc).trans (Fin.snoc_castSucc _ _ _)).subset.trans
      (image_mono ?_)
    rintro _ ⟨s, rfl⟩
    refine ⟨?_, disjoint_right.1 S.disjoint
      (Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨m, s, rfl⟩⟩))⟩
    rw [oldMap_source]
    exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 i m s)

variable {S : TripleSetup Δ J K V T} {B ρ t : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {χ : AngleTorus → ℝ} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

namespace IsNeckTriple

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)

include h

/-- The structures of the family in the open disc. -/
theorem structure_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IsMarkedStructure S.coord C χ O T.mark T.radius t c β Δ'.metric Θ (K z) (K' z) :=
  h.structure_family z ⟨ball_subset_closedBall hz, fun hv => by
    rcases hv with rfl | rfl | rfl <;> simp at hz⟩

variable {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
  {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2}
  {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
  {ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v'}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : u ∈ triangleModuli
    𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) K' ψ')
  {g : ModelSurface c → ℤ}
  (hg : HS.IsTriangleMultiplicities ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' g)

include hu hg

/-- **The points of the bands** are passed no more than the multiplicity there says. -/
theorem ncard_band_le {p : ModelSurface c}
    (hp : p ∈ neckBand c S.coord (t ^ 15) (t ^ 10) ∪ neckBand c S.coord (t ^ 4) 2) :
    p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) ∧
      {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.Finite ∧
      ({z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.ncard : ℤ) ≤ g p := by
  have hpD : p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) := by
    obtain ⟨q, ⟨hq, hqs, -⟩, rfl⟩ | ⟨q, ⟨hq, hqs, -⟩, rfl⟩ := hp <;>
    exact oldMap_notMem_circleUnion T.isTorusSystem hq
      (disjoint_left.1 (S.disjoint.mono_right subset_union_left) hqs)
  have hoff := fun a k => (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle hpD a k
  obtain ⟨hW, rfl, -, -⟩ := id hu
  exact ⟨hpD, finite_and_ncard_le_of_component
    (D := modelMultiDiagram D c hc hdis T.isTorusSystem)
    (V := {y | ∃ a ∈ points y,
      a ∈ neckBand c S.coord (t ^ 15) (t ^ 10) ∪ neckBand c S.coord (t ^ 4) 2})
    (Bubble.isOpen_setOf_exists_mem
      ((isOpen_neckBand _ _).union (isOpen_neckBand _ _)))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p) (chartAt ℂ p).open_source Subset.rfl
    (mem_chart_source ℂ p) hpD hW (hg p (hoff 0) (hoff 1) (hoff 2))
    (isHolomorphicIn_of_mem_triangleModuli hu fun z hz q hq ξ =>
      (h.structure_ball hz).eq_I_band q hq ξ) fun z hz hzp => Or.inl ⟨p, hzp, hp⟩⟩

omit hu hg in
/-- Near a marked point of the torus the structures of the family are the complex structure, unless
the tuple is split. -/
theorem eq_I_of_mem_torusDisc {i : Fin T.size} {R : ℝ} (hR : R ≤ T.radius) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∉ splitTuples c S.coord t D.d) (hyU : ∃ p ∈ points y, p ∈ torusDisc c (T.mark i) R)
    (ξ : Fin (D.d + 1) → ℂ) : K' z y ξ = Complex.I • ξ := by
  obtain ⟨_, hp, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩ := hyU
  exact (h.structure_ball hz).eq_I_mark y hy ⟨_, ⟨w, mem_iUnion.2 ⟨i, ball_subset_closedBall
    (ball_subset_ball hR hw)⟩, rfl⟩, hp⟩ ξ

/-- **The points of the discs** of the torus about the marked points are passed no more than the
multiplicity there says. -/
theorem ncard_mark_le {i : Fin T.size} {R : ℝ} (hR0 : 0 < R) (hR : R ≤ T.radius)
    (hRπ : R ≤ Real.pi) {p : ModelSurface c} (hp : p ∈ torusDisc c (T.mark i) R) :
    p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) ∧
      {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.Finite ∧
      ({z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.ncard : ℤ) ≤ g p := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hmark : ∀ w ∈ ball (T.mark i) R, AngleTorus.proj w ∈ markDiscs T.mark (2 * T.radius) :=
    fun w hw => ⟨w, mem_iUnion.2 ⟨i, ball_subset_closedBall
      (ball_subset_ball (by linarith [T.radius_pos]) hw)⟩, rfl⟩
  have hcross : ∀ w ∈ ball (T.mark i) R, AngleTorus.proj w ∈ crossNbhd 1 := fun w hw =>
    crossNbhd_mono (by norm_num) (T.markDiscs_subset (hmark w hw))
  have hpD : p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) := by
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hp
    exact newMap_notMem_circleUnion T (hmark w hw)
  have hoff := fun a k => (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle hpD a k
  obtain ⟨hUo, hUc, -⟩ := isOpen_torusDisc hc hR0 hRπ hcross
  have hUi : torusDisc c (T.mark i) R ⊆ innerSide c S.coord (t ^ 3) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact Or.inl ((newMap c).map_source (mem_newMap_source_crossNbhd hc (hcross w hw)).1)
  obtain ⟨hW, rfl, hsm, heq⟩ := id hu
  refine ⟨hpD, finite_and_ncard_le_of_component
    (D := modelMultiDiagram D c hc hdis T.isTorusSystem)
    (V := crowdedTuples c S.coord t D.d (torusDisc c (T.mark i) R)) (isOpen_crowdedTuples hUo)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (newMap c (AngleTorus.proj (T.mark i))))
    hUo hUc hp hpD hW (hg p (hoff 0) (hoff 1) (hoff 2))
    (isHolomorphicIn_of_mem_triangleModuli hu fun z hz q hq ξ =>
      (h.structure_ball hz).eq_I_of_mem_crowdedTuples
        (fun y hy hyU => h.eq_I_of_mem_torusDisc hR hz hy hyU) hq ξ)
    fun z hz hzp => (h.mem_crowdedTuples_or_mem_splitTuples hUi
      ⟨p, hzp, hp⟩).imp_right fun hs => ?_⟩
  refine isSingleComponent_innerPoint (K := C) (χ := χ) (β := β) (g' := Δ'.metric) (J := K)
    (J' := K') ?_ hs
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (newMap c (AngleTorus.proj (T.mark i))))
    hUo hUi hUc ⟨p, hzp, hp⟩
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact ⟨(h.structure_ball hw).toIsNeckStructure,
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt (by simp), heq w hw⟩

end IsNeckTriple

end FurtherProofs.NeckTriangles

end
