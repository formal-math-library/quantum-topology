/-
How often the discs of a long neck pass a point of the neck or a disc of the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.DiscClasses
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleCounts

/-!
# Counts on the discs of a long neck

A holomorphic disc of the model of a stabilised triple solves on the strip the equations of the
structures of the neck.  It passes a point of the two bands of the neck, or of a disc of the torus
about a marked point, no more than its multiplicity there says.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.isStripSolution_stripForm`: the disc on the strip.
* `FurtherProofs.NeckTriangles.IsNeckTriple.ncard_disc_band_le`: the points of the bands.
* `FurtherProofs.NeckTriangles.IsNeckTriple.ncard_disc_mark_le`: the points of the discs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}
  {S : TripleSetup Δ J K V T} {B ρ t : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {χ : AngleTorus → ℝ} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

namespace IsNeckTriple

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) {i j : Fin 3} (hij : i < j)
  {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
  {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j)
    (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
    (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')

include h hij hu

/-- A disc of the model solves the equation of its path on the strip. -/
theorem isStripSolution_stripForm :
    IsStripSolution (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (fun z => J' i j z.1) univ (stripForm u) :=
  (exists_strip_facts (D := (modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne)
    (Δ'.pairData i j hij.ne) (h.path i j hij) hu).1

/-- At each point of the open strip the structures are those of the neck and the equation holds. -/
theorem solvesAt_stripForm {w : ℂ} (hw : Complex.equivRealProdCLM w ∈ Pinch.openStrip) :
    IsMarkedStructure S.coord C χ O T.mark T.radius t c β Δ'.metric Θ (J i j w.re) (J' i j w.re) ∧
      SolvesAt (J' i j w.re) (stripForm u ∘ Complex.equivRealProdCLM) w :=
  ⟨h.structure_path i j hij w.re (Ioo_subset_Icc_self hw.1),
    solvesAt_of_isStripSolution (h.isStripSolution_stripForm hij hu) ⟨mem_univ _, hw⟩ fun ξ =>
      (Δ'.pairData i j hij.ne).sq_apply_of_isPath (h.path i j hij) _ (Ioo_subset_Icc_self hw.1) _ ξ⟩

variable {g : ModelSurface c → ℤ}
  (hg : IsDomain (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
    (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' g)

include hg

/-- **The points of the bands** are passed no more than the multiplicity there says. -/
theorem ncard_disc_band_le {p : ModelSurface c}
    (hp : p ∈ neckBand c S.coord (t ^ 15) (t ^ 10) ∪ neckBand c S.coord (t ^ 4) 2) :
    {z ∈ Pinch.openStrip | p ∈ points (stripForm u z)}.Finite ∧
      ({z ∈ Pinch.openStrip | p ∈ points (stripForm u z)}.ncard : ℤ) ≤ g p := by
  have hpD : p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) := by
    obtain ⟨q, ⟨hq, hqs, -⟩, rfl⟩ | ⟨q, ⟨hq, hqs, -⟩, rfl⟩ := hp <;>
    exact oldMap_notMem_circleUnion T.isTorusSystem hq
      (disjoint_left.1 (S.disjoint.mono_right subset_union_left) hqs)
  have hoff := fun a k => (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle hpD a k
  obtain ⟨-, hW, hcls, -⟩ := id hu
  exact finite_and_ncard_preimage_le_of_component (S := ModelSurface c)
    (V := {y | ∃ a ∈ points y,
      a ∈ neckBand c S.coord (t ^ 15) (t ^ 10) ∪ neckBand c S.coord (t ^ 4) 2})
    (Bubble.isOpen_setOf_exists_mem ((isOpen_neckBand _ _).union (isOpen_neckBand _ _)))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p) (chartAt ℂ p).open_source
    Subset.rfl (mem_chart_source ℂ p) (hoff i) (hoff j)
    ((hg p (mem_offCurves_of_notMem_circleUnion hpD) _).2 rfl) hW hcls
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace
      (fun s hs q hq ξ => (h.structure_path i j hij s hs).eq_I_band q hq ξ) hu)
    fun z hz hzp => Or.inl ⟨p, hzp, hp⟩

omit hu hg in
/-- Near a marked point of the torus the structures of the path are the complex structure, unless
the tuple is split. -/
theorem path_eq_I_of_mem_torusDisc {a : Fin T.size} {R : ℝ} (hR : R ≤ T.radius) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∉ splitTuples c S.coord t D.d) (hyU : ∃ p ∈ points y, p ∈ torusDisc c (T.mark a) R)
    (ξ : Fin (D.d + 1) → ℂ) : J' i j s y ξ = Complex.I • ξ := by
  obtain ⟨_, hp, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩ := hyU
  exact (h.structure_path i j hij s hs).eq_I_mark y hy ⟨_, ⟨w, mem_iUnion.2 ⟨a,
    ball_subset_closedBall (ball_subset_ball hR hw)⟩, rfl⟩, hp⟩ ξ

/-- **The points of the discs** of the torus about the marked points are passed no more than the
multiplicity there says. -/
theorem ncard_disc_mark_le {a : Fin T.size} {R : ℝ} (hR0 : 0 < R) (hR : R ≤ T.radius)
    (hRπ : R ≤ Real.pi) {p : ModelSurface c} (hp : p ∈ torusDisc c (T.mark a) R) :
    {z ∈ Pinch.openStrip | p ∈ points (stripForm u z)}.Finite ∧
      ({z ∈ Pinch.openStrip | p ∈ points (stripForm u z)}.ncard : ℤ) ≤ g p := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hmark : ∀ w ∈ ball (T.mark a) R, AngleTorus.proj w ∈ markDiscs T.mark (2 * T.radius) :=
    fun w hw => ⟨w, mem_iUnion.2 ⟨a, ball_subset_closedBall
      (ball_subset_ball (by linarith [T.radius_pos]) hw)⟩, rfl⟩
  have hcross : ∀ w ∈ ball (T.mark a) R, AngleTorus.proj w ∈ crossNbhd 1 := fun w hw =>
    crossNbhd_mono (by norm_num) (T.markDiscs_subset (hmark w hw))
  have hpD : p ∉ circleUnion (modelMultiDiagram D c hc hdis T.isTorusSystem) := by
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hp
    exact newMap_notMem_circleUnion T (hmark w hw)
  have hoff := fun a k => (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle hpD a k
  obtain ⟨hUo, hUc, -⟩ := isOpen_torusDisc hc hR0 hRπ hcross
  have hUi : torusDisc c (T.mark a) R ⊆ innerSide c S.coord (t ^ 3) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact Or.inl ((newMap c).map_source (mem_newMap_source_crossNbhd hc (hcross w hw)).1)
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (newMap c (AngleTorus.proj (T.mark a)))
  obtain ⟨-, hW, hcls, -⟩ := id hu
  refine finite_and_ncard_preimage_le_of_component (S := ModelSurface c)
    (V := crowdedTuples c S.coord t D.d (torusDisc c (T.mark a) R)) (isOpen_crowdedTuples hUo)
    hat hUo hUc hp (hoff i) (hoff j) ((hg p (mem_offCurves_of_notMem_circleUnion hpD) _).2 rfl) hW
    hcls (Bubble.IsHolomorphicIn.of_mem_moduliSpace (fun s hs q hq ξ =>
      (h.structure_path i j hij s hs).eq_I_of_mem_crowdedTuples
        (fun y hy hyU => h.path_eq_I_of_mem_torusDisc hij hR hs hy hyU) hq ξ) hu)
    fun z hz hzp => (h.mem_crowdedTuples_or_mem_splitTuples hUi ⟨p, hzp, hp⟩).imp_right fun hs => ?_
  have hzz : Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm z) = z :=
    Complex.equivRealProdCLM.apply_symm_apply z
  refine isSingleComponent_innerPoint (K := C) (χ := χ) (β := β) (g' := Δ'.metric)
    (J := fun w => J i j w.re) (J' := fun w => J' i j w.re) ?_ (by rwa [Function.comp_apply, hzz])
    hat hUo hUi hUc ⟨p, by rwa [Function.comp_apply, hzz], hp⟩
  filter_upwards [(Complex.equivRealProdCLM.continuous.isOpen_preimage _
    (isOpen_Ioo.prod isOpen_univ)).mem_nhds (x := Complex.equivRealProdCLM.symm z)
      (by rwa [mem_preimage, hzz])] with w hw
  exact ⟨(h.solvesAt_stripForm hij hu hw).1.toIsNeckStructure, (h.solvesAt_stripForm hij hu hw).2⟩

end IsNeckTriple

end FurtherProofs.NeckTriangles

end
