/-
The sum in the torus along the discs of a long neck.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Tori
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelCorners
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.DiscCounts
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.StripSquares
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinAreas

/-!
# The sum along a disc of a long neck

Along a holomorphic disc of the model of a stabilised triple the sum in the torus is a disc of the
torus between the points of the corners.  When the multiplicities are bounded so is the area, and
the sum has a lift to the plane whose Dirichlet integral is twice the area that its edges enclose,
up to a multiple of the parameter.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.isWhitneyDisk_sum`: the disc of the torus.
* `FurtherProofs.NeckTriangles.IsNeckTriple.exists_disc_lift`: the lift.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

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

/-- A corner of the model over a generator and a point of the torus. -/
theorem TripleSetup.isEdgeTuple_corner (S : TripleSetup Δ J K V T) {i j : Fin 3}
    {x : D.Generator i j} {e : AngleTorus}
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    (hx' : x'.1 = gluePoint (oldMap c) (x.1, newMap c e)) : IsEdgeTuple c S.coord {e} x'.1 := by
  obtain ⟨s, rfl⟩ := mem_range_of_gluePoint_mem_torus T.isTorusSystem x.2.1 (hx' ▸ x'.2.1)
  refine ⟨_, rfl, ?_, points x.1, fun a ha => ⟨?_, S.notMem_source_of_mem_torus x.2.1 a ha⟩, ?_⟩
  · rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (T.isTorusSystem.notMem i s)
  · obtain ⟨p, hp, hpx⟩ := x.2.1
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hpx ▸ ha)
    obtain ⟨r, hr⟩ := hp k
    rw [oldMap_source]
    exact notMem_small_disc c (hr ▸ (curve_notMem_coord_source hdis).1 i k r)
  · rw [hx', points_gluePoint]

namespace IsNeckTriple

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)

include h

/-- The map whose sum is taken is smooth. -/
theorem contMDiff_pinchMap :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pinchMap c (neckFunction S.coord β (t ^ 20))) :=
  (h.shrunk.isPinchFunction h.cutoff (h.toIsNeckCoordinate.four_mul_le_pow (by norm_num))).contMDiff

/-- **The sum along a disc**: it is a disc of the torus between the points of the corners. -/
theorem isWhitneyDisk_sum {i j : Fin 3} {x y : D.Generator i j} {e e' : AngleTorus}
    {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    (hx' : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (hy' : y'.1 = gluePoint (oldMap c) (y.1, newMap c e'))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : IsWhitneyDisk
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 u) :
    IsWhitneyDisk (range (T.circle i)) (range (T.circle j)) e e'
      ((⟨_, continuous_torusSum h.contMDiff_pinchMap.continuous⟩ :
        C(SymmetricProductSpace (ModelSurface c) (D.d + 1), AngleTorus)).comp u) :=
  have hC := h.toIsNeckCoordinate
  ⟨fun z hz => (congrArg _ (hu.1 z hz)).trans ((S.isEdgeTuple_corner hx').torusSum_mem hC),
    fun z hz => (congrArg _ (hu.2.1 z hz)).trans ((S.isEdgeTuple_corner hy').torusSum_mem hC),
    fun z hz h0 => (S.isEdgeTuple (hu.2.2.1 z hz h0)).torusSum_mem hC,
    fun z hz h0 => (S.isEdgeTuple (hu.2.2.2 z hz h0)).torusSum_mem hC⟩

variable {i j : Fin 3} (hij : i < j)
  {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
  {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j)
    (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
    (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')
  {g : ModelSurface c → ℤ}
  (hg : IsDomain (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
    (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' g) {M : ℕ}
  (hM : ∀ p ∈ offCurves (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
    (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j), g p ≤ M)

include hij hu hg hM

/-- **The area** is at most `C` times a bound on the multiplicities. -/
theorem disc_area_le : ∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip,
    ENNReal.ofReal (areaDensity Δ'.metric (stripForm u ∘ Complex.equivRealProdCLM) z) ≤ C * M :=
  lintegral_areaDensity_strip_le
    (D := (modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne)
    (A := Δ'.pairData i j hij.ne) (h.path i j hij) h.area_le hu
    fun p hp n hn => (hg p hp n).1 hn ▸ hM p hp

/-- **The lift.**  Its Dirichlet integral is small, unless the index of the disc of the torus is
one, and small off the band about the real axis anyway. -/
theorem exists_disc_lift {b : ℝ} (hb : 0 < b) (hT : T.HasSmallBigons b) {x y : D.Generator i j}
    {e e' : AngleTorus} (hx' : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (hy' : y'.1 = gluePoint (oldMap c) (y.1, newMap c e')) :
    ∃ L : C(closedBall (0 : ℂ) 1, ℂ),
      (∀ z, AngleTorus.proj (L z) =
        torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (u z)) ∧
      (∃ E : Set (ℝ × ℝ), E.Countable ∧
        ∀ z ∈ Pinch.openStrip, z ∉ E → DifferentiableAt ℝ (stripForm L) z) ∧
      ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength (stripForm L) z) ≤
        ENNReal.ofReal (C * t * (C * M) + if T.discIndex i j e e' ≤ 0 then 0 else 2 * b) ∧
      ∫⁻ z in Pinch.openStrip ∩ {z | 2 * b ≤ |(stripForm L z).im|},
        ENNReal.ofReal (Pinch.sqLength (stripForm L) z) ≤ ENNReal.ofReal (C * t * (C * M)) := by
  obtain ⟨a, ha0, hab, hbig⟩ := hT i j hij
  obtain ⟨hidx, L, hL, hedge⟩ := hbig (h.isWhitneyDisk_sum hx' hy' hu.2.1)
  have ht := h.pos
  obtain ⟨E, hEf, hEO, hEs, -, h1, h2⟩ := exists_lift_bounds
    (D := (modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne)
    (Δ'.pairData i j hij.ne) (h.path i j hij) h.contMDiff_pinchMap (C := C * t) (by positivity)
    (fun s hs => (h.structure_path i j hij s hs).sum_dbar) hu (N := C * M)
    ((h.disc_area_le hij hu hg hM).trans (by push_cast; rfl)) (L := L) hL hb hedge
  push_cast at h1 h2
  refine ⟨L, hL, ⟨E, hEf.countable, fun z hz hzE => ?_⟩,
    h1.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)), h2⟩
  · have hn : Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ ∈ 𝓝 z := inter_mem
      (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)) (hEf.isClosed.isOpen_compl.mem_nhds hzE)
    exact (hEs.contDiffAt hn).differentiableAt (by simp)
  · split_ifs with h0
    · have : (T.discIndex i j e e' : ℝ) ≤ 0 := by exact_mod_cast h0
      nlinarith
    · have : (T.discIndex i j e e' : ℝ) ≤ 1 := by exact_mod_cast hidx
      nlinarith

end IsNeckTriple

end FurtherProofs.NeckTriangles

end
