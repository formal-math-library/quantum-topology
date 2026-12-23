/-
Moving the parametrisation of a triangulation inside its tetrahedra.
-/
import Canon.Lemmas.EulerStructure.Vect.SingularField
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Coordinates

/-!
# Moves inside the tetrahedra

The coordinates of the tetrahedra of a `C¹` triangulation can be changed by `C¹` maps of the closed
tetrahedron onto itself that fix its boundary.  The result is again a `C¹` triangulation with the
same simplices, and it agrees with the first one on all triangles.

## Main definitions

* `FurtherNotions.DualGraph.IsCellMove`: the maps.

## Main results

* `FurtherNotions.DualGraph.exists_homeomorph_cellPoint`: the new triangulation.
-/

open Set Filter Function AbstractSimplicialComplex FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.DualGraph

/-- The map `e` is a `C¹` diffeomorphism of the closed tetrahedron which fixes its boundary. -/
structure IsCellMove (e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 e closedCell
  bijOn : BijOn e closedCell closedCell
  eq_self : ∀ z ∈ closedCell, z ∉ openCell → e z = z
  injective : ∀ z ∈ closedCell, Injective (fderivWithin ℝ e closedCell z)

/-- Inner points of the tetrahedron stay inside. -/
theorem IsCellMove.mem_openCell {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (he : IsCellMove e) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ openCell) : e z ∈ openCell := by
  by_contra h
  have h1 := he.bijOn.mapsTo (openCell_subset hz)
  exact h ((he.bijOn.injOn h1 (openCell_subset hz) (he.eq_self _ h1 h)).symm ▸ hz)

/-- Bijections of the space that move only points inside the tetrahedron. -/
theorem isCellMove_of_bijective {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (he : ContDiffOn ℝ 1 e closedCell)
    (hb : Bijective e) (h : ∀ z, z ∉ openCell → e z = z)
    (hd : ∀ z ∈ closedCell, Injective (fderivWithin ℝ e closedCell z)) : IsCellMove e := by
  have hin : ∀ z ∈ openCell, e z ∈ openCell := fun z hz => by
    by_contra h1
    exact h1 ((hb.1 (h _ h1)).symm ▸ hz)
  refine ⟨he, ⟨fun z hz => ?_, hb.1.injOn, fun z hz => ?_⟩, fun z _ => h z, hd⟩
  · by_cases h1 : z ∈ openCell
    · exact openCell_subset (hin z h1)
    · rwa [h z h1]
  · obtain ⟨w, rfl⟩ := hb.2 z
    by_cases h1 : w ∈ openCell
    · exact ⟨w, openCell_subset h1, rfl⟩
    · exact ⟨w, h w h1 ▸ hz, rfl⟩

/-- Moves can be composed. -/
theorem IsCellMove.comp {e e' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (he : IsCellMove e) (he' : IsCellMove e') :
    IsCellMove (e ∘ e') := by
  refine ⟨he.contDiffOn.comp he'.contDiffOn he'.bijOn.mapsTo, he.bijOn.comp he'.bijOn,
    fun z hz h => ?_, fun z hz => ?_⟩
  · rw [comp_apply, he'.eq_self z hz h, he.eq_self z hz h]
  · rw [fderivWithin_comp z
      ((he.contDiffOn _ (he'.bijOn.mapsTo hz)).differentiableWithinAt one_ne_zero)
      ((he'.contDiffOn z hz).differentiableWithinAt one_ne_zero) he'.bijOn.mapsTo
      (uniqueDiffOn_closedCell z hz)]
    exact (he.injective _ (he'.bijOn.mapsTo hz)).comp (he'.injective z hz)

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}

/-- A point with positive coordinates at a tetrahedron lies in no other one. -/
theorem eq_of_mem_cellInterior {s s' : T.Simplex 3} {x : M} (hx : x ∈ cellInterior s)
    (hx' : x ∈ T.simplex s'.1) : s = s' := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
    (le_of_eq (s'.2.2.trans s.2.2.symm)))
  obtain ⟨j, rfl⟩ : v ∈ Set.range s.vertex := by
    show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
    rw [Finset.range_orderEmbOfFin]
    exact hv
  exact EulerVect.mem_simplex_iff_carrier_subset.1 hx' (EulerVect.mem_carrier.2 (hx j).ne')

/-- The points of a tetrahedron at which one of its coordinates vanishes. -/
theorem cellCoord_notMem_openCell {s : T.Simplex 3} {x : M} (hx : x ∈ T.simplex s.1)
    (h : x ∉ cellInterior s) : cellCoord T s x ∉ openCell := fun h1 => h fun j => by
  have h2 := h1 j
  rwa [bary_cellCoord hx] at h2

variable [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
  [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- Every point lies in a tetrahedron. -/
theorem exists_mem_simplex (T : TriangulationB M) (x : M) :
    ∃ s : T.Simplex 3, x ∈ T.simplex s.1 := by
  obtain ⟨q, hqT, hq, hq4⟩ := T.exists_tetrahedron_superset
    (EulerVect.carrier_mem_faces (T := T) x)
  exact ⟨⟨q, hqT, hq4⟩, EulerVect.mem_simplex_iff_carrier_subset.2 hq⟩

/-- Maps of the tetrahedra that fix their boundaries give a homeomorphism of the manifold. -/
theorem exists_homeomorph_of_isCellMove (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    {e : T.Simplex 3 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (he : ∀ s, IsCellMove (e s)) :
    ∃ g : M ≃ₜ M, ∀ s, ∀ x ∈ T.simplex s.1, g x = cellPoint T s (e s (cellCoord T s x)) := by
  choose σ hσ using exists_mem_simplex T
  let g : M → M := fun x => cellPoint T (σ x) (e (σ x) (cellCoord T (σ x) x))
  have hfix : ∀ s, ∀ x ∈ T.simplex s.1, x ∉ cellInterior s →
      cellPoint T s (e s (cellCoord T s x)) = x := fun s x hx h => by
    rw [(he s).eq_self _ (cellCoord_mem hx) (cellCoord_notMem_openCell hx h),
      cellPoint_cellCoord hx]
  have hg : ∀ s, ∀ x ∈ T.simplex s.1, g x = cellPoint T s (e s (cellCoord T s x)) :=
    fun s x hx => by
      by_cases h : x ∈ cellInterior s
      · obtain rfl := eq_of_mem_cellInterior h (hσ x)
        rfl
      · have h1 : x ∉ cellInterior (σ x) := fun h1 =>
          h ((eq_of_mem_cellInterior h1 hx) ▸ h1)
        exact (hfix _ x (hσ x) h1).trans (hfix s x hx h).symm
  have hmem : ∀ s : T.Simplex 3, ∀ x ∈ T.simplex s.1, g x ∈ T.simplex s.1 := fun s x hx =>
    hg s x hx ▸ cellPoint_mem s _
  have hint : ∀ s, ∀ x ∈ cellInterior s, g x ∈ cellInterior s := fun s x hx => by
    rw [hg s x (cellInterior_subset s hx)]
    exact cellPoint_mem_cellInterior s ((he s).mem_openCell (cellCoord_mem_openCell hx))
  have hinj : Injective g := fun x y hxy => by
    have key : ∀ x y, g x = g y → x ∈ cellInterior (σ x) → x = y := fun x y hxy hx => by
      have hy : y ∈ T.simplex (σ x).1 := by
        have h1 : σ x = σ y := eq_of_mem_cellInterior (hxy ▸ hint _ x hx) (hmem _ y (hσ y))
        exact h1 ▸ hσ y
      have h2 := congrArg (cellCoord T (σ x)) hxy
      rw [hg _ x (hσ x), hg _ y hy,
        cellCoord_cellPoint _ ((he _).bijOn.mapsTo (cellCoord_mem (hσ x))),
        cellCoord_cellPoint _ ((he _).bijOn.mapsTo (cellCoord_mem hy))] at h2
      rw [← cellPoint_cellCoord (hσ x), ← cellPoint_cellCoord hy,
        (he _).bijOn.injOn (cellCoord_mem (hσ x)) (cellCoord_mem hy) h2]
    by_cases hx : x ∈ cellInterior (σ x)
    · exact key x y hxy hx
    by_cases hy : y ∈ cellInterior (σ y)
    · exact (key y x hxy.symm hy).symm
    rw [← hfix _ x (hσ x) hx, ← hfix _ y (hσ y) hy]
    exact hxy
  have hsurj : Surjective g := fun y => by
    obtain ⟨z, hz, hzy⟩ := (he (σ y)).bijOn.surjOn (cellCoord_mem (hσ y))
    refine ⟨cellPoint T (σ y) z, ?_⟩
    rw [hg _ _ (cellPoint_mem _ z), cellCoord_cellPoint _ hz, hzy, cellPoint_cellCoord (hσ y)]
  have hcont : Continuous g := by
    refine (locallyFinite_of_finite fun s : T.Simplex 3 => T.simplex s.1).continuous
      (eq_univ_of_forall fun x => mem_iUnion.2 ⟨σ x, hσ x⟩) (fun s => ?_) fun s => ?_
    · exact (EulerVect.isClosed_simplex s.1)
    · refine ContinuousOn.congr ?_ (hg s)
      exact (contMDiffOn_cellPoint hT s).1.continuousOn.comp
        ((he s).contDiffOn.continuousOn.comp (continuous_cellCoord s).continuousOn
          fun x hx => cellCoord_mem hx) fun x hx => (he s).bijOn.mapsTo (cellCoord_mem hx)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩), hg⟩

/-- The coordinates of a point of the realisation at the last three vertices of a tetrahedron. -/
def cellProj (s : T.Simplex 3) : (Fin T.numVertices → ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  lastThree.comp (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (s.vertex j))

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- They are the coordinates of its image. -/
theorem cellCoord_toHomeomorph (s : T.Simplex 3) (y : T.complex.stdRealization) :
    cellCoord T s (T.toHomeomorph y) = cellProj s y := by
  have h : DefectTQFT.coordinates T (T.toHomeomorph y) = y := EulerVect.coords_toHomeomorph y
  rw [cellCoord, h]
  rfl

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The coordinates at a tetrahedron have one point with given values. -/
theorem cellProj_cellLin (s : T.Simplex 3) (l : Fin 4 → ℝ) :
    cellProj s (cellLin s l) = lastThree l := by
  refine congrArg lastThree (funext fun j => ?_)
  show cellLin s l (s.vertex j) = l j
  rw [cellLin, LinearMap.coe_toContinuousLinearMap', FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_single j (fun i hi hne => absurd
      (s.vertex.injective (Finset.mem_filter.1 hi).2) hne) (by simp)]

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- A vector that vanishes off the tetrahedron is given by its values there. -/
theorem cellLin_comp_vertex (s : T.Simplex 3) {v : Fin T.numVertices → ℝ}
    (hv : ∀ i, i ∉ s.1 → v i = 0) : cellLin s (fun j => v (s.vertex j)) = v := by
  refine funext fun i => ?_
  rw [cellLin, LinearMap.coe_toContinuousLinearMap', FunOnFinite.linearMap_apply_apply]
  by_cases hi : i ∈ s.1
  · obtain ⟨j, rfl⟩ : i ∈ Set.range s.vertex := by
      show i ∈ Set.range (s.1.orderEmbOfFin s.2.2)
      rw [Finset.range_orderEmbOfFin]
      exact hi
    exact Finset.sum_eq_single j (fun i hi hne => absurd
      (s.vertex.injective (Finset.mem_filter.1 hi).2) hne) (by simp)
  · rw [hv i hi]
    refine Finset.sum_eq_zero fun j hj => absurd ?_ hi
    exact (Finset.mem_filter.1 hj).2 ▸ Finset.orderEmbOfFin_mem s.1 s.2.2 j

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The points of a tetrahedron have their coordinates in the closed one. -/
theorem cellProj_mem (s : T.Simplex 3) {y : Fin T.numVertices → ℝ} (hy : y ∈ closedFace s.1) :
    bary (cellProj s y) = (fun j => y (s.vertex j)) ∧ cellProj s y ∈ closedCell := by
  have h : bary (cellProj s y) = fun j => y (s.vertex j) := by
    refine bary_lastThree ?_
    show ∑ j, y (s.vertex j) = 1
    rw [← hy.1.2]
    show ∑ j, y (s.1.orderEmbOfFin s.2.2 j) = _
    rw [← Finset.sum_image (f := y)
      (fun _ _ _ _ e => (s.1.orderEmbOfFin s.2.2).injective e), Finset.image_orderEmbOfFin_univ]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hy.2 v hv
  exact ⟨h, fun j => h ▸ hy.1.1 _⟩

/-- The point with given coordinates at a tetrahedron. -/
def cellIncl (s : T.Simplex 3) (z : ℝ × ℝ × ℝ) : Fin T.numVertices → ℝ :=
  cellLin s (bary z)

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- It lies in the tetrahedron. -/
theorem cellIncl_mem (s : T.Simplex 3) {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) :
    cellIncl s z ∈ closedFace s.1 := by
  have h := map_mem_closedFace s.vertex (fun j => Finset.orderEmbOfFin_mem s.1 s.2.2 j)
    ⟨bary z, bary_mem_stdSimplex hz⟩
  rwa [stdSimplex.map_coe] at h

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- Its coordinates are the given ones. -/
theorem cellProj_cellIncl (s : T.Simplex 3) (z : ℝ × ℝ × ℝ) : cellProj s (cellIncl s z) = z :=
  (cellProj_cellLin s _).trans (lastThree_bary z)

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The coordinates determine the points of a tetrahedron. -/
theorem cellIncl_cellProj (s : T.Simplex 3) {y : Fin T.numVertices → ℝ} (hy : y ∈ closedFace s.1) :
    cellIncl s (cellProj s y) = y := by
  rw [cellIncl, (cellProj_mem s hy).1, cellLin_comp_vertex s hy.2]

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The derivative along a tetrahedron. -/
theorem hasMFDerivWithinAt_comp_cellIncl (s : T.Simplex 3) {f : (Fin T.numVertices → ℝ) → M}
    {z : ℝ × ℝ × ℝ} {L : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡∂ (2 + 1)) f (closedFace s.1)
      (cellIncl s z) L) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (f ∘ cellIncl s) closedCell z
      (L.comp ((cellLin s).comp rate) : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) :=
  have h : HasFDerivAt (cellIncl s) ((cellLin s).comp rate) z :=
    (cellLin s).hasFDerivAt.comp z (hasFDerivAt_bary z)
  hL.comp z h.hasMFDerivAt.hasMFDerivWithinAt fun _ => cellIncl_mem s

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- Derivatives within the closed tetrahedron are unique. -/
theorem eq_of_hasMFDerivWithinAt {f f' : ℝ × ℝ × ℝ → M} (h : f = f') {z : ℝ × ℝ × ℝ}
    (hz : z ∈ closedCell) {L L' : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f closedCell z L)
    (hL' : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f' closedCell z L') : L = L' := by
  subst h
  exact (uniqueDiffOn_closedCell z hz).uniqueMDiffWithinAt.eq hL hL'

omit [T2Space M] [CompactSpace M] in
/-- The derivative of a moved tetrahedron. -/
theorem hasMFDerivWithinAt_cellPoint_comp (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (s : T.Simplex 3) {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (he : IsCellMove e) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ closedCell) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (cellPoint T s ∘ e) closedCell z
      ((cellFrame T s (e z)).comp (fderivWithin ℝ e closedCell z) :
        (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) :=
  have h : HasFDerivWithinAt e (fderivWithin ℝ e closedCell z) closedCell z :=
    ((he.contDiffOn z hz).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  (hasMFDerivWithinAt_cellPoint hT s (he.bijOn.mapsTo hz)).comp z h.hasMFDerivWithinAt
    he.bijOn.mapsTo

omit [T2Space M] [CompactSpace M] in
/-- A moved tetrahedron is again parametrised with an injective differential. -/
theorem eq_zero_of_hasMFDerivWithinAt_cellPoint (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (s : T.Simplex 3) {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (he : IsCellMove e)
    {y : Fin T.numVertices → ℝ} (hy : y ∈ closedFace s.1)
    {L : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡∂ (2 + 1))
      (fun y => cellPoint T s (e (cellProj s y))) (closedFace s.1) y L)
    {v : Fin T.numVertices → ℝ} (hv : ∀ i, i ∉ s.1 → v i = 0) (hv0 : ∑ i, v i = 0)
    (hLv : L v = 0) : v = 0 := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ closedCell, cellIncl s z = y :=
    ⟨_, (cellProj_mem s hy).2, cellIncl_cellProj s hy⟩
  have h3 : (fun y => cellPoint T s (e (cellProj s y))) ∘ cellIncl s = cellPoint T s ∘ e :=
    funext fun z => congrArg (fun z => cellPoint T s (e z)) (cellProj_cellIncl s z)
  have h4 := eq_of_hasMFDerivWithinAt h3 hz (hasMFDerivWithinAt_comp_cellIncl s hL)
    (hasMFDerivWithinAt_cellPoint_comp hT s he hz)
  have h5 : v = cellLin s (rate (lastThree fun j => v (s.vertex j))) := by
    rw [rate_lastThree, cellLin_comp_vertex s hv]
    show ∑ j, v (s.1.orderEmbOfFin s.2.2 j) = 0
    rw [← Finset.sum_image (f := v)
      (fun _ _ _ _ e => (s.1.orderEmbOfFin s.2.2).injective e), Finset.image_orderEmbOfFin_univ,
      ← hv0]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ => hv i
  have h6 := DFunLike.congr_fun h4 (lastThree fun j => v (s.vertex j))
  have h7 : fderivWithin ℝ e closedCell z (lastThree fun j => v (s.vertex j)) = 0 := by
    refine (bijective_cellFrame hT s (he.bijOn.mapsTo hz)).1 ((h6.symm.trans ?_).trans
      (map_zero _).symm)
    show L (cellLin s (rate _)) = 0
    rw [← h5, hLv]
  rw [h5, he.injective z hz (h7.trans (map_zero _).symm), map_zero, map_zero]

omit [T2Space M] [CompactSpace M] in
/-- A moved tetrahedron is of class `C¹`. -/
theorem contMDiffOn_cellPoint_cellProj (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3)
    {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (he : IsCellMove e) :
    ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡∂ (2 + 1)) 1
      (fun y => cellPoint T s (e (cellProj s y))) (closedFace s.1) :=
  (contMDiffOn_cellPoint hT s).1.comp (he.contDiffOn.contMDiffOn.comp
    (cellProj s).contDiff.contMDiff.contMDiffOn fun _ hy => (cellProj_mem s hy).2)
    fun _ hy => he.bijOn.mapsTo (cellProj_mem s hy).2

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- The homeomorphism fixes the points of the triangles. -/
theorem eq_self_of_card_lt {e : T.Simplex 3 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (he : ∀ s, IsCellMove (e s))
    {g : M ≃ₜ M} (hg : ∀ s, ∀ x ∈ T.simplex s.1, g x = cellPoint T s (e s (cellCoord T s x)))
    {σ : Finset (Fin T.numVertices)} (hσ : σ.card < 4) {y : T.complex.stdRealization}
    (hy : (y : Fin T.numVertices → ℝ) ∈ closedFace σ) :
    g (T.toHomeomorph y) = T.toHomeomorph y := by
  obtain ⟨s, hs⟩ := exists_mem_simplex T (T.toHomeomorph y)
  have h : T.toHomeomorph y ∉ cellInterior s := fun h => by
    have h1 : s.1 ⊆ σ := fun v hv => by
      by_contra h2
      obtain ⟨j, rfl⟩ : v ∈ Set.range s.vertex := by
        show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
        rw [Finset.range_orderEmbOfFin]
        exact hv
      have h3 := h j
      rw [show DefectTQFT.coordinates T (T.toHomeomorph y) = y from
        EulerVect.coords_toHomeomorph y, hy.2 _ h2] at h3
      exact h3.false
    have h2 := Finset.card_le_card h1
    have h3 := s.2.2
    omega
  rw [hg s _ hs, (he s).eq_self _ (cellCoord_mem hs) (cellCoord_notMem_openCell hs h),
    cellPoint_cellCoord hs]

/-- **Moves inside the tetrahedra.** -/
theorem exists_homeomorph_cellPoint (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    {e : T.Simplex 3 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (he : ∀ s, IsCellMove (e s)) :
    ∃ φ : T.complex.stdRealization ≃ₜ M,
      (TriangulationB.ofHomeomorph T.complex φ).IsOfClass (𝓡∂ (2 + 1)) 1 ∧
      (∀ (F : T.Simplex 2) (y : T.complex.stdRealization),
        (y : Fin T.numVertices → ℝ) ∈ closedFace F.1 → φ y = T.toHomeomorph y) ∧
      ∀ s : T.Simplex 3, ∀ z ∈ closedCell,
        cellPoint (TriangulationB.ofHomeomorph T.complex φ) s z = cellPoint T s (e s z) := by
  obtain ⟨g, hg⟩ := exists_homeomorph_of_isCellMove hT he
  refine ⟨T.toHomeomorph.trans g, ⟨le_rfl, fun σ hσ => ?_⟩, fun F y hy =>
    eq_self_of_card_lt he hg (by rw [F.2.2]; norm_num) hy, fun s z hz => ?_⟩
  · by_cases h4 : σ.card = 4
    · let s : T.Simplex 3 := ⟨σ, hσ, h4⟩
      refine ⟨_, fun y hy => ?_, contMDiffOn_cellPoint_cellProj hT s (he s),
        fun y hy L hL v => eq_zero_of_hasMFDerivWithinAt_cellPoint hT s (he s) hy hL⟩
      show cellPoint T s (e s (cellProj s y)) = g (T.toHomeomorph y)
      rw [← cellCoord_toHomeomorph]
      exact (hg s _ ⟨y, hy, rfl⟩).symm
    · obtain ⟨f, hf, hf'⟩ := hT.2 σ hσ
      exact ⟨f, fun y hy => (hf y hy).trans (eq_self_of_card_lt he hg
        (lt_of_le_of_ne (T.card_le_four_of_chartedSpace hσ) h4) hy).symm, hf'⟩
  · have h1 : cellPoint (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans g)) s z =
        g (cellPoint T s z) := by
      rw [cellPoint, cellPoint, dif_pos hz]
      rfl
    rw [h1, hg s _ (cellPoint_mem s z), cellCoord_cellPoint s hz]

end FurtherNotions.DualGraph

end
