/-
The tori of the model of a long neck, read on pairs.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.PairMaps
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeTuples
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TripleSetup

/-!
# The tori of a long neck on a triple

The image under `Θ` of a tuple of the surface with a point of the torus is in a torus of the model
exactly when the tuple is in the torus of the family and the point is on its circle.  So a disc in
the image of `Θ` has its boundary in the tori of the model exactly when its parts have theirs in the
tori of the surface and on the circles.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.apply_mem_torus_iff`: the tori.
* `FurtherProofs.NeckTriangles.IsNeckTriple.apply_of_mem_torus`: the generators.
* `FurtherProofs.NeckTriangles.IsNeckTriple.isWhitneyTriangle_iff`,
  `FurtherProofs.NeckTriangles.IsNeckTriple.isWhitneyDisk_iff`: triangles and discs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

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

/-- The last circle of a family of the model is that of the torus. -/
theorem curve_last (i : Fin 3) :
    (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i (Fin.last D.d) =
      newMap c ∘ T.circle i :=
  Fin.snoc_last (α := fun _ => Circle → ModelSurface c) (newMap c ∘ T.circle i)
    fun m => oldMap c ∘ D.curve i m

/-- The other circles are the old ones. -/
theorem curve_castSucc (i : Fin 3) (m : Fin D.d) :
    (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i m.castSucc = oldMap c ∘ D.curve i m :=
  Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) (newMap c ∘ T.circle i)
    (fun m => oldMap c ∘ D.curve i m) m

/-- A tuple of a torus of the triple has no point in the coordinate disc. -/
theorem TripleSetup.notMem_source_of_mem_torus (S : TripleSetup Δ J K V T) {i : Fin 3}
    {x : SymmetricProductSpace D.Surface D.d} (hx : x ∈ torus (range ∘ D.curve i)) :
    ∀ a ∈ points x, a ∉ (S.coord.coord 0).source := by
  rintro a ha has
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
  obtain ⟨s, hs⟩ := hq k
  exact disjoint_left.1 S.disjoint has (Or.inl (mem_iUnion₂.2 ⟨i, k, s, hs⟩))

/-- So it is an outer tuple. -/
theorem TripleSetup.mem_outerTuples_of_mem_torus (S : TripleSetup Δ J K V T) {i : Fin 3} {r : ℝ}
    (hr : 2 * r < 4) {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve i)) : x ∈ outerTuples S.coord r := fun a ha =>
  (notMem_disc_iff S.target hr).2 fun h => absurd h (S.notMem_source_of_mem_torus hx a ha)

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
include h

/-- The radius of the outer tuples is small. -/
theorem IsNeckTriple.two_mul_lt : 2 * t ^ 5 < 4 := by
  have := pow_le_one₀ h.pos.le (h.lt_half.le.trans (by norm_num)) (n := 5)
  linarith

/-- The point of the torus of a pair in the domain is near the cross. -/
theorem IsNeckTriple.mem_crossNbhd {x : SymmetricProductSpace D.Surface D.d} {e : AngleTorus}
    (hy : sumTuple x e ∈ Θ.source) : e ∈ crossNbhd 1 := by
  obtain ⟨x', e', he', heq⟩ := h.source_subset _ hy
  exact (sumTuple_inj heq).2 ▸ he'

/-- **The tori of the model** on the image of a pair. -/
theorem IsNeckTriple.apply_mem_torus_iff {x : SymmetricProductSpace D.Surface D.d} {e : AngleTorus}
    (hy : sumTuple x e ∈ Θ.source) (i : Fin 3) :
    Θ (sumTuple x e) ∈
        torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) ↔
      x ∈ torus (range ∘ D.curve i) ∧ e ∈ range (T.circle i) := by
  classical
  have hold : ∀ m s, D.curve i m s ∉ (c.coord 0).source := (curve_notMem_coord_source hdis).1 i
  by_cases hx : x ∈ outerTuples S.coord (t ^ 5)
  · rw [h.apply_outer x hx e (h.mem_crossNbhd hy)]
    obtain ⟨j, hij⟩ : ∃ j : Fin 3, i ≠ j := (exists_ne i).imp fun _ h => h.symm
    refine gluePoint_mem_torus_modelCircles_iff (D := D.pair i j hij) (hc := hc) (fun m => ?_)
      (T.isTorusSystem.notMem i) (fun a ha has => ?_)
      (disjoint_right.1 (disjoint_torusCoord_source_crossNbhd one_le_two) (h.mem_crossNbhd hy))
    · rintro _ ⟨s, rfl⟩
      exact mem_oldPiece_source c hc (hold m s)
    · have h1 := (h.shrunk.mem_source a).1 has
      have h2 := (notMem_disc_iff S.target h.two_mul_lt).1 (hx a ha) h1.1
      linarith [h.four_mul_le, h1.2, pow_pos h.pos 5]
  · refine iff_of_false (fun hT => ?_) fun hT =>
      hx (S.mem_outerTuples_of_mem_torus h.two_mul_lt hT.1)
    have hE := isEdgeTuple_of_mem_torus (c₀ := S.coord) (E := range (T.circle i)) ?_
      (fun m => ?_) hT
    · have h1 := hE.countP_innerSide h.toIsNeckCoordinate (ρ := 1) h.four_mul_le_one
      have h2 := h.countP_eq_two x hx e hy
      omega
    · rintro _ ⟨s, rfl⟩
      refine ⟨T.circle i s, ⟨⟨s, rfl⟩, ?_⟩, (congrFun (curve_last i) s).symm⟩
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (T.isTorusSystem.notMem i s)
    · rintro _ ⟨s, rfl⟩
      exact ⟨D.curve i m s, ⟨oldPiece_source_subset c (mem_oldPiece_source c hc (hold m s)),
        fun hs => disjoint_left.1 S.disjoint hs (Or.inl (mem_iUnion₂.2 ⟨i, m, s, rfl⟩))⟩,
        (congrFun (curve_castSucc i m) s).symm⟩

/-- **The generators**: an old tuple of a torus with a point of the torus near the cross is in the
domain of `Θ`, and its image is the glued tuple. -/
theorem IsNeckTriple.apply_of_mem_torus {i : Fin 3} {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve i)) {e : AngleTorus} (he : e ∈ crossNbhd 1) :
    sumTuple x e ∈ Θ.source ∧ Θ (sumTuple x e) = gluePoint (oldMap c) (x, newMap c e) :=
  have hx' := S.mem_outerTuples_of_mem_torus h.two_mul_lt hx
  ⟨h.mem_source x hx' e he, h.apply_outer x hx' e he⟩

/-- A value of a pair is in a torus of the model exactly when its parts are in those they come
from. -/
theorem IsNeckTriple.pair_mem_torus_iff
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : IsPairDisc Θ u e u') (i : Fin 3) (z : closedBall (0 : ℂ) 1) :
    u' z ∈ torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) ↔
      u z ∈ torus (range ∘ D.curve i) ∧ e z ∈ range (T.circle i) := by
  rw [hu.apply]
  exact h.apply_mem_torus_iff (hu.mem_source z) i

/-- **Triangles**: a pair is a triangle of the model exactly when its parts are triangles of the
surface and of the torus. -/
theorem IsNeckTriple.isWhitneyTriangle_iff
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : IsPairDisc Θ u e u') {x y v : SymmetricProductSpace D.Surface D.d} {p q r : AngleTorus}
    (hx : sumTuple x p ∈ Θ.source) (hy : sumTuple y q ∈ Θ.source)
    (hv : sumTuple v r ∈ Θ.source) (i j l : Fin 3) :
    IsWhitneyTriangle (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
        (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
        (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l))
        (Θ (sumTuple x p)) (Θ (sumTuple y q)) (Θ (sumTuple v r)) u' ↔
      IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x y v u ∧
        IsWhitneyTriangle (range (T.circle i)) (range (T.circle j)) (range (T.circle l))
          p q r e := by
  have hT := h.pair_mem_torus_iff hu
  refine (and_congr (forall₂_congr fun z _ => hu.apply_eq_iff hx z)
    (and_congr (forall₂_congr fun z _ => hu.apply_eq_iff hy z)
    (and_congr (forall₂_congr fun z _ => hu.apply_eq_iff hv z)
    (and_congr (forall₃_congr fun z _ _ => hT i z)
    (and_congr (forall₄_congr fun z _ _ _ => hT j z)
      (forall₄_congr fun z _ _ _ => hT l z)))))).trans ?_
  simp only [IsWhitneyTriangle, imp_and, forall_and]
  tauto

/-- **Discs**: a pair is a disc of the model exactly when its parts are discs of the surface and of
the torus. -/
theorem IsNeckTriple.isWhitneyDisk_iff
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : IsPairDisc Θ u e u') {x y : SymmetricProductSpace D.Surface D.d} {p q : AngleTorus}
    (hx : sumTuple x p ∈ Θ.source) (hy : sumTuple y q ∈ Θ.source) (i j : Fin 3) :
    IsWhitneyDisk (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
        (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
        (Θ (sumTuple x p)) (Θ (sumTuple y q)) u' ↔
      IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x y u ∧
        IsWhitneyDisk (range (T.circle i)) (range (T.circle j)) p q e := by
  have hT := h.pair_mem_torus_iff hu
  refine (and_congr (forall₂_congr fun z _ => hu.apply_eq_iff hx z)
    (and_congr (forall₂_congr fun z _ => hu.apply_eq_iff hy z)
    (and_congr (forall₃_congr fun z _ _ => hT i z)
      (forall₃_congr fun z _ _ => hT j z)))).trans ?_
  simp only [IsWhitneyDisk, imp_and, forall_and]
  tauto

end FurtherProofs.NeckTriangles

end
