/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.PushedCycle
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Homotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedWeight

/-!
# Systems of tetrahedra in the exterior of a filling without surface

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.isRegular_ofFilling`: the exterior of a filling without
  surface, with the triangles on its sheets, is a regular region.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.exists_system`: a system of tetrahedra for the boundary
  data of the filling is one in this region.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.degree_closed`: the degrees of paths agree up to a gauge.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre HQFTExterior
open CenterInduction CategoryTheory.Semisimple CategoryTheory.PivotalCategoryB
open FieldTheoryResults.RimSystem (pathsDegree systemSumWith)
open DefectTQFT.SurgeryHQFT (PathDegree)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

section

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} (P : Filling S φ)
  (hM : IsEmpty P.surface.M) {T : Type} [IsEmpty T] (f : T → C(stdSimplex ℝ (Fin 3), P.bare.W))
  (η : ∀ q, Path ((ofFilling P).map q) x)

include hM in
theorem boundary_eq_empty : (𝓡∂ (2 + 1)).boundary P.bare.W = ∅ := by
  have : IsEmpty P.bare.base₀.M := P.isEmpty₀
  have : IsEmpty P.bare.base₁.M := hM
  rw [← P.bare.range_union, range_eq_empty, range_eq_empty, union_empty]

instance : IsEmpty (ofFilling P).graph.End :=
  ⟨fun i => i.1.2⟩

theorem isTilePattern_of_isEmpty {Y ι : Type} [TopologicalSpace Y] [IsEmpty Y] [IsEmpty ι]
    (τ : ι → ℝ × ℝ → Y) (ε : ι → Bool) (tri : T → C(stdSimplex ℝ (Fin 3), Y)) (positive : T → Bool)
    (mate : T × Fin 3 → Option (T × Fin 3)) (side : ι × Bool → T × Fin 3) :
    IsTilePattern τ ε tri positive mate side where
  mate_symm a := isEmptyElim a.1
  mate_ne a := isEmptyElim a.1
  mate_eq_none a := isEmptyElim a.1
  side_injective a := isEmptyElim a.1
  tri_edge a := isEmptyElim a.1
  direction a := isEmptyElim a.1
  glued a := isEmptyElim a.1
  iUnion_range := Subsingleton.elim _ _
  tri_side := isEmptyElim
  direction_side := isEmptyElim

include hM in
theorem isRegular_ofFilling : ((ofFilling P).region f η).IsRegular := by
  obtain rfl : f = fun t => (⟨Empty.elim, by fun_prop⟩ : C(Empty, P.bare.W)).comp
    ((isEmptyElim : T → C(stdSimplex ℝ (Fin 3), Empty)) t) := funext isEmptyElim
  exact isRegular_region (ofFilling P) (fun a => a.elim)
    ((range_eq_empty _).trans (boundary_eq_empty P hM).symm) isEmptyElim
    (isTilePattern_of_isEmpty isEmptyElim _ _ isEmptyElim (fun a => isEmptyElim a.1)
      fun a => isEmptyElim a.1) η

/-- The triangles on the sheets of a filling. -/
theorem cellFace_ofFilling (t : RimIndex P.graph) (q : stdSimplex ℝ (Fin 3)) :
    (ofFilling P).graph.cellFace t q = rimFace P.graph t q :=
  CutGraph.sheet_ofUncut P.graph t.1 t.2.1 _

include hM in
theorem rim_ofFilling : ((ofFilling P).region f η).rim = frontier (graphBody P.graph) := by
  have h := (ofFilling P).graph.iUnion_range_outerFace (place := ⟨Empty.elim, by fun_prop⟩)
    (tri := (isEmptyElim : T → C(stdSimplex ℝ (Fin 3), Empty))) (τ := isEmptyElim)
    (fun a => a.elim) ((range_eq_empty _).trans (boundary_eq_empty P hM).symm) isEmptyElim
    (Subsingleton.elim _ _)
  refine (iUnion_congr fun i => ?_).trans (h.trans ?_)
  · cases i
    exacts [rfl, isEmptyElim ‹T›]
  · rw [(isCompact_graphBody P.graph).isClosed.frontier_eq, ← CutGraph.body_ofUncut]
    ext q
    exact ⟨fun h => ⟨h.2.resolve_right fun h => (boundary_eq_empty P hM).subset h, h.1⟩,
      fun h => ⟨h.2, Or.inl h.1⟩⟩

end

attribute [local instance] leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k}
  {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A}
  {P : Filling (Crossing.structure' hγ.anchor cr) φ} (hM : IsEmpty P.surface.M)
  {T : Type} [IsEmpty T] (f : T → C(stdSimplex ℝ (Fin 3), P.bare.W))
  (η : ∀ q, Path ((ofFilling P).map q) x)
  (hη : ∀ v, (η ⟨(ofFilling P).graph.corner v, (ofFilling P).graph.corner_mem v⟩).Homotopic
    ((ofFilling P).colouring.cornerPath v))
  (E : ExteriorSystem (graphRim hγ R dec P))

include hM in
theorem preimage_rim : E.exterior.place ⁻¹' ((ofFilling P).region f η).rim =
    (𝓡∂ (2 + 1)).boundary E.exterior.cob.W := by
  have : IsEmpty E.exterior.cob.base₁.M :=
    ⟨fun m => hM.false (E.exterior.toSurface.toDiffeomorph m)⟩
  rw [rim_ofFilling P hM, ← E.exterior.image_incl₀,
    preimage_image_eq _ E.exterior.isClosedEmbedding.injective, ← E.exterior.cob.range_union,
    range_eq_empty E.exterior.cob.incl₁, union_empty]

include hM in
/-- The system of an exterior system, with its free faces over the triangles of the region. -/
theorem exists_system [Nonempty R.Label] (d : PathDegree E.exterior.cob.W G) :
    ∃ U : TetraSystem E.exterior.cob.W (E.exterior.place ⁻¹' ((ofFilling P).region f η).rim),
    U.IsGlued ∧
    (∀ z, E.exterior.place z ∉ ((ofFilling P).region f η).rim →
      Manifold.IsLocalCycleAt P.bare.orientation.toOrientation
        (AlgebraicTopology.singularChainPush 3 E.exterior.place U.chain) (E.exterior.place z)) ∧
    (∀ h, h ∈ FieldTheoryResults.Orbifold.freeFaces U ↔
      ∃ i, ∀ q, E.exterior.place (h q) = ((ofFilling P).region f η).face i q) ∧
    ∀ Φ, systemSumWith d U R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e))
        R.weight (categoryDim k (R.S 1)) Φ =
      systemSumWith d E.system R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (categoryDim k (R.S 1)) Φ := by
  have hB := preimage_rim hM f η E
  have : IsEmpty E.exterior.cob.base₁.M :=
    ⟨fun m => hM.false (E.exterior.toSurface.toDiffeomorph m)⟩
  rw [hB]
  refine ⟨E.system, E.isGlued, fun z hz => isLocalCycleAt_place E.exterior E.isOriented ?_,
    fun h => (Set.ext_iff.1 E.freeFaces_eq h).trans ?_, fun _ => rfl⟩
  · have hz' : z ∉ (𝓡∂ (2 + 1)).boundary E.exterior.cob.W := fun h => hz (hB.ge h)
    rwa [← mem_compl_iff, ModelWithCorners.compl_boundary] at hz'
  · constructor
    · rintro (⟨i, hi⟩ | ⟨t, -⟩)
      · exact ⟨.inl ((Fintype.equivFin (RimIndex P.graph)).symm i), fun q => (hi q).trans
          (cellFace_ofFilling P _ q).symm⟩
      · exact (this.false (t.toSingular stdSimplex.barycenter)).elim
    · rintro ⟨i | t, hi⟩
      · obtain ⟨i', hi'⟩ := exists_graphRim_face_eq hγ R dec P i
        exact Or.inl ⟨i', fun q => (hi q).trans ((cellFace_ofFilling P i q).trans
          (DFunLike.congr_fun hi' q).symm)⟩
      · exact isEmptyElim t

/-- A point of the exterior off the graph. -/
def offPoint (z : ((ofFilling P).region f η).free E.exterior.place) :
    ↥(supportFree P E.exterior.place) :=
  ⟨z.1, fun h => z.2 ((CutGraph.support_ofUncut P.graph).ge h)⟩

/-- The loops by the paths of an exterior system, the homotopy and the paths of a region. -/
def closedGauge (z : ((ofFilling P).region f η).free E.exterior.place) : G :=
  holonomy φ (E.exterior.cob.charMap.restrict (supportFree P E.exterior.place))
    ((E.homotopy.toHomotopy.evalAt (offPoint f η E z)).trans (η ⟨E.exterior.place z.1, z.2⟩))
    (E.path z.1) (Path.refl (offPoint f η E z))

omit [IsEmpty T] in
theorem degree_closed {a b : ((ofFilling P).region f η).free E.exterior.place} (p : Path a b) :
    (holonomyDegree φ E.exterior.cob.charMap E.path).deg (p.map continuous_subtype_val) =
      (closedGauge f η E a)⁻¹ *
        (pathsDegree φ ((ofFilling P).region f η).map ((ofFilling P).region f η).path).deg
          (p.map (((ofFilling P).region f η).freeMap E.exterior.place).continuous) *
        closedGauge f η E b := by
  let p₀ : Path (offPoint f η E a) (offPoint f η E b) :=
    p.map (continuous_subtype_val.subtype_mk _)
  have h₁ : holonomy φ E.exterior.cob.charMap (E.path a.1) (E.path b.1)
      (p.map continuous_subtype_val) =
      holonomy φ (E.exterior.cob.charMap.restrict (supportFree P E.exterior.place)) (E.path a.1)
        (E.path b.1) p₀ :=
    holonomy_comp φ ⟨Subtype.val, continuous_subtype_val⟩ E.exterior.cob.charMap rfl rfl _ _ _ _
      ⟨rfl, .refl _⟩ ⟨rfl, .refl _⟩ p₀ _ fun _ => rfl
  have h₂ := holonomy_eq_of_homotopy (φ := φ) E.homotopy.toHomotopy
    (γa' := η ⟨E.exterior.place a.1, a.2⟩) (γb' := η ⟨E.exterior.place b.1, b.2⟩) (.refl _)
    (.refl _) p₀
  have h₃ := Region.holonomy_eq_gauge φ
    (E.exterior.cob.charMap.restrict (supportFree P E.exterior.place))
    ((E.homotopy.toHomotopy.evalAt (offPoint f η E a)).trans (η ⟨E.exterior.place a.1, a.2⟩))
    (E.path a.1)
    ((E.homotopy.toHomotopy.evalAt (offPoint f η E b)).trans (η ⟨E.exterior.place b.1, b.2⟩))
    (E.path b.1) p₀
  rw [h₂] at h₃
  refine h₁.trans (h₃.trans (congrArg (fun t => (closedGauge f η E a)⁻¹ * t *
    closedGauge f η E b) ?_))
  have hc : ∀ y : ↥(supportFree P E.exterior.place), E.exterior.place y.1 ∈
      (ofFilling P).graph.supportᶜ := fun y h =>
    y.2 ((CutGraph.support_ofUncut P.graph).subset h)
  let f' : C(supportFree P E.exterior.place, ↥(ofFilling P).graph.supportᶜ) :=
    ⟨fun y => ⟨E.exterior.place y.1, hc y⟩,
      (E.exterior.place.continuous.comp continuous_subtype_val).subtype_mk hc⟩
  have key := holonomy_comp φ f' (uncutMap P) (a := offPoint f η E a) (b := offPoint f η E b)
    (a' := ⟨E.exterior.place a.1, a.2⟩) (b' := ⟨E.exterior.place b.1, b.2⟩) rfl rfl
    (η ⟨E.exterior.place a.1, a.2⟩) (η ⟨E.exterior.place b.1, b.2⟩)
    (η ⟨E.exterior.place a.1, a.2⟩) (η ⟨E.exterior.place b.1, b.2⟩)
    ⟨rfl, .refl _⟩ ⟨rfl, .refl _⟩ p₀
    (p.map (((ofFilling P).region f η).freeMap E.exterior.place).continuous) fun _ => rfl
  exact key.symm

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
