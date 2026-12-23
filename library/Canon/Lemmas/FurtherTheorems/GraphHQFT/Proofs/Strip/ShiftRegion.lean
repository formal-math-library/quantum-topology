/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ShiftGluing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap
import Canon.Lemmas.TopManifold.Boundary

/-!
# The exterior of a ribbon graph, shifted to that of another one

The exterior of a larger graph is carried by a shift to that of a smaller one, with its triangles.
The state sum does not change.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.exteriorEmbedding`: the exterior of the larger graph at the
  beginning of the shift.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.isRegular_region_follow`: the exterior of the smaller graph
  is a regular region with the triangles that are carried to it.
* `FurtherTheory.GraphHQFT.RibbonGraph.sum_region_follow`: the state sums are equal.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FurtherTheorems.GraphHQFT (Shift Region)

universe w w' v' v₁ u₁

noncomputable section

/-- **A homeomorphism of regular regions** carries triangles to triangles. -/
theorem FurtherTheorems.GraphHQFT.Region.Model.mem_rim_iff {X : Type v'} [TopologicalSpace X] {x : X}
    {P P' : Region X x} (D : P.Model) (D' : P'.Model) (θ : P.carrier ≃ₜ P'.carrier)
    (y : P.carrier) : (θ y : P'.around.W) ∈ P'.rim ↔ (y : P.around.W) ∈ P.rim := by
  let e : D.cob.W ≃ₜ D'.cob.W := D.isEmbedding_place.toHomeomorph.trans
    ((Homeomorph.setCongr D.range_place).trans (θ.trans
      ((Homeomorph.setCongr D'.range_place.symm).trans D'.isEmbedding_place.toHomeomorph.symm)))
  obtain ⟨w, hw⟩ := D.range_place.ge y.2
  have he : D'.place (e w) = θ y := by
    have h := congrArg Subtype.val (D'.isEmbedding_place.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr D'.range_place.symm (θ ⟨D.place w, D.range_place.le ⟨w, rfl⟩⟩)))
    exact h.trans (congrArg (fun y => (θ y : P'.around.W)) (Subtype.ext hw))
  rw [← hw, ← he, ← D.mem_boundary_iff, ← D'.mem_boundary_iff,
    ← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary,
    TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding]

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : HQFT.Cobordism.{0} 2}
  {Γ Γ' : RibbonGraph W} (hs : Γ.support ⊆ Γ'.support) {K : Set W.W}
  (σ : Shift W Γ.support K Γ'.exterior Γ.exterior) {g : C(↥Γ.supportᶜ, X)}
  {η : ∀ q, Path (g q) x} {g' : C(↥Γ'.supportᶜ, X)} {η' : ∀ q, Path (g' q) x} {ι ι₀ : Type}
  {tri tri' : ι → C(stdSimplex ℝ (Fin 3), W.W)} {tri₀ : ι₀ → C(stdSimplex ℝ (Fin 3), W.W)}
  (htri : ∀ i q, tri i q = σ.follow id (tri' i q)) (hK : ∀ i l, tri' i (stdSimplex.vertex l) ∈ K)
  (hΓ : (Γ.region g η tri₀).IsRegular) (hΓ' : (Γ'.region g' η' tri').IsRegular)

include htri hΓ' in
theorem follow_eq_map (i : ι) (q : stdSimplex ℝ (Fin 3)) :
    tri i q = σ.map ⟨tri' i q, hΓ'.isProper.face_mem i q⟩ :=
  (htri i q).trans (σ.follow_of_mem (hΓ'.isProper.face_mem i q))

include htri hΓ' in
theorem map_mem_rim_follow_iff (y : Γ'.exterior) : (σ.map y : W.W) ∈ (Γ.region g η tri).rim ↔
    (y : W.W) ∈ (Γ'.region g' η' tri').rim := by
  constructor
  · intro h
    obtain ⟨i, q, h⟩ := mem_iUnion.1 h
    have := σ.map.injective (Subtype.ext ((follow_eq_map σ htri hΓ' i q).symm.trans h))
    exact mem_iUnion.2 ⟨i, q, congrArg Subtype.val this⟩
  · intro h
    obtain ⟨i, q, h⟩ := mem_iUnion.1 h
    refine mem_iUnion.2 ⟨i, q, (follow_eq_map σ htri hΓ' i q).trans ?_⟩
    exact congrArg (fun y => (σ.map y : W.W)) (Subtype.ext h)

include htri hΓ hΓ' in
theorem rim_follow : (Γ.region g η tri).rim = (Γ.region g η tri₀).rim := by
  obtain ⟨D⟩ := hΓ.nonempty_model
  obtain ⟨D'⟩ := hΓ'.nonempty_model
  ext w
  constructor
  · intro h
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 h
    refine (follow_eq_map σ htri hΓ' i q).symm ▸ (D'.mem_rim_iff D σ.map _).2 ?_
    exact mem_iUnion.2 ⟨i, q, rfl⟩
  · intro h
    obtain ⟨y, hy⟩ := σ.map.surjective ⟨w, hΓ.isProper.rim_subset h⟩
    obtain rfl : (σ.map y : W.W) = w := congrArg Subtype.val hy
    exact (map_mem_rim_follow_iff σ htri hΓ' y).2 ((D'.mem_rim_iff D σ.map y).1 h)

include hs htri hK hΓ hΓ'

/-- **The exterior of the smaller graph is a regular region** with the triangles that are carried to
it. -/
theorem isRegular_region_follow : (Γ.region g η tri).IsRegular := by
  have hrim := rim_follow σ htri hΓ hΓ'
  refine
    { nonempty_model := hΓ.nonempty_model.map fun D => ⟨D.cob, D.isEmpty_out, D.place,
        D.injective_place, D.range_place, D.image_boundary.trans hrim.symm, D.isLocalCycleAt_iff⟩
      isClosedPattern := ?_
      inner_subset := hrim ▸ hΓ.inner_subset
      isOpen_inner := hrim ▸ hΓ.isOpen_inner
      graph_inter_subset := hrim ▸ hΓ.graph_inter_subset
      vertex_notMem := fun i l h => ?_ }
  · obtain ⟨n, e, positive, mate, H⟩ := hΓ'.isClosedPattern
    exact ⟨n, e, positive, mate,
      { mate_mate := H.mate_mate
        mate_ne := H.mate_ne
        tri_edge := fun a q => Subtype.ext ((htri _ _).trans ((σ.follow_congr
          (congrArg Subtype.val (H.tri_edge a q))).trans (htri _ _).symm))
        direction := H.direction
        glued := fun z z' h => by
          have := σ.map.injective (Subtype.ext ((follow_eq_map σ htri hΓ' _ _).symm.trans
            ((congrArg Subtype.val h).trans (follow_eq_map σ htri hΓ' _ _))))
          exact H.glued z z' (Subtype.ext (show tri' _ _ = tri' _ _ from congrArg Subtype.val this))
        surjective := fun p => by
          obtain ⟨i, q, h⟩ := mem_iUnion.1 p.2
          exact ⟨e.symm i, q, Subtype.ext
            ((congrArg (fun i => tri i q) (e.apply_symm_apply i)).trans h)⟩ }⟩
  · have e : tri i (stdSimplex.vertex l) = tri' i (stdSimplex.vertex l) :=
      (htri i _).trans (σ.follow_eq_self (hK i l))
    exact hΓ'.vertex_notMem i l (hs (e ▸ h))

omit σ htri hK hΓ in
/-- The exterior of the larger graph at the beginning of the shift. -/
def exteriorEmbedding
    (hη : ∀ (w : ↥Γ.supportᶜ) (w' : ↥Γ'.supportᶜ), (w' : W.W) = w → ∀ t, η' w' t = η w t) :
    (Γ'.region g' η' tri').Embedding Γ'.exterior η where
  map := .id _
  injOn := injOn_id _
  mapsTo := mapsTo_id _
  isInteriorPoint _ hq := hΓ'.inner_subset hq
  isLocalCycleAt _ _ c hc := (AlgebraicTopology.singularChainPush_id (X := W.W) 3 c).symm ▸ hc
  notMem _ _ hq h := hq (hs h)
  path_eq q w _ h t := (hη w q h.symm t).symm

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} [Nonempty R.Label]

/-- **The state sum does not change** under a shift. -/
theorem sum_region_follow
    (hη : ∀ (w : ↥Γ.supportᶜ) (w' : ↥Γ'.supportᶜ), (w' : W.W) = w → ∀ t, η' w' t = η w t)
    (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {Ψ Ψ' : (W.W → R.Label) → (W.W → ℕ) → k} (hΨ : (Γ.region g η tri).IsWeight R Ψ)
    (hΨ' : (Γ'.region g' η' tri').IsWeight R Ψ')
    (h : ∀ ⦃χ χ' s s'⦄, (∀ i m, χ (tri' i (sideMiddlePoint m)) = χ' (tri i (sideMiddlePoint m))) →
      (∀ i, s (tri' i stdSimplex.barycenter) = s' (tri i stdSimplex.barycenter)) →
        Ψ' χ s = Ψ χ' s') :
    (Γ'.region g' η' tri').sum φ R Ψ' = (Γ.region g η tri).sum φ R Ψ := by
  have hE := isRegular_region_follow hs σ htri hK hΓ hΓ'
  have hg : ∀ w w' : ↥Γ.supportᶜ, (w' : W.W) = w → g w = g w' := fun w w' h =>
    congrArg g (Subtype.ext h.symm)
  have hv : ∀ i l, tri i (stdSimplex.vertex l) = tri' i (stdSimplex.vertex l) := fun i l =>
    (htri i _).trans (σ.follow_eq_self (hK i l))
  let i : (Γ'.region g' η' tri').Embedding Γ'.exterior η := exteriorEmbedding hs hΓ' hη
  let f := i.part (φ := φ) (E := Γ.region g η tri) σ subset_rfl hg
  have hf : f.IsWhole :=
    { carrier_subset := fun w hw => by
        obtain ⟨y, hy⟩ := σ.map.surjective ⟨w, hw⟩
        exact ⟨y.1, y.2, (σ.follow_of_mem y.2).trans (congrArg Subtype.val hy)⟩
      exists_face := fun i => ⟨i, htri i⟩
      face_cases := fun i => ⟨i, htri i⟩ }
  have hw : (Γ'.support ∪ σ.follow id ⁻¹' Γ.support) ∩ Γ'.exterior ⊆
      (Γ'.region g' η' tri').rim := by
    rintro w ⟨h | h, hw⟩
    · exact hΓ'.graph_inter_subset ⟨h, hw⟩
    · have e : σ.follow id w = σ.map ⟨w, hw⟩ := σ.follow_of_mem hw
      exact (map_mem_rim_follow_iff σ htri hΓ' ⟨w, hw⟩).1
        (hE.graph_inter_subset ⟨e ▸ h, (σ.map ⟨w, hw⟩).2⟩)
  have hv' : ∀ i l, tri' i (stdSimplex.vertex l) ∉ Γ'.support ∪ σ.follow id ⁻¹' Γ.support := by
    rintro i l (h | h)
    · exact hΓ'.vertex_notMem i l h
    · rw [mem_preimage, ← htri, hv] at h
      exact hΓ'.vertex_notMem i l (hs h)
  have hE' : (Region.carry (E := Γ.region g η tri) σ hg η).IsRegular :=
    hE.withMap hE.graph_inter_subset hE.vertex_notMem
  have h₁ := Region.sum_widen (φ := φ) hΓ' hγ hc subset_union_left hw hv' hΨ'
  have h₂ := hf.sum_eq (hΓ'.withMap hw hv') hE' hγ hc hΨ'
  have h₃ := Region.sum_carry (s := σ) (φ := φ) hg hE hγ hc subset_rfl
    (fun i l => ⟨(hv i l).symm ▸ hΓ'.isProper.face_mem i _, (hv i l).symm ▸ hK i l⟩)
    (fun w w' h t => by
      obtain rfl : w' = w := Subtype.ext h
      rfl) hΨ
  refine h₁.symm.trans (h₂.symm.trans (.trans ?_ h₃))
  refine congrArg (Region.sum _ φ R) (funext₂ fun χ s => ?_)
  exact h (χ := χ ∘ σ.follow id) (s := s ∘ σ.follow id) (fun i m => congrArg χ (htri i _).symm)
    fun i => congrArg s (htri i _).symm

end FurtherTheory.GraphHQFT.RibbonGraph

end
