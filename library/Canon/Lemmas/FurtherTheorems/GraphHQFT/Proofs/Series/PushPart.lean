/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.Lasagna.Decomposition.SurfaceComparison
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Homotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Push

/-!
# A region pushed into itself as a part

The push of a region into itself preserves orientation and is homotopic to the identity off the
graph.  If the vertices of the triangles do not move, then the region becomes a part of the region
with any other triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Model.pushPart`: the part.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Model.isLocalCycleAt_shrinkMap`: the push preserves orientation.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.CollarShrink
  AlgebraicTopology Manifold
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Model

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} (D : P.Model)
  (δ : C(P.rim, ℝ)) (h0 : ∀ y, 0 ≤ δ y) (h1 : ∀ y, δ y < 1)

theorem mem_interior_iff (z : D.cob.W) :
    z ∈ (𝓡∂ (2 + 1)).interior D.cob.W ↔ D.place z ∉ P.rim := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, D.mem_boundary_iff]

/-- The end of the motion of a model into itself. -/
def shrinkMap : C(D.cob.W, D.cob.W) :=
  (D.shrinkTrack δ).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))

/-- Paths at one point, joined by a constant path. -/
theorem homotopic_of_eq {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] {g : C(M, Y)}
    {y : Y} (η : ∀ q, Path (g q) y) {a b : M} (h : a = b) (p : Path (g a) (g b))
    (hp : ∀ t, p t = g a) : (η a).Homotopic (p.trans (η b)) := by
  subst h
  obtain rfl : p = Path.refl _ := Path.ext (funext hp)
  exact (Path.Homotopic.refl_trans _).symm

include h0 h1 in
/-- Inner points stay inside, and the boundary does not pass their new places on its way. -/
theorem shrinkMap_spec {z : D.cob.W} (hz : D.place z ∉ P.rim) :
    D.place (D.shrinkMap δ z) ∉ P.rim ∧
      ∀ z', D.place z' ∈ P.rim → ∀ t, D.shrinkTrack δ (t, z') ≠ D.shrinkMap δ z := by
  have := D.compactSpace_rim
  have hc := D.isOpenEmbedding_collar
  have hb : ∀ z', D.place z' ∈ P.rim → ∃ y, D.collar (halfLineMk 0, y) = z' := fun z' h =>
    ⟨⟨_, h⟩, D.injective_place (D.place_collar_zero ⟨_, h⟩)⟩
  by_cases hr : z ∈ range D.collar
  · obtain ⟨p, rfl⟩ := hr
    have hp : 0 < halfLineCoord p.1 := (halfLineCoord_nonneg _).lt_of_ne' fun h =>
      hz ((D.place_collar_mem_iff p).2 h)
    have hr := raise_strictMono (h0 p.2) (h1 p.2) hp
    rw [show raise (δ p.2) 0 = δ p.2 by simp [raise]] at hr
    rw [show D.shrinkMap δ (D.collar p) = D.collar
      (halfLineMk (raise (δ p.2) (halfLineCoord p.1)), p.2) from shrink_apply hc δ p]
    refine ⟨fun h => ?_, fun z' hz' t e => ?_⟩
    · rw [D.place_collar_mem_iff, halfLineCoord_shrink δ h0] at h
      linarith [h0 p.2]
    · obtain ⟨y, rfl⟩ := hb z' hz'
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj (hc.injective ((trackFun_apply hc δ t _).symm.trans e))
      have e₂ := congrArg halfLineCoord e₁
      have ht : 0 ≤ (t : ℝ) * δ p.2 := mul_nonneg t.2.1 (h0 _)
      rw [halfLineCoord_shrink δ h0, halfLineCoord_mk_of_nonneg le_rfl,
        show raise ((t : ℝ) * δ p.2) 0 = t * δ p.2 by simp [raise],
        halfLineCoord_mk_of_nonneg ht] at e₂
      linarith [mul_le_of_le_one_left (h0 p.2) t.2.2]
  · have hs : D.shrinkMap δ z = z := trackFun_of_notMem δ hr 1
    rw [hs]
    refine ⟨hz, fun z' hz' t e => hr ?_⟩
    obtain ⟨y, rfl⟩ := hb z' hz'
    exact ⟨_, (trackFun_apply hc δ t _).symm.trans e⟩

include h0 h1 in
/-- **The push preserves orientation**, read in local homology. -/
theorem isLocalCycleAt_shrinkMap (hP : P.IsRegular) {z : D.cob.W} (hz : D.place z ∉ P.rim)
    {c : singularChain D.cob.W 3} (hc : IsLocalCycleAt D.cob.orientation.toOrientation c z) :
    IsLocalCycleAt D.cob.orientation.toOrientation (singularChainPush 3 (D.shrinkMap δ) c)
      (D.shrinkMap δ z) := by
  obtain ⟨U, -, hU, -⟩ := D.exists_system hP
  obtain ⟨hn, hb, hl⟩ := isFundamentalCycle_iff.1 hU
  have := D.compactSpace_rim
  obtain ⟨h₂, h₃⟩ := D.shrinkMap_spec δ h0 h1 hz
  obtain ⟨r, hr, -, hr'⟩ := exists_singularChainBoundary_prismOperator (D.shrinkTrack δ) 3 U.chain
  have h₁ : HomologousRel {D.shrinkMap δ z}ᶜ U.chain
      (singularChainPush 3 (D.shrinkMap δ) U.chain) := by
    refine ⟨prismOperator (D.shrinkTrack δ) 3 U.chain, r, hr' _ _ (fun z' hz' t => ?_) hb, ?_⟩
    · exact h₃ z' ((D.mem_boundary_iff z').1 hz') t
    · have hid : homotopySlice (D.shrinkTrack δ) 0 = ContinuousMap.id _ := ContinuousMap.ext
        fun w => (trackPath D.isOpenEmbedding_collar δ w).source
      rw [hr, hid, singularChainPush_id]
      rfl
  have h₄ := hl z ((D.mem_interior_iff z).2 hz)
  have h₅ := hl _ ((D.mem_interior_iff _).2 h₂)
  refine (h₅.of_homologousRel h₁).of_homologousRel ?_
  have hm : MapsTo (D.shrinkMap δ) {z}ᶜ {D.shrinkMap δ z}ᶜ := fun z' h e =>
    h (injective_shrink D.isOpenEmbedding_collar δ h0 h1 e)
  exact (h₄.homologousRel hn ((D.mem_interior_iff z).2 hz) hc).push (D.shrinkMap δ) hm

include h0 in
/-- A point that is on the triangles at some time has not moved. -/
theorem shrinkTrack_eq_self {t : I} {z : D.cob.W} (h : D.place (D.shrinkTrack δ (t, z)) ∈ P.rim) :
    D.shrinkTrack δ (t, z) = z := by
  have := D.compactSpace_rim
  have hc := D.isOpenEmbedding_collar
  by_cases hr : z ∈ range D.collar
  · obtain ⟨p, rfl⟩ := hr
    have e : D.shrinkTrack δ (t, D.collar p) = D.collar (raisePoint δ t p) :=
      trackFun_apply hc δ t p
    have ht : 0 ≤ (t : ℝ) * δ p.2 := mul_nonneg t.2.1 (h0 _)
    have hp := halfLineCoord_nonneg p.1
    rw [e, D.place_collar_mem_iff] at h
    change halfLineCoord (halfLineMk _) = 0 at h
    rw [halfLineCoord_mk_of_nonneg (raise_nonneg ht hp), raise] at h
    have h₁ := mul_nonneg ht (le_max_left 0 (1 - halfLineCoord p.1))
    have h₂ : halfLineCoord p.1 = 0 := by linarith
    rw [e, raisePoint_eq_self δ (.inl ?_)]
    rw [h₂, sub_zero, max_eq_right zero_le_one] at h
    linarith
  · exact trackFun_of_notMem δ hr t

/-- The points of a region are those of its model. -/
def carrierHomeomorph : P.carrier ≃ₜ D.cob.W :=
  (Homeomorph.setCongr D.range_place.symm).trans D.isEmbedding_place.toHomeomorph.symm

theorem place_carrierHomeomorph (q : P.carrier) : D.place (D.carrierHomeomorph q) = q :=
  congrArg Subtype.val (D.isEmbedding_place.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr D.range_place.symm q))

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

include h0 in
/-- The graph is not met on the way. -/
theorem place_shrinkTrack_notMem (hP : P.IsRegular) {z : D.cob.W} (hz : D.place z ∉ P.graph)
    (t : I) : D.place (D.shrinkTrack δ (t, z)) ∉ P.graph := fun h => by
  refine hz (D.shrinkTrack_eq_self δ h0 (hP.graph_inter_subset ⟨h, ?_⟩) ▸ h)
  exact D.range_place.le (mem_range_self _)

/-- The homotopy of the map off the graph along the push. -/
def pushHomotopy (hP : P.IsRegular) {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
    (hg : ∀ q ∈ P.carrier, q ∉ P.graph → D.push δ q ∉ (P.withTriangles f).graph) :
    (P.map.comp offInclusion).Homotopy
      ((P.withTriangles f).map.comp (offMap (D.continuousOn_push δ) hg)) :=
  have := D.compactSpace_rim
  have hq : ∀ q : P.Off, D.place (D.carrierHomeomorph ⟨q, q.2.1⟩) = q := fun q =>
    D.place_carrierHomeomorph ⟨q, q.2.1⟩
  have hm : ∀ z : I × P.Off, D.place (D.shrinkTrack δ
      (z.1, D.carrierHomeomorph ⟨z.2, z.2.2.1⟩)) ∉ P.graph := fun z =>
    D.place_shrinkTrack_notMem δ h0 hP ((hq z.2).symm ▸ z.2.2.2) z.1
  { toFun z := P.map ⟨_, hm z⟩
    continuous_toFun := by
      refine P.map.continuous.comp (Continuous.subtype_mk ?_ _)
      fun_prop
    map_zero_left q := congrArg P.map (Subtype.ext ((congrArg D.place
      (trackPath (S := P.rim) D.isOpenEmbedding_collar δ _).source).trans (hq q)))
    map_one_left q := congrArg P.map (Subtype.ext
      ((D.push_place δ _).symm.trans (congrArg (D.push δ) (hq q)))) }

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- **A region pushed into itself is a part** of the region with other triangles, if the vertices
of its triangles do not move. -/
def pushPart (hP : P.IsRegular) (hv : ∀ i l, δ (P.rimFace i (stdSimplex.vertex l)) = 0) {ι : Type}
    (f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)) : P.Part (P.withTriangles f) φ :=
  have hg : ∀ q ∈ P.carrier, q ∉ P.graph → D.push δ q ∉ (P.withTriangles f).graph :=
    fun q hq hg => by
      obtain ⟨z, rfl⟩ := D.range_place.ge hq
      rw [push_place]
      exact D.place_shrinkTrack_notMem δ h0 hP hg 1
  Part.ofHomotopy (D.push δ) (D.continuousOn_push δ) (D.injOn_push δ h0 h1) (D.mapsTo_push δ)
    (fun q hq c hc => by
      let e : C(P.carrier, D.cob.W) := ⟨D.carrierHomeomorph, D.carrierHomeomorph.continuous⟩
      have he : D.place (e q) = q := D.place_carrierHomeomorph q
      have hz : D.place (e q) ∉ P.rim := he.symm ▸ hq
      have h₁ : (⟨Subtype.val, continuous_subtype_val⟩ : C(P.carrier, P.around.W)) =
          D.place.comp e := ContinuousMap.ext fun q => (D.place_carrierHomeomorph q).symm
      have h₂ : (⟨P.carrier.domRestrict (D.push δ), (D.continuousOn_push δ).domRestrict⟩ :
          C(P.carrier, P.around.W)) = D.place.comp ((D.shrinkMap δ).comp e) :=
        ContinuousMap.ext fun q => (congrArg (D.push δ) (D.place_carrierHomeomorph q)).symm.trans
          (D.push_place δ _)
      rw [h₁, singularChainPush_comp, ← he,
        ← D.isLocalCycleAt_iff _ ((D.mem_interior_iff _).2 hz)] at hc
      have h₃ := D.isLocalCycleAt_shrinkMap δ h0 h1 hP hz hc
      rw [D.isLocalCycleAt_iff _ ((D.mem_interior_iff _).2 (D.shrinkMap_spec δ h0 h1 hz).1),
        ← singularChainPush_comp, ← singularChainPush_comp] at h₃
      show IsLocalCycleAt P.around.orientation.toOrientation (singularChainPush 3
        (⟨P.carrier.domRestrict (D.push δ), (D.continuousOn_push δ).domRestrict⟩ :
          C(P.carrier, P.around.W)) c) (D.push δ q)
      rw [h₂, ← he, push_place]
      exact h₃) hg (D.pushHomotopy δ h0 hP hg)
    (fun q i l hq => by
      have hq' : (q : P.around.W) = P.rimFace i (stdSimplex.vertex l) := hq
      have hz : D.carrierHomeomorph ⟨q, q.2.1⟩ =
          D.collar (halfLineMk 0, P.rimFace i (stdSimplex.vertex l)) :=
        D.injective_place ((D.place_carrierHomeomorph _).trans
          (hq'.trans (D.place_collar_zero _).symm))
      have := D.compactSpace_rim
      refine homotopic_of_eq P.path (Subtype.ext ?_) _ fun t => ?_
      · exact hq'.trans ((D.push_eq_self δ (hv i l)).symm.trans (congrArg (D.push δ) hq'.symm))
      · refine congrArg P.map (Subtype.ext ?_)
        show D.place (D.shrinkTrack δ (t, D.carrierHomeomorph ⟨q, q.2.1⟩)) = q
        rw [hz]
        exact (congrArg D.place (trackPath_apply_of_eq_zero D.isOpenEmbedding_collar δ
          (p := (halfLineMk 0, P.rimFace i (stdSimplex.vertex l))) (hv i l) t)).trans
            ((D.place_collar_zero _).trans hq'.symm))

end FurtherTheorems.GraphHQFT.Region.Model

end
