/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Shrink

/-!
# A region pushed into itself

A region has a collar over its triangles.  It moves into itself along this collar, by a given depth
over every point of the triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Model.collar`: the collar.
* `FurtherTheorems.GraphHQFT.Region.Model.push`: the region pushed into itself.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Model.mem_image_push_iff`: what the push leaves.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.CollarShrink
  AlgebraicTopology Manifold
open FieldTheoryResults.Orbifold (endsMap)
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}

namespace Model

variable (D : P.Model)

/-- The incoming end of a model is the union of the triangles. -/
def endHomeomorph : (toClosedSurface D.bare.xBase₀).carrier ≃ₜ P.rim :=
  have : IsEmpty (toClosedSurface D.bare.xBase₁).carrier := D.isEmpty_out
  (Homeomorph.sumEmpty _ _).symm.trans D.endsHomeomorph

theorem coe_endHomeomorph (p) : (D.endHomeomorph p : P.around.W) = D.place (D.bordism.inEnd p) :=
  rfl

/-- The collar of a model over the triangles. -/
def collar : EuclideanHalfSpace 1 × P.rim → D.cob.W :=
  D.bordism.inCollar ∘ Prod.map id D.endHomeomorph.symm

theorem isOpenEmbedding_collar : Topology.IsOpenEmbedding D.collar :=
  D.bordism.isOpenEmbedding_inCollar.comp
    (Topology.IsOpenEmbedding.id.prodMap D.endHomeomorph.symm.isOpenEmbedding)

/-- The bottom of the collar is on the triangles. -/
theorem place_collar_zero (y : P.rim) : D.place (D.collar (halfLineMk 0, y)) = y :=
  (D.coe_endHomeomorph _).symm.trans (congrArg Subtype.val (D.endHomeomorph.apply_symm_apply y))

theorem place_collar_mem_iff (p : EuclideanHalfSpace 1 × P.rim) :
    D.place (D.collar p) ∈ P.rim ↔ halfLineCoord p.1 = 0 := by
  constructor
  · intro h
    have h' := D.injective_place (D.place_collar_zero ⟨_, h⟩)
    rw [← congrArg Prod.fst (D.isOpenEmbedding_collar.injective h')]
    exact halfLineCoord_mk_of_nonneg le_rfl
  · intro h
    have : p = (halfLineMk 0, p.2) := Prod.ext (by rw [← h, halfLineMk_coord]) rfl
    rw [this, D.place_collar_zero]
    exact p.2.2

include D in
theorem compactSpace_rim : CompactSpace P.rim :=
  D.endHomeomorph.compactSpace

/-- The motion of a model into itself. -/
def shrinkTrack (δ : C(P.rim, ℝ)) : C(I × D.cob.W, D.cob.W) :=
  have := D.compactSpace_rim
  track D.isOpenEmbedding_collar δ

/-- **The region pushed into itself** by a depth over the triangles. -/
def push (δ : C(P.rim, ℝ)) : P.around.W → P.around.W :=
  extend D.place (fun z => D.place (D.shrinkTrack δ (1, z))) id

variable (δ : C(P.rim, ℝ))

theorem push_place (z : D.cob.W) : D.push δ (D.place z) = D.place (D.shrinkTrack δ (1, z)) :=
  D.injective_place.extend_apply _ _ z

/-- A point of the collar under the push. -/
theorem push_collar (p : EuclideanHalfSpace 1 × P.rim) : D.push δ (D.place (D.collar p)) =
    D.place (D.collar (halfLineMk (raise (δ p.2) (halfLineCoord p.1)), p.2)) := by
  have := D.compactSpace_rim
  exact (D.push_place δ _).trans (congrArg D.place (shrink_apply D.isOpenEmbedding_collar δ p))

/-- The triangles are pushed to the depth. -/
theorem push_rim (y : P.rim) : D.push δ y = D.place (D.collar (halfLineMk (δ y), y)) := by
  conv_lhs => rw [← D.place_collar_zero y]
  rw [push_collar]
  simp [raise, halfLineCoord_mk_of_nonneg le_rfl]

/-- Where the depth is zero the triangles do not move. -/
theorem push_eq_self {y : P.rim} (h : δ y = 0) : D.push δ y = y := by
  rw [push_rim, h, place_collar_zero]

theorem continuousOn_push : ContinuousOn (D.push δ) P.carrier := by
  rw [← D.range_place, continuousOn_iff_continuous_domRestrict,
    ← D.isEmbedding_place.toHomeomorph.comp_continuous_iff']
  exact (D.place.continuous.comp ((D.shrinkTrack δ).continuous.comp
    (Continuous.prodMk_right 1))).congr fun z => (D.push_place δ z).symm

theorem mapsTo_push : MapsTo (D.push δ) P.carrier P.carrier := by
  rw [← D.range_place]
  rintro - ⟨z, rfl⟩
  exact ⟨_, (D.push_place δ z).symm⟩

variable (h0 : ∀ y, 0 ≤ δ y) (h1 : ∀ y, δ y < 1)

include h0 h1 in
theorem injOn_push : InjOn (D.push δ) P.carrier := by
  have := D.compactSpace_rim
  rw [← D.range_place]
  rintro - ⟨z, rfl⟩ - ⟨z', rfl⟩ e
  rw [push_place, push_place] at e
  exact congrArg D.place
    (injective_shrink D.isOpenEmbedding_collar δ h0 h1 (D.injective_place e))

include h0 h1 in
/-- **What the push leaves**: the part of the collar below the depth. -/
theorem mem_image_push_iff (p : EuclideanHalfSpace 1 × P.rim) :
    D.place (D.collar p) ∈ D.push δ '' P.carrier ↔ δ p.2 ≤ halfLineCoord p.1 := by
  have := D.compactSpace_rim
  rw [← mem_range_shrink D.isOpenEmbedding_collar δ h0 h1 p, ← D.range_place]
  constructor
  · rintro ⟨-, ⟨z, rfl⟩, e⟩
    exact ⟨z, D.injective_place ((D.push_place δ z).symm.trans e)⟩
  · rintro ⟨z, e⟩
    exact ⟨_, ⟨z, rfl⟩, (D.push_place δ z).trans (congrArg D.place e)⟩

include h0 h1 in
theorem exists_collar_eq {w : P.around.W} (hw : w ∈ P.carrier) (h : w ∉ D.push δ '' P.carrier) :
    ∃ p : EuclideanHalfSpace 1 × P.rim, halfLineCoord p.1 < δ p.2 ∧ D.place (D.collar p) = w := by
  have := D.compactSpace_rim
  obtain ⟨z, rfl⟩ := D.range_place.ge hw
  by_cases hz : z ∈ range D.collar
  · obtain ⟨p, rfl⟩ := hz
    exact ⟨p, not_le.1 fun h' => h ((D.mem_image_push_iff δ h0 h1 p).2 h'), rfl⟩
  · obtain ⟨z', e⟩ := mem_range_shrink_of_notMem D.isOpenEmbedding_collar δ hz
    exact absurd ⟨_, D.range_place.le ⟨z', rfl⟩, (D.push_place δ z').trans (congrArg D.place e)⟩ h

end Model

end FurtherTheorems.GraphHQFT.Region

end
