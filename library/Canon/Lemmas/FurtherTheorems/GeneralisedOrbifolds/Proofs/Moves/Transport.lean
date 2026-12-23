/-
The pairs of a system of tetrahedra carried by homeomorphisms and numberings.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Copies
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedUnstar

/-!
# Transport of pairs

The pairs of a system do not change when its tetrahedra are numbered otherwise, nor under a
homeomorphism that fixes the boundary.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandPairs_of_isReindex`: numberings.
* `FurtherTheorems.GeneralisedOrbifolds.strandPairs_map`: homeomorphisms.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Reindex

variable {W : Type} [TopologicalSpace W] {B : Set W} {T R : TetraSystem W B}
  {σ : Fin T.card ≃ Fin R.card}

/-- A weighting in another numbering. -/
theorem isCentreWeighting_of_isReindex (hre : IsReindex T R σ) {w : Fin T.card → Fin 4 → Fin 4 → ℕ}
    (hw : IsCentreWeighting T w) : IsCentreWeighting R (w ∘ σ.symm) := by
  have hcentre : ∀ t a b, R.edgeCentre (σ t) a b = T.edgeCentre t a b := fun t a b => by
    rw [edgeCentre, edgeCentre, (hre t).1]
  intro x hx
  obtain ⟨t, a, b, hab, rfl⟩ := R.mem_edgeCentres.1 hx
  obtain ⟨t, rfl⟩ := σ.surjective t
  rw [hcentre, ← hw _ (T.mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩), centreShare, ← σ.sum_comp]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
  rw [comp_apply, σ.symm_apply_apply, hcentre]

/-- The vertices do not depend on the numbering. -/
theorem vertexPoints_of_isReindex (hre : IsReindex T R σ) : vertexPoints R = vertexPoints T := by
  ext x
  simp only [mem_vertexPoints]
  refine ⟨?_, fun ⟨t, a, h⟩ => ⟨σ t, a, by rw [(hre t).1, h]⟩⟩
  rintro ⟨t, a, rfl⟩
  obtain ⟨t, rfl⟩ := σ.surjective t
  exact ⟨t, a, by rw [(hre t).1]⟩

/-- Colours in another numbering. -/
theorem exists_reindexData {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (hre : IsReindex T R σ) (d : T.DualData C) : ∃ d' : R.DualData C,
      (∀ a, d'.obj (σ a.1, a.2) = d.obj a) ∧
        ∀ t, Arrow.mk (d'.coupon (σ t)) = Arrow.mk (d.coupon t) := by
  have hport : ∀ t top i, R.port t top i = T.port (σ.symm t) top i := fun t top i =>
    (hre.symm.port t top i).symm
  obtain ⟨d', hobj, hcoupon⟩ := exists_dualData R (fun a => d.obj (σ.symm a.1, a.2)) (fun a b hab =>
    d.obj_mate _ _ (by rw [hre.symm.mate_map a, hab]; rfl))
    (fun t => Arrow.mk (d.coupon (σ.symm t))) (fun t => by simp only [hport]; rfl)
    fun t => by simp only [hport]; rfl
  exact ⟨d', fun a => by simp [hobj], fun t => by rw [hcoupon, σ.symm_apply_apply]⟩

end Reindex

section Map

variable {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] {B : Set W} {B' : Set W'}
  {T : TetraSystem W B} (e : W ≃ₜ W') (hB : e '' B = B')

include hB in
/-- A homeomorphism keeps the weights of points. -/
theorem pointWeight_map (x : W) : pointWeight B' (e x) = pointWeight B x := by
  classical
  refine if_congr ?_ rfl rfl
  conv_lhs => rw [← hB]
  exact e.injective.mem_set_image

/-- A homeomorphism keeps weightings. -/
theorem isCentreWeighting_map_iff {w : Fin T.card → Fin 4 → Fin 4 → ℕ} :
    IsCentreWeighting (T.map e hB) w ↔ IsCentreWeighting T w := by
  have hshare : ∀ x, centreShare (T.map e hB) w (e x) = centreShare T w x := fun x => by
    classical
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ =>
      if_congr (and_congr_right' e.injective.eq_iff) rfl rfl
  constructor
  · intro h x hx
    obtain ⟨t, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hx
    rw [← hshare, ← pointWeight_map e hB]
    exact h _ ((T.map e hB).mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩)
  · intro h x hx
    obtain ⟨t, a, b, hab, rfl⟩ := (T.map e hB).mem_edgeCentres.1 hx
    refine (hshare _).trans ((h _ (T.mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩)).trans ?_)
    exact (pointWeight_map e hB _).symm

/-- A homeomorphism keeps the weights of the vertices. -/
theorem sum_vertexPoints_map :
    ∑ x ∈ vertexPoints (T.map e hB), pointWeight B' x = ∑ x ∈ vertexPoints T, pointWeight B x := by
  classical
  have h : vertexPoints (T.map e hB) = (vertexPoints T).map e.toEquiv.toEmbedding := by
    ext x
    simp only [mem_vertexPoints, Finset.mem_map]
    constructor
    · rintro ⟨t, a, rfl⟩
      exact ⟨_, ⟨t, a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, a, rfl⟩, rfl⟩
      exact ⟨t, a, rfl⟩
  rw [h, Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ => pointWeight_map e hB x

end Map

section Pairs

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} (n : ℤ)
  {T R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- **The pairs do not depend on the numbering.** -/
theorem strandPairs_of_isReindex {σ : Fin T.card ≃ Fin R.card} (hre : IsReindex T R σ) :
    strandPairs Z Z' n R = strandPairs Z Z' n T := by
  suffices key : ∀ {T R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
      {σ : Fin T.card ≃ Fin R.card}, IsReindex T R σ →
        strandPairs Z Z' n T ⊆ strandPairs Z Z' n R from (key hre.symm).antisymm (key hre)
  rintro T R σ hre p ⟨d, w, hw, hd, h₂, g, hg, h₁⟩
  obtain ⟨d', hobj, hcoupon⟩ := exists_reindexData hre d
  refine ⟨d', w ∘ σ.symm, isCentreWeighting_of_isReindex hre hw,
    ⟨fun a ha => ?_, hre.marksMatch hobj hd.marksMatch⟩, hre.isGraphMap hobj hcoupon h₂, g,
    hre.isGraphMap (S := strandSurface D S) (S' := strandSurface D S') (V := V)
      (d := strandData d w) (d' := strandData d' (w ∘ σ.symm))
      (fun a => congrArg (strandLine D).obj (hobj a)) (fun t => ?_) hg, ?_⟩
  · obtain ⟨a, rfl⟩ := IsReindex.exists_face (σ := σ) a
    simp only [hre.chart]
    exact hd.free_smooth a ((hre.mate_eq_none a).1 ha)
  · have h := isStrandArrow_strandData d' (w ∘ σ.symm) (σ t)
    rw [comp_apply, σ.symm_apply_apply, (hre t).2, hcoupon,
      show (fun j => d'.obj (σ t, j)) = fun j => d.obj (t, j) from funext fun j => hobj (t, j)] at h
    exact h.eq (isStrandArrow_strandData d w t)
  · rw [h₁, systemFactor, systemFactor, vertexPoints_of_isReindex hre]

/-- **Homeomorphisms that fix the boundary keep the pairs.** -/
theorem strandPairs_map (e : V.carrier ≃ₜ V.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x) :
    strandPairs Z Z' n (T.map e hB) = strandPairs Z Z' n T := by
  have hin : ∀ y, e (V.inEnd y) = V.inEnd y := fun y => hfix _ (BordismB.inEnd_mem_boundary V y)
  have hout : ∀ y, e (V.outEnd y) = V.outEnd y := fun y => hfix _ (BordismB.outEnd_mem_boundary V y)
  have hfactor : systemFactor D (T.map e hB) = systemFactor D T := by
    rw [systemFactor, systemFactor, sum_vertexPoints_map]
  ext p
  constructor
  · rintro ⟨d, w, hw, hd, h₂, g, hg, h₁⟩
    let d₀ : T.DualData D.CrossingObject := ⟨d.obj, d.obj_mate, d.coupon⟩
    exact ⟨d₀, w, (isCentreWeighting_map_iff e hB).1 hw, (hasSmoothEnds_map_iff d₀ e hB hfix).1 hd,
      (DualData.isGraphMap_map_iff (d := d₀) e hB hin hout _).1 h₂, g,
      (DualData.isGraphMap_map_iff (S := strandSurface D S) (S' := strandSurface D S') (V := V)
        (d := strandData d₀ w) e hB hin hout _).1 hg, by rw [h₁, hfactor]⟩
  · rintro ⟨d, w, hw, hd, h₂, g, hg, h₁⟩
    exact ⟨d.map e hB, w, (isCentreWeighting_map_iff e hB).2 hw,
      (hasSmoothEnds_map_iff d e hB hfix).2 hd,
      (DualData.isGraphMap_map_iff (d := d) e hB hin hout _).2 h₂, g,
      (DualData.isGraphMap_map_iff (S := strandSurface D S) (S' := strandSurface D S') (V := V)
        (d := strandData d w) e hB hin hout _).2 hg, by rw [h₁, hfactor]⟩

end Pairs

end FurtherTheorems.GeneralisedOrbifolds

end
