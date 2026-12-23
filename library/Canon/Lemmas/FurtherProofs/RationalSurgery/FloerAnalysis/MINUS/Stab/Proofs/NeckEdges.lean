/-
The tori of the model of a long neck and the times at which a disc is in the outer band.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckHolomorphic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckSum

/-!
# The tori and the outer band

A tuple of a torus of the model has the point on the new circle inside `‖ζ‖ < t ^ 3`, the old
points outside the coordinate disc and its sum on the cross.  A disc of the path meets the divisor
of a point of the outer band at finitely many times, since the path is `i` there.

## Main definitions

* `FloerAnalysis.Stab.IsOuterTuple`: split, sum near the cross, no point in a band.

## Main results

* `FloerAnalysis.Stab.IsNeckModel.isOuterTuple_of_mem_torus`: the tori.
* `FloerAnalysis.Stab.IsNeckModel.isolated_band_times`: isolated times.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram}

/-- A tuple that is split at `t ^ 3`, with sum within one half of the cross and no point in the
band `t ^ 4 < ‖ζ‖ < r`. -/
structure IsOuterTuple (c c₀ : BoundaryCoordinates D.Surface 1) (β : ℂ → ℝ) (t r : ℝ)
    (y : SymmetricProductSpace (ModelSurface c) (D.d + 1)) : Prop where
  /-- It is split. -/
  split : y ∈ (splitChart (d := D.d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _)).target
  /-- The sum is near the cross. -/
  near : torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ crossNbhd (1 / 2)
  /-- No point is in the band. -/
  notMem : ∀ a ∈ points y, a ∉ neckBand c c₀ (t ^ 4) r

variable {A : AnalyticData D} {J : MinusContinuation.DiagramPath D} {S : StabSetup D A J}
  {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)

include hM

/-- The tuples of the tori are outer tuples for every band. -/
theorem IsNeckModel.isOuterTuple_of_mem_torus {r : ℝ}
    {q : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hq : q ∈ torus (range ∘ (modelDiagram D c hc hdis).lower) ∪
      torus (range ∘ (modelDiagram D c hc hdis).upper)) :
    IsOuterTuple c S.coord β t r q := by
  suffices key : ∀ {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus},
      (∀ i s, γ i s ∉ (S.coord.coord 0).source) → Disjoint (torusCoordinates.coord 0).source
        (range δ) → range δ ⊆ crossNbhd (1 / 2) →
      q ∈ torus (range ∘ modelCircles D c γ δ) → IsOuterTuple c S.coord β t r q by
    obtain ⟨hl, hu, -⟩ := notMem_coord_source D S.coord S.disjoint
    have hcross := torusCircles_subset_crossNbhd (η := 1 / 2) (by norm_num)
    rcases hq with hq | hq
    exacts [key hl disjoint_torusCoord_source.1 hcross.1 hq,
      key hu disjoint_torusCoord_source.2 hcross.2 hq]
  intro γ δ hγ hδ hδc hq
  obtain ⟨h1, -, -, -, h5⟩ := hM.radii
  have hρ : 4 * t ^ 20 ≤ t ^ 3 := by
    linarith [hM.four_mul_le, hM.radii.2.2.1, hM.radii.2.2.2.1, pow_pos hM.pos 5]
  have hsrc : ∀ {a : D.Surface}, a ∉ (S.coord.coord 0).source →
      a ∈ (outerPiece c S.coord (t ^ 3)).source := fun ha =>
    (hM.shrunk.mem_outerPiece_source hρ (by linarith)).2 fun h => ha h.1
  have hδs : range δ ⊆ (newMap c).source := fun e he => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates fun h => Set.disjoint_left.1 hδ h he
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨s, hs⟩ : p (Fin.last D.d) ∈ range (newMap c ∘ δ) := by
    simpa [modelCircles] using hp (Fin.last D.d)
  have hold : ∀ i : Fin D.d, ∃ a, a ∉ (S.coord.coord 0).source ∧
      p i.castSucc = oldMap c a := fun i => by
    obtain ⟨s, hs⟩ : p i.castSucc ∈ range (oldMap c ∘ γ i) := by
      simpa [modelCircles] using hp i.castSucc
    exact ⟨_, hγ i s, hs.symm⟩
  have hlast : p (Fin.last D.d) ∈ innerSide c S.coord (t ^ 3) :=
    Or.inl (hs ▸ (newMap c).map_source (hδs (mem_range_self s)))
  have hout : ∀ i : Fin D.d, p i.castSucc ∈ (outerPiece c S.coord (t ^ 3)).target := fun i => by
    obtain ⟨a, ha, he⟩ := hold i
    rw [he]
    exact (outerPiece c S.coord (t ^ 3)).map_source (hsrc ha)
  have hsplit : SymmetricProductSpace.mk p ∈ (splitChart (d := D.d)
      (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord (t ^ 3))
      (disjoint_outerPiece_innerSide c S.coord _)).target := by
    classical
    refine (mem_splitChart_target_iff _ _ _).2 ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := mem_points_mk.1 ha
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      exacts [Or.inl (hout i), Or.inr hlast]
    · rw [points_mk, ← Fin.univ_val_map, Multiset.countP_map, ← Finset.filter_val,
        ← Finset.card_def]
      refine Finset.card_eq_one.2 ⟨Fin.last D.d, Finset.ext fun j => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => ?_, fun h => h ▸ hlast⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      exacts [absurd h (disjoint_left.1 (disjoint_outerPiece_innerSide c S.coord _) (hout i)), rfl]
  refine ⟨hsplit, ?_, fun a ha => ?_⟩
  · rw [torusSum_eq_of_forall_eq (k := Fin.last D.d) fun j hj => ?_, ← hs, Function.comp_apply,
      pinchMap_newMap c _ (hδs (mem_range_self s))]
    · exact hδc (mem_range_self s)
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      obtain ⟨a, ha, he⟩ := hold i
      rw [he]
      exact hM.pinch_outer (hsrc ha)
  · obtain ⟨j, rfl⟩ := mem_points_mk.1 ha
    rintro ⟨b, ⟨hb, hb₀, hlo, hhi⟩, he⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · obtain ⟨a, ha, he'⟩ := hold i
      exact ha ((oldMap c).injOn hb (hsrc ha).1 (he.trans he') ▸ hb₀)
    · have h := (hM.shrunk.norm_lt_of_mem_newMap_target hb
        (he ▸ hs ▸ (newMap c).map_source (hδs (mem_range_self s)))).2
      linarith [hM.radii.2.1, hM.radii.2.2.1, hM.pos, pow_pos hM.pos 5]

omit hM in
/-- The points of the outer band are off the circles of the model. -/
theorem neckBand_offCurves {q : ModelSurface c}
    (hq : q ∈ neckBand c S.coord (t ^ 4) 2) :
    q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) := by
  obtain ⟨b, ⟨hb, hb₀, -, -⟩, rfl⟩ := hq
  obtain ⟨hl, hu, -⟩ := notMem_coord_source D S.coord S.disjoint
  change oldMap c b ∈ modelOff D c
  by_cases hb' : b ∈ (c.coord 0).source
  · exact neckSet_subset_offCurves (hc := hc) (hdis := hdis) (oldMap_mem_neckSet hb hb')
  · refine (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis)
      (mem_oldPiece_source c hc hb')).2 ?_
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, Function.comp_apply,
      mem_range, not_or, not_exists]
    exact ⟨fun i s h => hl i s (h ▸ hb₀), fun i s h => hu i s (h ▸ hb₀)⟩

/-- **Isolated times.**  A disc of the path meets the divisor of a point of the outer band at
finitely many times. -/
theorem IsNeckModel.isolated_band_times {x y : (modelDiagram D c hc hdis).Generator}
    {φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1 φ)
    {q : ModelSurface c} (hq : q ∈ neckBand c S.coord (t ^ 4) 2) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm u z)}.Finite := by
  have hoff : (∀ i, q ∉ (range ∘ (modelDiagram D c hc hdis).lower) i) ∧
      ∀ i, q ∉ (range ∘ (modelDiagram D c hc hdis).upper) i :=
    notMem_of_mem_offCurves (neckBand_offCurves (hc := hc) (hdis := hdis) hq)
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (S := (modelDiagram D c hc hdis).Surface)
    hoff.1 hoff.2 φ
  obtain ⟨-, hW, hcls, -⟩ := id hu
  set V : Set (SymmetricProductSpace (modelDiagram D c hc hdis).Surface
    (modelDiagram D c hc hdis).d) := {y | ∃ a ∈ points y, a ∈ neckBand c S.coord (t ^ 4) 2}
  exact (Bubble.finite_and_ncard_preimage_le (S := (modelDiagram D c hc hdis).Surface) (V := V)
    (Bubble.isOpen_setOf_exists_mem (S := (modelDiagram D c hc hdis).Surface)
      (isOpen_neckBand _ _))
    hoff.1 hoff.2 (fun p ⟨j, hj⟩ => ⟨q, mem_points_mk.2 ⟨j, hj⟩, hq⟩) hn hW hcls
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace (S := (modelDiagram D c hc hdis).Surface)
      (fun s hs y' ⟨a, ha, hab⟩ v => hM.eq_I_band s hs y' ⟨a, ha, Or.inr hab⟩ v) hu)).1

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
