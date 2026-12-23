/-
Regions on which the line bundles of the dots of a foam are read.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.Manifold.NoncriticalFunction
import Canon.Lemmas.FurtherTheorems.DottedFoams.BallCover
import Canon.Lemmas.FurtherTheorems.DottedFoams.DotBall
import Canon.Lemmas.FurtherTheorems.DottedFoams.MarkedRegion
import Canon.Lemmas.FurtherTheorems.DottedFoams.RegularPart

/-!
# Regions for dots

The part of the completed cobordism of a foam between two times is connected away from the singular
set.  So a shell around a dot there and a compact set that determines the marking lie in one
connected region, whose closure is compact and avoids the singular set.

## Main results

* `FurtherTheorems.DottedFoams.exists_dotRegion`: the region.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {ρ : ℝ → ℝ} {r₀ r₁ : ℝ}

/-- In the balls at infinity the singular set is the Hopf link. -/
theorem mem_foamSharpSet_iff_of_closedBall (hρ : IsBallPath F r₀ r₁ ρ) {p : CylinderSpace}
    (hp : p.2 ∈ fromInfinity '' Metric.closedBall 0 (ρ p.1)) :
    p ∈ foamSharpSet F ρ ↔ p.2 ∈ sharpSet Web.empty (ρ p.1) := by
  have key : ∀ x, (p.1, x) ∈ F.carrier ∨ p.1 < 0 ∧ x ∈ K₀.carrier ∨ 1 < p.1 ∧ x ∈ K₁.carrier →
      toSphere x ≠ p.2 := by
    obtain ⟨ε, hε, hc⟩ := F.exists_collar
    rintro x (h | ⟨h, hx⟩ | ⟨h, hx⟩) e
    · exact hρ.2.2.2.2 _ x h (e ▸ hp)
    · refine hρ.2.2.2.2 0 x (((hc 0 x).1 le_rfl hε).2 hx) ?_
      rwa [e, hρ.2.2.1 0 le_rfl, ← hρ.2.2.1 p.1 h.le]
    · refine hρ.2.2.2.2 1 x (((hc 1 x).2 (by linarith) le_rfl).2 hx) ?_
      rwa [e, hρ.2.2.2.1 1 le_rfl, ← hρ.2.2.2.1 p.1 h.le]
  refine or_congr (iff_of_false ?_ ?_) Iff.rfl
  · rintro ⟨x, hx, e⟩
    exact key x hx e
  · rintro ⟨x, hx, -⟩
    exact hx.elim

/-- **The region of a dot.**  For a ball at times between `a` and `b` which the singular set cuts in
a flat disc there is a connected open set at such times, with compact closure off the singular set,
that determines the lifts over the marked tube and over the ball. -/
theorem exists_dotRegion (hρ : IsBallPath F r₀ r₁ ρ) {a b : ℝ} (hab : a < b)
    (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ))
    {B : Set CylinderSpace} (hB : IsOpen B) (hBi : ∀ p ∈ B, a < p.1 ∧ p.1 < b)
    (h : ↥(Metric.ball (0 : Coord 4) 1) ≃ₜ ↥B)
    (hS : ∀ z, (h z : CylinderSpace) ∈ foamSharpSet F ρ ↔ z.1 2 = 0 ∧ z.1 3 = 0) :
    ∃ R : Set CylinderSpace, IsOpen R ∧ IsConnected R ∧ IsCompact (closure R) ∧
      Disjoint (closure R) (foamSharpSet F ρ) ∧ (∀ p ∈ closure R, a < p.1 ∧ p.1 < b) ∧
      (∀ (P : BifoldBundle A) (L L' : SpinLift P (markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ))),
        L.IsCompatible L' (R ∩ (markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ))) (fun _ _ => 1) →
          L.IsCompatible L' (markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ)) fun _ _ => 1) ∧
      ∀ (P : BifoldBundle A) (L L' : SpinLift P (B \ foamSharpSet F ρ)),
        L.IsCompatible L' (R ∩ (B \ foamSharpSet F ρ)) (fun _ _ => 1) →
          L.IsCompatible L' (B \ foamSharpSet F ρ) fun _ _ => 1 := by
  have hc : ConnectedSpace ThreeSphere := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 zero_le_one)
  have : LocallyConnectedSpace ThreeSphere :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  -- the regular points at these times
  have hO : IsOpen (Ioo a b ×ˢ (univ : Set ThreeSphere)) := isOpen_Ioo.prod isOpen_univ
  have hV := isOpen_sdiff_singular A hO
  have hVc := isConnected_sdiff_singular A hO ((isConnected_Ioo hab).prod isConnected_univ)
  obtain ⟨T, hT, hTS, hTt, hTd⟩ := exists_markedRegion hρ.1.continuous hρ.2.1
    (fun p => mem_foamSharpSet_iff_of_closedBall hρ) ((a + b) / 2)
  obtain ⟨hk, hkB⟩ := isCompact_closure_ballShell hB h hS
  have hsub : closure (ballShell hB h hS) ∪ T ⊆
      Ioo a b ×ˢ (univ : Set ThreeSphere) \ foamSharpSet F ρ := by
    rintro p (hp | hp)
    · exact ⟨⟨hBi p (hkB hp).1, mem_univ _⟩, (hkB hp).2⟩
    · refine ⟨⟨?_, mem_univ _⟩, disjoint_left.1 hTS hp⟩
      rw [hTt p hp]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨v, hv⟩ := hVc.nonempty
  obtain ⟨R, hR, hRc, hKR, hRk, hRV⟩ := Manifold.exists_isCompact_isPreconnected_superset_of_isOpen
    hV hVc.isPreconnected (hk.union hT) hsub hv
  have hbR : ballShell hB h hS ⊆ R := subset_closure.trans (subset_union_left.trans hKR)
  refine ⟨R, hR, ⟨(isConnected_ballShell hB h hS).nonempty.mono hbR, hRc⟩, hRk,
    disjoint_left.2 fun p hp => (hRV hp).2, fun p hp => (hRV hp).1.1,
    fun P L L' hL => hTd A P L L' R (subset_union_right.trans hKR) hL, fun P L L' hL =>
    isCompatible_of_ballShell hB h hS
      (GaugeAnalysis.BifoldConnection.isCompatible_mono (inter_subset_inter_left _ hbR) hL)⟩

end FurtherTheorems.DottedFoams
