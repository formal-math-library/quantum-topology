/-
Every bend off the basepoint has the isomorphism of a stabilisation.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SphereDisc
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SphereEdge
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.ChainFunctor
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.PlacedBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.BendRescale
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.SplitRegular
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationFamilies

/-!
# The stabilisation maps of a based manifold

In genus zero the disc in which the ball of a bend meets the surface is made the disc of a
coordinate onto the plane.  There the bend is a stabilisation with constant discs, so it has an
isomorphism, as in positive genus.  This is all that the functor of steps asks of stabilisations.

## Main results

* `FurtherProofs.FloerNaturality.exists_isPlacedIso_of_genus_eq_zero`: bends of balls.
* `FurtherProofs.FloerNaturality.exists_isPlacedIso_of_bend`: all bends.
* `FurtherProofs.FloerNaturality.isChainBendClass`: the isomorphisms for the functor of steps.
-/

open CategoryTheory Metric Set Filter FloerAnalysis HeegaardFloer FurtherProofs.SideVertex
open FurtherTheory.FloerNaturality FurtherTheory.FloerNaturality.Placement
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **Bends of sides bounded by a sphere** have isomorphisms of stabilisations placed in their
balls. -/
theorem exists_isPlacedIso_of_genus_eq_zero [Fact (1 ≤ (3 : ℝ≥0∞))] {U V : BasedSide X}
    {N : Canon.SplittingNode X.toClosed} (hU : Canon.IsFlowMovable 3 N.middle.lowSide U.carrier)
    (hN : N.genus = 0) {ψ : OpenPartialHomeomorph X.carrier E3}
    (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source) :
    ∃ (n n' : FloerVertex X f s) (m : vertexComplex n ≅ vertexComplex n'),
      n.side = U ∧ n'.side = V ∧ IsPlacedIso (ψ.symm '' closedBall 0 128) n n' m := by
  -- a chart onto space in the ball, and a flat ball in it
  obtain ⟨χ, hχt, hχψ, hχ⟩ := exists_isBendIn_univ hψ
  have hwχ : X.basepoint ∉ χ.source := fun h => by
    obtain ⟨y, hy, he⟩ := hχψ h
    exact hw (he ▸ ψ.map_target (hψ.closedBall_subset hy))
  have hmv : MOV.IsBendChart (M := X.toClosed) ∅ U.carrier V.carrier χ :=
    ⟨hχ.mem_maximalAtlas, hχ.closedBall_subset, hχ.mem_iff, hχ.mem_iff_of_notMem, disjoint_empty _⟩
  obtain ⟨c, hc, hcs, hct, -, hc0, hcU, hcin, hcV⟩ := exists_flatBall hmv
  have hcball : c.symm '' closedBall 0 (9 / 8) ⊆ χ.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact hcs ▸ c.map_target (hct hv)
  -- the sphere
  obtain ⟨D₀, hD₀, hup₀, hb₀⟩ := exists_sphereDiagram hU hN U.mem_frontier
  have hfr : ∀ {D : AnalyticDiagram X.orientation}, D.upperBody = U.carrierᶜ →
      range D.inclusion = frontier U.carrier := fun {D} h => by
    have hH := D.isDiagram.complexStructure.isHeegaardSplitting
    rw [D.isDiagram.complexStructure.range_eq, ← Grid.frontier_compl_snd hH, h, compl_compl]
  obtain ⟨D, z, hD, hup, hb, hzm, hz, hsum, hmem⟩ := exists_sphereDisc D₀ hD₀ hc (R := 9 / 8)
    (by norm_num) (ball_subset_closedBall.trans hct) (fun x hx => by rw [hfr hup₀, hcU x hx])
    fun h => hwχ (hb₀ ▸ hcball (image_mono ball_subset_closedBall h))
  have hDU : D.upperBody = U.carrierᶜ := hup.trans hup₀
  have h1 : (1 : ℝ) ≤ 9 / 8 := by norm_num
  have hct' := (closedBall_subset_closedBall h1).trans hct
  have hcball' := (image_mono (closedBall_subset_closedBall h1)).trans hcball
  have := (FloerTheory.GradingDefect.isOfType_surface D).connectedSpace
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D
  let n : FloerVertex X f s := ⟨D, J, hb.trans hb₀,
    SphereVertices.isAdmissibleFor_of_genus_eq_zero D hD f s, hJ⟩
  -- its stabilisation
  obtain ⟨n', K, ε, J', hV, hadm, hgen, ⟨hg, hε, h, hp⟩, hlong, hK, hconst⟩ :=
    exists_stabilisation_of_sphereBend FloerTheory.GenericPaths.nonempty_genericPaths n hD
      (V := V.carrier) (ψ := χ) (by
        rw [show n.diagram.upperBodyᶜ = U.carrier from compl_eq_comm.1 hDU.symm]
        exact ⟨(Bridge.Stable.isFlatSide_lowSide N).of_isFlowMovable hU, hχ.mem_maximalAtlas, hχt,
          hχ.mem_iff, hχ.mem_iff_of_notMem⟩) hwχ hzm hz
      (fun hx => hwχ (hb.trans hb₀ ▸ hcball' ((hmem 1 le_rfl _).1 hx))) hsum hc hct' (hmem 1 le_rfl)
      (by
        obtain ⟨x, hx⟩ : c.symm 0 ∈ range D.inclusion := by
          have h0 := hct (mem_closedBall_self (by norm_num))
          rw [hfr hDU, hcU _ (c.map_target h0), c.right_inv h0]
          rfl
        exact ⟨x, image_mono (closedBall_subset_ball one_pos)
          ((hmem 0 zero_le_one x).2 ⟨0, mem_closedBall_self le_rfl, hx.symm⟩), hx.trans hc0⟩)
      (fun x hx hlt => (hmem 1 le_rfl x).2 (hcin _ (hcs ▸ hx) (hfr hDU ▸ mem_range_self x) hlt))
      fun x hx => by
        rw [show n.diagram.upperBodyᶜ = U.carrier from compl_eq_comm.1 hDU.symm]
        exact hcV x hx
  have hd : 0 < n'.diagram.genus + 1 - 1 := by omega
  have hr := FloerTheory.GenericPaths.isRegular_of_mem hd n'.mem_generic
  obtain ⟨T, L, hL, hreg⟩ := FloerTheory.ContinuationEdge.exists_isRegularStripFamily' n'.diagram hd
    hlong.2.1 (fun x y φ u hu ⟨t, ht⟩ => absurd (hconst x y φ u hu t) ht) hr.1 hr.2
  have hball := isPlacementBall_of_upperBody hp hc hct' (hK ▸ hmem 1 le_rfl) fun x hx => by
    rw [hV, show n.diagram.upperBody = U.carrierᶜ from hDU]
    exact not_congr (hcV x hx)
  obtain ⟨m, hm⟩ := exists_isPlacedIso hadm hgen hlong
    ⟨hg, hε, h, hp, c, hball, hcball'.trans hχψ⟩ hL hreg
  exact ⟨n, n', m, side_eq_of_upperBody_eq hDU, side_eq_of_upperBody_eq hV, hm⟩

/-- **Every bend off the basepoint** has the isomorphism of a stabilisation placed in its ball. -/
theorem exists_isPlacedIso_of_bend {U V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}
    (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source) :
    ∃ (n n' : FloerVertex X f s) (m : vertexComplex n ≅ vertexComplex n'),
      n.side = U ∧ n'.side = V ∧ IsPlacedIso (ψ.symm '' closedBall 0 128) n n' m := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨g, hg, hs⟩ := U.exists_isSplittingSet
  obtain ⟨H, m, hm, -⟩ := Canon.IsSplittingSet.exists_middleSurface (M := X.toClosed) hg hs
  have hU : Canon.IsFlowMovable 3 (Canon.SplittingNode.mk H m).middle.lowSide U.carrier := hm.symm
  exact (Nat.eq_zero_or_pos _).elim (exists_isPlacedIso_of_genus_eq_zero hU · hψ hw)
    (exists_isPlacedIso_of_isBendIn (hasGoodNecks X) hU · hψ hw)

/-- **The isomorphisms of stabilisations** are a class for the bends. -/
theorem isChainBendClass : IsChainBendClass (IsPlacedIso (f := f) (s := s)) where
  push hs _ hm := hm.push hs
  exists_of_isBendIn hψ hw :=
    let ⟨n, n', m, hn, hn', hm⟩ := exists_isPlacedIso_of_bend hψ hw
    ⟨n, n', m, BasedDiffeomorphism.id X, hn, BasedSide.ext (hn' ▸ image_id _), hm,
      BasedDiffeomorphism.isIsotopicToId_id X, fun _ _ => Eventually.of_forall fun _ => rfl⟩

end FurtherProofs.FloerNaturality

end
