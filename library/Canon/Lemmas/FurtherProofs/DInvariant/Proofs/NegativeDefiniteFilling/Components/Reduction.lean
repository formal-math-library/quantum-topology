import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.LinkingFormPieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Components.Spinc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.RelativeRestriction

/-!
# Reduction to connected fillings

A compact manifold whose boundary is connected has one component containing all of it; the others
are closed.  For a negative definite filling the numbers `c₁²` and `b₂` add up over the
components, so a bound on connected fillings gives one on all, once `c₁² + b₂` is not positive on
connected closed negative definite manifolds.

## Main results

* `FurtherProofs.DInvariant.Manifold.Orientation.IsBoundary.piece`: the oriented boundary of a
  piece containing it.
* `FurtherProofs.DInvariant.FloerAnalysis.chernSquare_add_le_of_components`: the reduction. -/

open scoped Manifold ContDiff Topology

open Set TopologicalSpace AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- A vector points out of an open piece exactly when it points out of the manifold. -/
theorem isOutwardPointing_opens_iff (U : Opens X) (p : U) (v : EuclideanSpace ℝ (Fin 4)) :
    IsOutwardPointing (𝓡∂ 4) p v ↔ IsOutwardPointing (𝓡∂ 4) (p : X) v := by
  unfold IsOutwardPointing
  rw [← ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val, extChartAt_opens_apply]

/-- An oriented boundary lying in a piece is the oriented boundary of that piece. -/
theorem Orientation.IsBoundary.piece {o : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
    (hj : o.IsBoundary j oX) (hsm : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) {U : Opens X}
    (hjU : ∀ y, j y ∈ U) : o.IsBoundary (fun y => (⟨j y, hjU y⟩ : U)) (oX.restrictOpens U) := by
  obtain ⟨-, hemb, hrange, hinj, h, hor⟩ := hj
  have hder : ∀ y, mfderiv (𝓡 3) (𝓡∂ 4) (fun y => (⟨j y, hjU y⟩ : U)) y =
      mfderiv (𝓡 3) (𝓡∂ 4) j y := FloerAnalysis.mfderiv_codRestrict_opens hjU hsm
  refine ⟨fun y => ((ContMDiffWithinAt.subtypeVal_comp_iff U (fun y => (⟨j y, hjU y⟩ : U)) _ y).1
    (hsm y)).of_le (by simp),
    hemb.codRestrict _ hjU, ?_, fun y => ?_, h, fun y b c hc hci => ?_⟩
  · ext p
    rw [mem_range]
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨y, rfl⟩
      exact ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
        (hrange.subset (mem_range_self y))
    · obtain ⟨y, hy⟩ := hrange.ge (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hp)
      exact ⟨y, Subtype.ext hy⟩
  · rw [hder]
    exact hinj y
  · refine hor y b c ((isOutwardPointing_opens_iff U _ _).1 hc) fun i => (hci i).trans ?_
    rw [hder]
    rfl

end FurtherProofs.DInvariant.Manifold

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- **A filling may be taken connected.**  If `q + b₂ ≤ 4 d` holds for connected negative definite
fillings of `(Y, o)` with a structure restricting to `t`, and `q + b₂ ≤ 0` for connected closed
negative definite manifolds, then the first holds for all fillings. -/
theorem chernSquare_add_le_of_components {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {t : Manifold.VectorFieldClass (𝓡 3) Y} {d : ℚ}
    (hconn : ∀ (X' : Type) [TopologicalSpace X'] [T2Space X'] [CompactSpace X'] [ConnectedSpace X']
      [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X']
      (oX' : Manifold.Orientation (𝓡∂ 4) X') (j' : Y → X'), o.IsBoundary j' oX' →
        IsNegativeDefinite oX' → ∀ s' : SpinCStructure oX', RestrictsTo o j' s' t →
          ∀ q, IsChernSquare oX' s' q →
            q + Module.finrank ℤ (singularCohomologyB ℤ X' ℤ 2) ≤ 4 * d)
    (hclosed : ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
      [ChartedSpace (EuclideanHalfSpace 4) Z] [IsManifold (𝓡∂ 4) ∞ Z]
      [BoundarylessManifold (𝓡∂ 4) Z] (oZ : Manifold.Orientation (𝓡∂ 4) Z),
        IsNegativeDefinite oZ → ∀ (s' : SpinCStructure oZ) (q : ℚ), IsChernSquare oZ s' q →
          q + Module.finrank ℤ (singularCohomologyB ℤ Z ℤ 2) ≤ 0)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {j : Y → X} (hbdry : o.IsBoundary j oX)
    (hX : IsNegativeDefinite oX) {s : SpinCStructure oX} (hs : RestrictsTo o j s t) {q : ℚ}
    (hq : IsChernSquare oX s q) :
    q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d := by
  classical
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) X
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents X)
  let U : ConnectedComponents X → Opens X := componentOpens
  have hd : Pairwise fun a b => Disjoint (U a : Set X) (U b) := fun a b hab =>
    Disjoint.preimage ConnectedComponents.mk (disjoint_singleton.2 hab)
  have hc : ∀ x, ∃ a, x ∈ U a := fun x => ⟨_, rfl⟩
  have := compactSpace_piece hd hc
  have hconnU : ∀ a, ConnectedSpace (U a) := fun a => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    refine isConnected_iff_connectedSpace.1 ?_
    show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  set a₀ := ConnectedComponents.mk (j y₀)
  have hjU : ∀ y, j y ∈ U a₀ := fun y =>
    PreconnectedSpace.constant inferInstance
      (f := ConnectedComponents.mk ∘ j)
      (ConnectedComponents.continuous_coe.comp hbdry.1.continuous)
  have hsm : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j := hs.1.1
  obtain ⟨qp, rfl, hqp⟩ := hq.exists_sum_pieces hd hc
  rw [finrank_eq_sum_pieces hd hc (isRelativeRestrictionBijective_boundary hY hbdry),
    Nat.cast_sum, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  have h₀ := hconn (U a₀) _ _ (hbdry.piece hsm hjU) (hX.piece hd hc a₀) _
    (hs.piece (Manifold.isClopen_of_pairwise_disjoint U hd hc a₀) hjU) _ (hqp a₀)
  refine (add_le_add h₀ (Finset.sum_nonpos fun a ha => ?_)).trans_eq (add_zero _)
  have : BoundarylessManifold (𝓡∂ 4) (U a) :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty (eq_empty_iff_forall_notMem.2 fun p hp => by
      obtain ⟨y, hy⟩ := hbdry.2.2.1.ge
        (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hp)
      refine disjoint_left.1 (hd (Finset.ne_of_mem_erase ha)) p.2 ?_
      rw [← hy]
      exact hjU y)
  exact hclosed (U a) _ (hX.piece hd hc a) _ _ (hqp a)

end FurtherProofs.DInvariant.FloerAnalysis

end
