/-
The exponentiated Chern–Simons action of a three-manifold with the opposite orientation.
-/
import Canon.Lemmas.ChernSimons.FieldActions

/-!
# The action of the reversed manifold

A fundamental chain of `-X` is minus one of `X`, so the entries of the action of `-X` are the
conjugates of those of `X`: the isometry from the line of `-∂X` to the conjugate of the line of
`∂X` takes the one action to the conjugate of the other, and for a closed manifold the invariant in
`ℝ/ℤ` changes sign.

## Main results

* `FurtherTheorems.ClassicalChernSimons.isReversal_apply_action`
* `FurtherTheorems.ClassicalChernSimons.isClosedActionValue_neg`
-/

open Bundle MulOpposite Manifold ComplexConjugate ChernSimons ChernSimons.UniversalData
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

/-- The reversal of the orientation of the boundary takes the action of `-X` to that of `X`. -/
theorem isReversal_apply_action {W : ThreeManifoldField I G}
    {s : D.line W.boundary.surface.orientation W.boundary.connection}
    {t : D.line W.boundary.reverse.surface.orientation W.boundary.reverse.connection}
    {Φ : D.line W.boundary.reverse.surface.orientation W.boundary.reverse.connection
      →ₛₗ[starRingEnd ℂ] D.line W.boundary.surface.orientation W.boundary.connection}
    (hΦ : IsReversal D W.boundary Φ) (hs : IsActionOf D W s)
    (ht : D.IsExponentiatedAction (-W.orientation) W.contMDiff_incl W.restriction W.connection
      (oY := W.boundary.reverse.surface.orientation) W.isBoundary.neg W.mem_connectionMaps
      W.proj_restriction t) : Φ t = s := by
  obtain ⟨F⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
  obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold W.isSmooth F
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  obtain ⟨x, hx⟩ := y.exists_chainBoundary_eq_push W.contMDiff_incl W.isBoundary
  obtain ⟨y', hy'⟩ := y.exists_neg
  obtain ⟨x', hx'⟩ := x.exists_neg
  let F' : PrincipalBundle.connectionMaps D.connection W.boundary.connection :=
    ⟨F.1 ∘ W.restriction, PrincipalBundle.comp_mem_connectionMaps F.2 W.mem_connectionMaps⟩
  refine lineOf_ext_apply (F := F') (y := y) ?_
  rw [hΦ t F' y y' hy', hs F F' x y f hf rfl hx hfF,
    ht F F' x' y' f hf rfl (by rw [hx', hy', map_neg, map_neg, hx]) hfF, hx', map_neg,
    cochainPhase_eq, cochainPhase_eq, map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj,
    Complex.conj_conj]

section Closed

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type}
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E]

/-- With the opposite orientation the Chern–Simons invariant of a connection on a closed manifold
changes sign. -/
theorem isClosedActionValue_neg {o : Orientation IX X}
    {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} {CS : AddCircle (1 : ℝ)}
    (h : D.IsClosedActionValue o A CS) : D.IsClosedActionValue (-o) A (-CS) := by
  obtain ⟨hX, ⟨F, x, f, hf, hfF⟩, hval⟩ := h
  refine ⟨hX, ⟨F, x.exists_neg.choose, f, hf, hfF⟩, fun F x f hf hfF => ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x' : SmoothFundamentalCycle o 3, x'.chain = -x.chain := ⟨⟨-x.chain, by
    have h := x.isFundamentalCycle.neg_orientation
    rwa [Orientation.neg_neg, ← map_neg] at h⟩, rfl⟩
  rw [← hval F x' f hf hfF, hx', map_neg, map_neg, AddCircle.coe_neg, neg_neg]

end Closed

end FurtherTheorems.ClassicalChernSimons
