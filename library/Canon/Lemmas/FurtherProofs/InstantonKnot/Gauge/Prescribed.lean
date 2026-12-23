/-
Riemannian metrics which are prescribed along a piece.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gram

/-!
# Metrics which are prescribed along a piece

A metric may be prescribed near a closed part of an open piece of a manifold, if the piece keeps the
orientation of the frames.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsPositive.exists_isIdentification`.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

/-- **A metric which is prescribed near a closed part of a piece.** -/
theorem MetricFrame.IsPositive.exists_isIdentification (hj : T'.IsPositive T j) {C : Set M}
    (hC : IsClosed C) (hCj : C ⊆ j.target) :
    ∃ (T₁ : MetricFrame I M n) (s : Set N) (hs : IsOpen s), C ⊆ (j.restrOpen s hs).target ∧
      T'.IsIdentification T₁ (j.restrOpen s hs) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨φ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := I)
    (n := (⊤ : ℕ∞)) j.open_target.isClosed_compl hC (disjoint_compl_left_iff_subset.2 hCj)
  obtain ⟨O, hO, hCO, hO1⟩ := eventually_nhdsSet_iff_exists.1 h1
  obtain ⟨G, -, hG⟩ := MetricFrame.exists_isIsometry_stretch hj φ.contMDiff (fun y => (h2 y).1)
    (fun y => (h2 y).2) fun y hy => by_contra fun h =>
      notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h) hy
  have hs := j.isOpen_inter_preimage hO
  obtain ⟨S, hS, hm, hT, -⟩ := (hG hs fun x hx => hO1 _ hx.2.2).exists_regauge
  refine ⟨_, _, hs, fun y hy => ⟨hCj hy, j.map_target (hCj hy), ?_⟩, hT⟩
  rw [mem_preimage, j.right_inv (hCj hy)]
  exact hCO hy

end FurtherProofs.InstantonKnot
