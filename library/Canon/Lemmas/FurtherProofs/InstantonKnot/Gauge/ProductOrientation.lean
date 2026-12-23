/-
Orientations of products of Riemannian manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductFrame

/-!
# Orientations of products

If the frames of two Riemannian manifolds are positive, so are those of their product.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.prod`: the frames of a product.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] {m n : ℕ}

/-- Positive bases of both factors. -/
private theorem frameSign_append {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {o : _root_.Orientation ℝ V (Fin (finrank ℝ V))} {v : Fin (finrank ℝ V) → V}
    {o' : _root_.Orientation ℝ W (Fin (finrank ℝ W))} {w : Fin (finrank ℝ W) → W}
    (hv : frameSign o v = 1) (hw : frameSign o' w = 1) :
    frameSign (o.prod o') (fun i => Fin.append (fun k => (v k, (0 : W))) (fun k => ((0 : V), w k))
      (Fin.cast finrank_prod i)) = 1 := by
  obtain ⟨b, rfl, rfl⟩ := exists_basis_of_frameSign_eq_one hv
  obtain ⟨c, rfl, rfl⟩ := exists_basis_of_frameSign_eq_one hw
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (frameSign_basis_of_eq
    (b := (b.prod c).reindex (_root_.Orientation.finSumFinrankEquiv ℝ V W))
    (_root_.Orientation.prod_basis_orientation b c).symm)
  obtain ⟨k, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ V W).surjective i
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases k with k | k
  · exact (Fin.append_left _ _ k).trans (Prod.ext (by simp) (by simp))
  · exact (Fin.append_right _ _ k).trans (Prod.ext (by simp) (by simp))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {T : MetricFrame I M m}
  {S : MetricFrame J N n} {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N}

/-- **The frames of a product are positive.** -/
theorem IsOriented.prod (hT : T.IsOriented o) (hS : S.IsOriented o') :
    (T.prod S).IsOriented (o.prod o') := by
  obtain ⟨rfl, h1⟩ := hT
  obtain ⟨rfl, h2⟩ := hS
  refine ⟨finrank_prod, fun p => Eq.trans (congrArg _ (funext fun i => ?_))
    (frameSign_append (V := E) (W := F) (h1 p.1) (h2 p.2))⟩
  generalize Fin.cast finrank_prod i = k
  let v (k : Fin (finrank ℝ E)) : E × F := (T.frame k p.1, 0)
  let w (k : Fin (finrank ℝ F)) : E × F := (0, S.frame k p.2)
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · exact (productFrame_castAdd T.frame S.frame k p).trans (Fin.append_left v w k).symm
  · exact (productFrame_natAdd T.frame S.frame k p).trans (Fin.append_right v w k).symm

end FurtherProofs.InstantonKnot.MetricFrame
