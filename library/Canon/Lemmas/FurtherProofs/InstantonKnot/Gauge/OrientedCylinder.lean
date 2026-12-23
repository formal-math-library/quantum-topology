/-
The frame of a cylinder and orientations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Manifold.Integral
import Canon.Manifold3.MappingTorus

/-!
# Orientations of cylinders

The frame of a cylinder `ℝ × N` is the direction of the line followed by the frame of `N`. So it is
positive for the orientation of the product, the line first, if that of `N` is.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.cylinder`.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The unit vector of the line followed by a positive basis of the other factor. -/
theorem frameSign_cons {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {o : _root_.Orientation ℝ V (Fin (finrank ℝ V))} {v : Fin (finrank ℝ V) → V}
    (h : frameSign o v = 1) (hn : finrank ℝ (ℝ × V) = finrank ℝ V + 1) :
    frameSign (_root_.Orientation.prod
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation o)
      (fun i => Fin.cons (α := fun _ => ℝ × V) (1, 0) (fun j => (0, v j)) (Fin.cast hn i)) = 1 := by
  obtain ⟨b, rfl, rfl⟩ := exists_basis_of_frameSign_eq_one h
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (frameSign_basis_of_eq
    (b := (((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).prod b).reindex
      (_root_.Orientation.finSumFinrankEquiv ℝ ℝ V))
    (_root_.Orientation.prod_basis_orientation _ _).symm)
  obtain ⟨j, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ ℝ V).surjective i
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases j with j | j
  · have h1 : Fin.cast hn (_root_.Orientation.finSumFinrankEquiv ℝ ℝ V (Sum.inl j)) = 0 :=
      Fin.ext (Nat.lt_one_iff.1 (j.2.trans_eq (finrank_self ℝ)))
    rw [h1]
    simp
  · have h1 : Fin.cast hn (_root_.Orientation.finSumFinrankEquiv ℝ ℝ V (Sum.inr j)) = j.succ :=
      Fin.ext ((congrArg (· + (j : ℕ)) (finrank_self ℝ)).trans (add_comm _ _))
    rw [h1]
    simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {o : Manifold.Orientation I N}

/-- **The frame of a cylinder is positive.** -/
theorem MetricFrame.IsOriented.cylinder (hT : T.IsOriented o) :
    T.cylinder.IsOriented (Manifold3.realLine.prod o) := by
  obtain ⟨rfl, h1⟩ := hT
  have hn : finrank ℝ (ℝ × E) = finrank ℝ E + 1 := by rw [finrank_prod, finrank_self, add_comm]
  refine ⟨hn, fun p => ?_⟩
  let o' : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun p.2
  let v : Fin (finrank ℝ E) → E := fun i => T.frame i p.2
  have h2 : frameSign o' v = 1 := h1 p.2
  have h3 (j : Fin (finrank ℝ E + 1)) : T.cylinder.frame j p =
      Fin.cons (α := fun _ => ℝ × E) (1, 0) (fun j => (0, v j)) j :=
    Fin.cases rfl (fun _ => rfl) j
  exact (congrArg (frameSign _) (funext fun i => h3 (Fin.cast hn i))).trans (frameSign_cons h2 hn)

end FurtherProofs.InstantonKnot
