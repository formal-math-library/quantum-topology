/-
Regular data of monopole Floer theory on the slices of four-manifolds.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Morse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Limits

/-!
# Regular data on a slice

The slices of the ends of a four-manifold carry data of monopole Floer theory.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular`: regular data.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsOver o s f`: the data are those of a spin-c structure
  of an oriented manifold.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable (D : SliceDatum)

/-- The data are *regular*: the functional is Morse, all allowed zeros of its gradient are
monopoles, the trajectories between them are regular, and those which start at an allowed pair end
at an allowed one. -/
structure IsRegular : Prop where
  isMorse : IsMorse D.isLocalFrameOn D.field D.perturbation univ
  spinor_ne_zero {x : MonopoleFloer.Field D.Slice} : x ∈ D.allowed →
    IsStationary D.isLocalFrameOn D.field D.perturbation x → x.2 ≠ 0
  isRegular (a b : D.CriticalClass) :
    MonopoleFloer.IsRegular D.isLocalFrameOn D.field D.perturbation a b
  mem_allowed {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice} :
    x ∈ D.allowed → IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → y ∈ D.allowed

variable {D}

/-- Zeros of the gradient among the allowed pairs are generators. -/
theorem IsRegular.isGenerator (hD : D.IsRegular) {x : MonopoleFloer.Field D.Slice}
    (hx : IsStationary D.isLocalFrameOn D.field D.perturbation x) (h : x ∈ D.allowed) :
    D.IsGenerator x :=
  ⟨⟨hx, hD.spinor_ne_zero h hx⟩, h⟩

/-- The zeros of the gradient on a broken trajectory from an allowed pair are generators. -/
theorem IsRegular.isGenerator_of_isFlowLine (hD : D.IsRegular) {n : ℕ}
    {x : Fin (n + 1) → MonopoleFloer.Field D.Slice}
    (hx : ∀ i, IsStationary D.isLocalFrameOn D.field D.perturbation (x i))
    (h : ∀ i : Fin n, ∃ z, IsFlowLine D.isLocalFrameOn D.field D.perturbation (x i.castSucc)
      (x i.succ) z) (h0 : x 0 ∈ D.allowed) (i : Fin (n + 1)) : D.IsGenerator (x i) := by
  refine hD.isGenerator (hx i) ?_
  induction i using Fin.induction with
  | zero => exact h0
  | succ i hi => exact (h i).elim fun _ hz => hD.mem_allowed hi hz

/-- Without reducible critical points all pairs can be allowed. -/
theorem isRegular_of_isIrreducible
    (h : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (h' : IsIrreducible D.isLocalFrameOn D.field D.perturbation) (ha : D.allowed = univ) :
    D.IsRegular where
  isMorse := isMorse_of_isIrreducible D.contMDiff_field D.field_ne_zero D.isTame h' h.1
  spinor_ne_zero _ hx :=
    (hx.isMonopole D.contMDiff_field D.field_ne_zero D.isTame h').spinor_ne_zero
  isRegular a b := h.2.1 a b
  mem_allowed _ _ := ha ▸ mem_univ _

variable (D) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The diffeomorphism `f` carries the frame of the slice to positive ones and the vector field to
one of the class `s`. -/
structure IsOver (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) : Prop where
  orientation_eq (y : D.Slice) : (((D.isLocalFrameOn.toBasisAt (mem_univ y)).map
    (f.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (f y)
  exists_field : ∃ (u : (x : Y) → TangentSpace (𝓡 3) x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
    Manifold.VectorFieldClass.mk u hu = s ∧ ∀ y, u (f y) = mfderiv (𝓡 3) (𝓡 3) f y (D.field y)

end SliceDatum

end FurtherProofs.MonopoleKnot
