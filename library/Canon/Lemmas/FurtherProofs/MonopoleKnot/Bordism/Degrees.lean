/-
Values of the first Chern class on surfaces in framed three-manifolds.
-/
import Canon.Lemmas.HeegaardFloer.ChernPairingUnique
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Values of the first Chern class on surfaces in framed three-manifolds

A surface in a framed three-manifold is given by a map to the circle to which it is dual.  The value
of the first Chern class of a spin-c structure on it depends only on the class of the map.

## Main results

* `FurtherProofs.MonopoleKnot.FramedSlice.orientation_toBasisAt`,
  `FurtherProofs.MonopoleKnot.FramedSlice.isOriented_of_orientation_eq`: the orientation of the
  frame.
* `FurtherProofs.MonopoleKnot.FramedSlice.degree_congr`: the values.
-/

open scoped Manifold ContDiff
open Set Manifold SeibergWitten
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot.FramedSlice

open InstantonKnot

variable {Y : FramedSlice} {o : Manifold.Orientation (𝓡 3) Y.Slice}

/-- The orientation of the frame. -/
theorem orientation_toBasisAt (h : Y.metric.IsOriented o) (y : Y.Slice) :
    ((Y.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b, hb, hbo⟩ := exists_basis_of_frameSign_eq_one (h2 y)
  rw [← hbo]
  congr 1
  refine DFunLike.coe_injective (hb.symm ▸ funext fun i => ?_)
  rw [Module.Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe]
  rfl

/-- A slice is oriented by an orientation for which its frame is positive. -/
theorem isOriented_of_orientation_eq (h : ∀ y, ((Y.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y) : Y.metric.IsOriented o :=
  ⟨finrank_euclideanSpace_fin, fun y => if_pos ⟨_, funext fun i => by
    rw [Module.Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe]
    rfl, h y⟩⟩

/-- **The values of the first Chern class** depend only on the class of the map to the circle. -/
theorem degree_congr (h : Y.metric.IsOriented o) {v : (y : Y.Slice) → TangentSpace (𝓡 3) y}
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y.Slice)) (h0 : ∀ y, v y ≠ 0) {θ η : Y.Slice → ℂ}
    (hθ : IsCircleMap θ) (hη : IsCircleMap η) (hθη : SameClassOn univ θ η) :
    IsTuraevClass.degree o Y.isLocalFrameOn θ v = IsTuraevClass.degree o Y.isLocalFrameOn η v := by
  obtain ⟨f, hf, he⟩ := hθη
  refine (degree_eq_of_lift o Y.isLocalFrameOn (orientation_toBasisAt h) hη.contMDiff hθ.contMDiff
    hθ.norm_eq_one (g := fun y => f y / (2 * Real.pi))
    ((continuousOn_univ.1 hf).div_const _) (fun y => ?_) hv h0).symm
  rw [he y (mem_univ y)]
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  congr 3
  push_cast
  field_simp

end FurtherProofs.MonopoleKnot.FramedSlice
