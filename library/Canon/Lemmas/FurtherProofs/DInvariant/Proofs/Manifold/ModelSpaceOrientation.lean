import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Fields of orientations on a model space

On the model space `H` of a model with corners, viewed as a manifold over itself, all preferred
charts are the identity.  A field of orientations of its tangent spaces that is locally constant
when read in charts is therefore locally constant, and constant when `H` is connected
(`FurtherProofs.DInvariant.Manifold.eq_of_eventually_map_tangentCoordChange_modelSpace`).

For a map `f` of a finite-dimensional normed space `E` to itself, the differential of `f` at a
point, read as a map of tangent spaces, carries an orientation `o` of `E` to `o` or to `-o`
according to the sign of the determinant of the derivative
(`FurtherProofs.DInvariant.Manifold.exists_linearEquiv_mfderiv_map_eq_iff`). For `E = ℝ` the
determinant is the derivative (`FurtherProofs.DInvariant.Manifold.det_fderiv_real`).

These statements do not mention orientations of manifolds, so they can be used with any
definition of that notion.
-/

open scoped Manifold Topology

open Module

namespace FurtherProofs.DInvariant.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reindexing an orientation along the identification of `Fin n` with itself given by a proof
of `n = n` does nothing. -/
theorem orientation_reindex_finCongr_self {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (h : n = n) (w : Orientation ℝ V (Fin n)) : Orientation.reindex ℝ V (finCongr h) w = w := by
  simp

/-- For a map `f` of a finite-dimensional normed space `E` to itself and orientations `o`, `o'`
of `E`: the differential of `f` at `x`, as a map of tangent spaces, is a linear isomorphism
carrying `o` to `o'` exactly when the determinant of the derivative of `f` at `x` is positive
and `o' = o`, or negative and `o' = -o`. -/
theorem exists_linearEquiv_mfderiv_map_eq_iff [FiniteDimensional ℝ E] (f : E → E) (x : E)
    (o o' : Orientation ℝ E (Fin (finrank ℝ E))) :
    (∃ A : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (f x),
      (∀ v, A v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) ∧
        Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, E) (f x)) (finCongr A.finrank_eq)
          (Orientation.map (Fin (finrank ℝ E)) A o) = o') ↔
      (0 < LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ∧ o' = o) ∨
        (LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) < 0 ∧ o' = -o) := by
  have hc : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  constructor
  · rintro ⟨A, hA, h⟩
    let B : E ≃ₗ[ℝ] E := A
    have hB : (fderiv ℝ f x : E →ₗ[ℝ] E) = (B : E →ₗ[ℝ] E) := by
      ext v
      have := hA v
      rw [mfderiv_eq_fderiv] at this
      exact this.symm
    have h2 : Orientation.map (Fin (finrank ℝ E)) B o = o' :=
      (orientation_reindex_finCongr_self _ _).symm.trans h
    rw [hB]
    rcases Orientation.eq_or_eq_neg (Orientation.map (Fin (finrank ℝ E)) B o) o hc with h1 | h1
    · left
      exact ⟨(Orientation.map_eq_iff_det_pos o B hc).1 h1, h2.symm.trans h1⟩
    · right
      exact ⟨(Orientation.map_eq_neg_iff_det_neg o B hc).1 h1, h2.symm.trans h1⟩
  · have key : ∀ hd : LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0,
        ∃ B : E ≃ₗ[ℝ] E, (∀ v, B v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) ∧
          (B : E →ₗ[ℝ] E) = (fderiv ℝ f x : E →ₗ[ℝ] E) := by
      intro hd
      refine ⟨LinearMap.equivOfDetNeZero _ hd, fun v => ?_, ?_⟩
      · rw [mfderiv_eq_fderiv]; rfl
      · ext v; rfl
    rintro (⟨hd, h⟩ | ⟨hd, h⟩)
    · obtain ⟨B, hB, hB'⟩ := key hd.ne'
      exact ⟨B, hB, ((orientation_reindex_finCongr_self _ _).trans
        ((Orientation.map_eq_iff_det_pos o B hc).2 (hB' ▸ hd))).trans h.symm⟩
    · obtain ⟨B, hB, hB'⟩ := key hd.ne
      exact ⟨B, hB, ((orientation_reindex_finCongr_self _ _).trans
        ((Orientation.map_eq_neg_iff_det_neg o B hc).2 (hB' ▸ hd))).trans h.symm⟩

end FurtherProofs.DInvariant.Manifold
