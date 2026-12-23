/-
The boxes of a thickened ribbon graph and their derivatives.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponOrientation
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph

/-!
# The boxes of a ribbon graph

A box keeps the orientation of space if and only if its derivatives to the right, upwards and along
the framing are a positive frame.
-/

open Set Module RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2}

/-- **The orientation of a box** is that of its derivatives. -/
theorem isPositiveFrame_iff_preservesAt {f : ℝ × ℝ × ℝ → W.W} {p : ℝ × ℝ × ℝ} :
    IsPositiveFrame ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p (1, 0, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p (0, 1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p (0, 0, 1)] ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) couponOrientation).PreservesAt
        (-W.orientation.toOrientation) f p := by
  rw [couponOrientation, preservesAt_swap_iff]
  let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p
  let b := Basis.ofEquivFun spaceCoord
  let b' := (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis
  have hdet : (Matrix.of fun i j => chartCoords (W := W) (![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p
      (1, 0, 0), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p (0, 1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p (0, 0, 1)] i) j).det =
          b'.det fun i => L (b i) := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    have hb : b j = ![((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0, 1, 0), (0, 0, 1)] j := by
      fin_cases j <;> simp [b, spaceCoord]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Basis.toMatrix_apply, hb]
    fin_cases j <;> simp [b', L, chartCoords] <;> rfl
  rw [IsPositiveFrame, hdet]
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1 := finrank_euclideanSpace_fin
  set e := (b'.reindex (finCongr hn.symm)).orientation
  have key (A : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) :
      Orientation.reindex ℝ _ (finCongr A.finrank_eq) (Orientation.map _ A spaceOrientation) =
        (if W.orientation.sign (f p) = 1 then e else -e) ↔
          0 < ((W.orientation.sign (f p) : ℤ) : ℝ) * b'.det fun i => A (b i) := by
    have h1 := Manifold.reindex_map_orientation_eq_iff finrank_space hn A.finrank_eq b b' A
    have h2 := Orientation.eq_or_eq_neg (Orientation.reindex ℝ _ (finCongr A.finrank_eq)
      (Orientation.map _ A spaceOrientation)) e (by simp)
    have h3 : b'.det (fun i => A (b i)) ≠ 0 := by
      have h := (b'.isUnit_det (b.map A)).ne_zero
      rwa [Basis.coe_map] at h
    rcases Int.units_eq_one_or (W.orientation.sign (f p)) with h | h
    · rw [if_pos h, h, Units.val_one, Int.cast_one, one_mul]
      exact h1
    · rw [if_neg (by rw [h]; decide), h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul, neg_pos]
      exact ⟨fun h5 => h3.lt_or_gt.resolve_right fun h6 => Module.Ray.ne_neg_self e
        ((h1.2 h6).symm.trans h5), fun h5 => h2.resolve_left fun h6 => h5.not_gt (h1.1 h6)⟩
  refine ⟨fun h => ?_, fun ⟨A, hA, h⟩ => ?_⟩
  · let A := Manifold.linearEquivOfDetNeZero b b' L.toLinearMap fun h0 => by
      rw [show (fun i => L (b i)) = fun i => L.toLinearMap (b i) from rfl, h0, mul_zero] at h
      exact lt_irrefl _ h
    have hA (v) : A v = L v := Manifold.linearEquivOfDetNeZero_apply _ _ _ _ v
    refine ⟨A, hA, (key A).2 ?_⟩
    simpa only [hA] using h
  · exact ((key A).1 h).trans_eq (congrArg
      (fun v => ((W.orientation.sign (f p) : ℤ) : ℝ) * b'.det v) (funext fun i => hA (b i)))

end FurtherTheory.GraphHQFT
