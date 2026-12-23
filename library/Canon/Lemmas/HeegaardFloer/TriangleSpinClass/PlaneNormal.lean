/-
Positive normals in complex planes.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.NormalSide
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Basic
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Positivity

/-!
# Positive normals in complex planes

Let `J` be a complex structure of an oriented four-dimensional tangent space and `n` a vector on the
positive side of a three-manifold.  A vector `w` of the three-manifold is a positive normal of the
complex tangencies if `n` and `w` are a positive basis of a complex plane.

## Main results

* `FloerAnalysis.isPositiveNormalAt_of_plane`: the criterion.
-/

open Function Module
open scoped Manifold ContDiff

namespace FloerAnalysis

section Linear

variable {D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)}
  {c : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))} {B : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))}

/-- A linear map that sends a basis to vectors of a basis is injective. -/
private theorem injective_of_succ (hB : ∀ i : Fin 3, B i.succ = D (c i)) : Injective D := by
  have hli := B.linearIndependent.comp Fin.succ (Fin.succ_injective 3)
  refine (injective_iff_map_eq_zero D).2 fun u hu => c.forall_coord_eq_zero_iff.1 <|
    Fintype.linearIndependent_iff.1 hli (c.repr u) ?_
  conv_rhs => rw [← hu, ← c.sum_repr u, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, comp_apply, hB]

/-- In a complex plane with the positive basis `(n, D w)`, the vector `J (D w)` and `n` are on
different sides of the image of `D`. -/
private theorem side_pos (hB : ∀ i : Fin 3, B i.succ = D (c i))
    {J : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)} (hJ : ∀ u, J (J u) = -u)
    {T v : EuclideanSpace ℝ (Fin 4)} {w : EuclideanSpace ℝ (Fin 3)} {α β γ δ : ℝ} (hT : J T = v)
    (h₁ : B 0 = α • T + β • v) (h₂ : D w = γ • T + δ • v) (h : 0 < α * δ - β * γ) :
    0 < NormalSide.side D c B (J (D w)) := by
  have e : (α * δ - β * γ) • J (D w) = -(γ ^ 2 + δ ^ 2) • B 0 + (α * γ + β * δ) • D w := by
    have hv : J v = -T := by rw [← hT, hJ]
    rw [h₁, h₂, map_add, map_smul, map_smul, hT, hv]
    module
  have hn : NormalSide.side D c B (B 0) = -1 := by
    rw [NormalSide.side_apply, ← B.det_self]
    congr 2
    funext i
    cases i using Fin.cases <;> simp [hB]
  have hs := congrArg (NormalSide.side D c B) e
  rw [map_add, map_smul, map_smul, map_smul, hn, NormalSide.side_map, smul_zero, add_zero] at hs
  simp only [smul_eq_mul] at hs
  refine (mul_pos_iff_of_pos_left h).1 (hs.symm ▸ ?_)
  by_contra! h0
  have hγ : γ = 0 := by nlinarith
  have hδ : δ = 0 := by nlinarith
  rw [hγ, hδ, mul_zero, mul_zero, sub_zero] at h
  exact h.false

end Linear

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oX : Manifold.Orientation (𝓡∂ 4) X} {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
  {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} {y : Y}
  {n T v : TangentSpace (𝓡∂ 4) (j y)} {w : TangentSpace (𝓡 3) y} {α β γ δ : ℝ}

/-- **Positive normals in a complex plane.**  If `n` is on the positive side of the three-manifold,
and `(n, w)` and `(T, J T)` are bases of one plane and of one orientation, then `w` is a positive
normal. -/
theorem isPositiveNormalAt_of_plane (hJ : ∀ u, J (j y) (J (j y) u) = -u)
    (hJo : InducesOrientationAt oX (j y) (J (j y)))
    (hn : ∀ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oY.toFun y →
        ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (j y)), B 0 = n ∧
          (∀ i : Fin 3, B i.succ = mfderiv (𝓡 3) (𝓡∂ 4) j y (b i)) ∧
          (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun (j y))
    (hT : J (j y) T = v) (h₁ : n = α • T + β • v)
    (h₂ : mfderiv (𝓡 3) (𝓡∂ 4) j y w = γ • T + δ • v) (h : 0 < α * δ - β * γ) :
    IsPositiveNormalAt oY j J y w := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) y) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨Fin.cast h3.symm 0⟩
  let c : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y) :=
    ((oY.toFun y).someBasis (Fintype.card_fin _)).reindex (finCongr h3)
  have hc : (c.reindex (finCongr h3.symm)).orientation = oY.toFun y := by
    rw [← (oY.toFun y).someBasis_orientation (Fintype.card_fin _)]
    exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp [c])
  obtain ⟨B, rfl, hB, hBo⟩ := hn c hc
  have key := (NormalSide.isNormal_iff (injective_of_succ hB) (J := (J (j y)).toLinearMap) hJ
    (fun b h1 h3 => ?_) w).2 (side_pos hB hJ hT h₁ h₂ h)
  · exact ⟨key.1, fun b h0 h12 => (Basis.orientation_reindex b _).trans <|
      (congrArg _ (key.2 b h0 h12)).trans <| (Basis.orientation_reindex c _).symm.trans hc⟩
  · exact (Orientation.reindex ℝ (TangentSpace (𝓡∂ 4) (j y)) (finCongr h4.symm)).injective <|
      (Basis.orientation_reindex b _).symm.trans <|
        (hJo b h1 h3).trans <| hBo.symm.trans (Basis.orientation_reindex B _)

end FloerAnalysis
