import Canon.Lemmas.Manifold.OutwardMinimum
import Canon.Lemmas.FurtherNotions.FilledBordism.BoundaryFrame
import Canon.Lemmas.FurtherNotions.FilledBordism.PositiveBasis
import Canon.Lemmas.FurtherNotions.FilledBordism.Rotation
import Canon.Manifold.OrientedBoundary

/-!
# Frames at the boundary of a bordism with coloured boundary

A bordism with coloured boundary lies in a half-space, with its coloured boundary on the bounding
hyperplane.  There a vector that points out of the half-space, followed by a positive basis of the
boundary, goes to a frame of the classifying pair: the boundary is oriented with the outward normal
first.

## Main results

* `FurtherNotions.exists_frame_boundary`
-/

open Bundle Module Set Function HigherBord
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherNotions

variable {m r r₀ : ℕ} [NeZero m] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup (m + 1)) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1))) E] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle (m + 1) E).TotalSpace} {k : Fin (m + 1) → ℕ}
  {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] {oW : Manifold.Orientation (𝓡∂ (m + 1)) W}
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace m) N] [IsManifold (𝓡∂ m) ∞ N]
  [BoundarylessManifold (𝓡∂ m) N] {oN : Manifold.Orientation (𝓡∂ m) N} {i : N → W}
  {J : W → (Fin r → ℝ) × (Fin (m + 1) → ℝ)}

/-- At a point of the boundary of a manifold `W` in a half-space, with its boundary on the bounding
hyperplane, an outward vector and a positive basis of the boundary are a frame. -/
theorem exists_frame_boundary
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (m + 1) :
      Matrix.rotationGroup (m + 1) →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) pr φ)
    (σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1))) E r₀ (m + 1) (m + 1) k 0)
    (hi : oN.IsBoundary i oW)
    (hJ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) ∞ J)
    (h0 : ∀ w, 0 ≤ extendZero r (J w).1 0)
    (hb : ∀ w, (𝓡∂ (m + 1)).IsBoundaryPoint w → extendZero r (J w).1 0 = 0) (x : N)
    (hd : ∃ v, extendZero r (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) J
      (i x) v).1 0 ≠ 0)
    {c : Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡∂ (m + 1)) (i x))}
    (hc : (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oW.toFun (i x))
    {y : TotalInf (m + 1) 0} {q : Q}
    (hq : ∀ k, ((y, extendZeroProd r (m + 1) (mfderiv (𝓡∂ (m + 1))
        𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) J (i x) (c k))),
      (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) k⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) ∈ σ.graphInf) :
    ∃ (e : Basis (Fin m) ℝ (TangentSpace (𝓡∂ m) x)) (ν : (ℕ → ℝ) × (Fin (m + 1) → ℝ)),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oN.toFun x ∧
      ν.1 0 < 0 ∧ ∃ q' : Q, ∀ k, ((y, Fin.cons (α := fun _ => (ℕ → ℝ) × (Fin (m + 1) → ℝ)) ν
          (fun k => extendZeroProd r (m + 1) (mfderiv (𝓡∂ (m + 1))
            𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) J (i x)
              (mfderiv (𝓡∂ m) (𝓡∂ (m + 1)) i x (e k)))) k),
        (⟨OrthonormalFrameB.proj (φ q'), OrthonormalFrameB.basis (φ q') k⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) ∈ σ.graphInf := by
  obtain ⟨hi1, -, hrange, hinj, hdim, hor⟩ := hi
  have hix : (𝓡∂ (m + 1)).IsBoundaryPoint (i x) := hrange.subset (mem_range_self x)
  -- the coordinates in the basis `c`
  let g : TangentSpace (𝓡∂ (m + 1)) (i x) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    c.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm
  let D : TangentSpace (𝓡∂ m) x →ₗ[ℝ] TangentSpace (𝓡∂ (m + 1)) (i x) :=
    (mfderiv (𝓡∂ m) (𝓡∂ (m + 1)) i x).toLinearMap
  have hN : finrank ℝ (TangentSpace (𝓡∂ m) x) = m := finrank_euclideanSpace_fin
  obtain ⟨e, he, heo⟩ := exists_basis_orientation_eq hN (L := g.toLinearMap.comp D)
    (g.injective.comp (hinj x)) finrank_euclideanSpace_fin (oN.toFun x)
  obtain ⟨C, hC, hCs⟩ := Manifold.exists_basis_isOutwardPointing
    (hi1.mdifferentiableAt one_ne_zero) BoundarylessManifold.isInteriorPoint hix (hinj x) hdim
    (e.reindex (finCongr finrank_euclideanSpace_fin.symm))
  have hCo := (hor x _ C hC hCs).1 he
  let B : Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡∂ (m + 1)) (i x)) :=
    C.reindex (finCongr finrank_euclideanSpace_fin)
  have hBs : ∀ l : Fin m, B l.succ = D (e l) := fun l =>
    (Basis.reindex_apply _ _ _).trans ((hCs (Fin.cast finrank_euclideanSpace_fin.symm l)).trans
      (congrArg D (Basis.reindex_apply _ _ _)))
  obtain ⟨B', s, a, hs, hBo, hB0, hB's, hB'o⟩ := exists_basis_orthonormal
    (g := g.toLinearMap) g.injective B
    ((congrArg (Orthonormal ℝ) (funext fun l => congrArg g (hBs l))).mpr heo)
  let L : TangentSpace (𝓡∂ (m + 1)) (i x) →L[ℝ] (Fin r → ℝ) × (Fin (m + 1) → ℝ) :=
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) J (i x)
  obtain ⟨q', hq'⟩ := exists_frame_of_orthonormal hφ σ ((extendZeroProd r (m + 1)).comp
    L.toLinearMap) hq (b' := B') hB'o
      (hBo.trans (orientation_reindex_finCongr_eq _ (hc.trans hCo.symm)))
  refine ⟨e, extendZeroProd r (m + 1) (L (B' 0)), he, ?_, q', fun l => ?_⟩
  · -- the first coordinate decreases outwards and is constant on the boundary
    let p : ((Fin r → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] ℝ :=
      (firstCoord r).comp (ContinuousLinearMap.fst ℝ _ _)
    have hp : ∀ u, p u = extendZero r u.1 0 := fun u => firstCoord_apply u.1
    have hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (p ∘ J) := p.contMDiff.comp hJ
    have hder : ∀ v, @Eq ℝ (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (p ∘ J) (i x) v) (p (L v)) := fun v => by
      rw [mfderiv_comp_apply _ p.differentiableAt.mdifferentiableAt
        (hJ.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, p.fderiv]
      rfl
    have hpi : ∀ x, (p ∘ J) (i x) = 0 := fun x =>
      (hp _).trans (hb _ (hrange.subset (mem_range_self x)))
    have hneg : p (L (B 0)) < 0 := by
      have hB00 : B 0 = C (Fin.cast hdim 0) :=
        (Basis.reindex_apply _ _ _).trans (congrArg C (Fin.ext rfl))
      rw [hB00]
      refine (hder _).symm.trans_lt (Manifold.IsOutwardPointing.mfderiv_neg
        (hf.mdifferentiableAt (by simp)) (fun w => (hpi x).trans_le ((h0 w).trans_eq (hp _).symm))
        (fun h => ?_) hC)
      obtain ⟨v, hv⟩ := hd
      exact hv ((hp _).symm.trans ((hder v).symm.trans (congrArg (fun A => A v) h)))
    have hzero : ∀ l : Fin m, p (L (B l.succ)) = 0 := fun l => by
      have h1 : (p ∘ J) ∘ i = fun _ => 0 := funext hpi
      have h2 := mfderiv_comp_apply x (hf.mdifferentiableAt (by simp))
        (hi1.mdifferentiableAt one_ne_zero) (e l)
      rw [h1, mfderiv_const] at h2
      exact (congrArg (fun v => p (L v)) (hBs l)).trans ((hder _).symm.trans h2.symm)
    have h1 : extendZero r (L (B' 0)).1 0 =
        s * (p (L (B 0)) - ∑ l : Fin m, a l * p (L (B l.succ))) := by
      rw [← hp, hB0]
      simp only [map_smul, map_sub, map_sum, smul_eq_mul]
    refine h1.trans_lt (mul_neg_of_pos_of_neg hs ?_)
    simpa [hzero] using hneg
  · induction l using Fin.cases with
    | zero => exact hq' 0
    | succ l =>
      have h := hq' l.succ
      rw [hB's, hBs] at h
      exact h

end FurtherNotions
