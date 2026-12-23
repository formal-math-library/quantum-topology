import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabBasis

/-!
# Orthonormal frames at the end of a bordism

At a point of its outgoing end a bordism embedded in a half-space, with its boundary in the
bounding hyperplane, has a positive orthonormal basis that consists of a vector pointing out of the
half-space and of the images of a positive basis of the end.

## Main results

* `FurtherNotions.exists_outEnd_frame`: the basis.
-/

open Module Set Function BordismB HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- The first coordinate in `ℝ^∞` of a vector of `ℝ^r`. -/
def firstCoord (r : ℕ) : (Fin r → ℝ) →L[ℝ] ℝ :=
  if h : 0 < r then ContinuousLinearMap.proj ⟨0, h⟩ else 0

theorem firstCoord_apply {r : ℕ} (w : Fin r → ℝ) : firstCoord r w = extendZero r w 0 := by
  unfold firstCoord extendZero
  split_ifs <;> rfl

variable {m : ℕ} {M L : ClosedOrientedManifold m} (W : BordismB M L) {f : W.carrier → ℝ}

/-- A function that is not negative and vanishes at the outgoing end does not decrease in the
direction of the collar. -/
theorem mfderiv_outCollarDeriv_nonneg (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : ∀ x, 0 ≤ f x) (hend : ∀ y, f (W.outEnd y) = 0) (y : L.carrier) :
    (0 : ℝ) ≤ mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (W.outEnd y)
      (W.outCollarDeriv y (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0)) := by
  have hi : MDifferentiableAt (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 m))
      (fun z : EuclideanHalfSpace 1 => (z, y)) (Manifold.halfLineMk 0) :=
    (contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (n := ∞) (by simp)
  have hG := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt (x := W.outEnd y)).comp
    (Manifold.halfLineMk 0) ((W.mdifferentiableAt_outCollar _).hasMFDerivAt.comp
      (Manifold.halfLineMk 0) hi.hasMFDerivAt)
  have hg := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    (hG.comp_hasMFDerivWithinAt (0 : ℝ) (Manifold.hasMFDerivWithinAt_halfLineMk le_rfl))
  have hmin : IsLocalMinOn
      ((f ∘ (W.outCollar ∘ fun z : EuclideanHalfSpace 1 => (z, y))) ∘ Manifold.halfLineMk)
      (Ici 0) 0 :=
    IsMinOn.localize fun t _ => (hend y).trans_le (h0 _)
  have h1 := hmin.hasFDerivWithinAt_nonneg hg (y := 1) (mem_posTangentConeAt_of_segment_subset
    ((convex_Ici 0).segment_subset self_mem_Ici (by simp)))
  refine le_of_le_of_eq h1 (congrArg (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (W.outEnd y))
    (congrArg (W.outCollarDeriv y) ?_))
  rw [mfderiv_prod_left]
  exact Prod.ext (one_smul ℝ _) rfl

/-- At a point of the outgoing end of a bordism embedded in a half-space, a vector that points out
of the half-space and the images of a positive basis of the end are a positive basis with an
orthonormal image. -/
theorem exists_outEnd_frame [NeZero m] {r : ℕ} {u : W.carrier → Fin r → ℝ}
    (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) ∞ u)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u x))
    (h0 : ∀ x, 0 ≤ extendZero r (u x) 0) (hend : ∀ y, extendZero r (u (W.outEnd y)) 0 = 0)
    (hne : ∀ y, ∃ v, extendZero r
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u (W.outEnd y) v) 0 ≠ 0) (d : ℕ) (y : L.carrier) :
    ∃ (e : Basis (Fin m) ℝ (TangentSpace (𝓡 m) y))
      (B : Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡∂ (m + 1)) (W.outEnd y))),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        L.orientation.toFun y ∧
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        W.orientation.toFun (W.outEnd y) ∧
      (∀ i : Fin m, B i.succ = mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd y (e i)) ∧
      extendZero r (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u (W.outEnd y) (B 0)) 0 < 0 ∧
      Orthonormal ℝ fun i => euclid r d
        (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u (W.outEnd y) (B i), 0) := by
  have hend' := W.contMDiff_outEnd
  have hv : ContMDiff (𝓡 m) 𝓘(ℝ, Fin r → ℝ) ∞ (u ∘ W.outEnd) := hu.comp hend'
  have hcomp : ∀ y w, mfderiv (𝓡 m) 𝓘(ℝ, Fin r → ℝ) (u ∘ W.outEnd) y w =
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u (W.outEnd y)
        (mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd y w) := fun y w => by
    rw [mfderiv_comp y (hu.mdifferentiableAt (by simp)) (hend'.mdifferentiableAt (by simp))]
    rfl
  have hvd : ∀ y, Injective (mfderiv (𝓡 m) 𝓘(ℝ, Fin r → ℝ) (u ∘ W.outEnd) y) := fun y w w' h => by
    have h1 := hd _ ((hcomp y w).symm.trans (h.trans (hcomp y w')))
    exact congrArg Prod.snd ((W.bijective_outCollarDeriv y).1
      ((W.mfderiv_outEnd_apply y w).symm.trans (h1.trans (W.mfderiv_outEnd_apply y w'))))
  obtain ⟨e, he, horth⟩ := exists_orthonormal_orientation_eq L.orientation hv hvd d y
  have hm : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  obtain ⟨C, hC, hC0, hCs⟩ := W.exists_basis_outCollarDeriv y hm
    (e.reindex (finCongr finrank_euclideanSpace_fin.symm)) he
  let C' : Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡∂ (m + 1)) (W.outEnd y)) :=
    C.reindex (finCongr finrank_euclideanSpace_fin)
  have hC'0 : C' 0 = W.outCollarDeriv y (-(EuclideanSpace.single 0 1), 0) :=
    (Basis.reindex_apply _ _ _).trans hC0
  have hC's : ∀ i : Fin m, C' i.succ = mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd y (e i) := fun i =>
    (Basis.reindex_apply _ _ _).trans ((hCs (Fin.cast finrank_euclideanSpace_fin.symm i)).trans
      ((congrArg (fun w => W.outCollarDeriv y (0, w)) (Basis.reindex_apply _ _ _)).trans
        (W.mfderiv_outEnd_apply y (e i)).symm))
  let g : TangentSpace (𝓡∂ (m + 1)) (W.outEnd y) →ₗ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
    ((euclid r d).toLinearEquiv.toLinearMap.comp (LinearMap.inl ℝ _ _)).comp
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u (W.outEnd y)).toLinearMap
  have hg : Injective g := ((euclid r d).injective.comp LinearMap.inl_injective).comp (hd _)
  obtain ⟨B, c, a, hc, hB, hB0, hBs, hBorth⟩ := exists_basis_orthonormal hg C'
    ((congrArg (Orthonormal ℝ) (funext fun i => congrArg (fun w => euclid r d (w, 0))
      ((congrArg (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u (W.outEnd y)) (hC's i)).trans
        (hcomp y (e i)).symm))).mpr horth)
  refine ⟨e, B, he, ?_, fun i => (hBs i).trans (hC's i), ?_, hBorth⟩
  · rw [Basis.orientation_reindex, hB, ← Basis.orientation_reindex, ← hC]
    congr 1
    ext i
    simp [C']
  -- the first coordinate along the three kinds of vectors
  let l : TangentSpace (𝓡∂ (m + 1)) (W.outEnd y) →ₗ[ℝ] ℝ := (firstCoord r).toLinearMap.comp
    (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u (W.outEnd y)).toLinearMap
  have hl : ∀ w, l w = mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (firstCoord r ∘ u) (W.outEnd y) w := fun w => by
    rw [mfderiv_comp _ (firstCoord r).differentiableAt.mdifferentiableAt
      (hu.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (firstCoord r).fderiv]
    rfl
  have hl0 : ∀ w, l (mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd y w) = 0 := fun w => by
    have h1 : firstCoord r ∘ (u ∘ W.outEnd) = fun _ => 0 :=
      funext fun y => (firstCoord_apply _).trans (hend y)
    have h2 : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (firstCoord r ∘ (u ∘ W.outEnd)) y w =
        firstCoord r (mfderiv (𝓡 m) 𝓘(ℝ, Fin r → ℝ) (u ∘ W.outEnd) y w) := by
      rw [mfderiv_comp _ (firstCoord r).differentiableAt.mdifferentiableAt
        (hv.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (firstCoord r).fderiv]
      rfl
    rw [h1, mfderiv_const] at h2
    exact (congrArg (firstCoord r) (hcomp y w)).symm.trans h2.symm
  have hlpos : 0 < l (W.outCollarDeriv y (EuclideanSpace.single 0 1, 0)) := by
    refine lt_of_le_of_ne ((mfderiv_outCollarDeriv_nonneg W
      ((firstCoord r).contMDiff.comp hu) (fun x => (h0 x).trans_eq (firstCoord_apply _).symm)
      (fun y => (firstCoord_apply _).trans (hend y)) y).trans_eq (hl _).symm) fun h => ?_
    obtain ⟨v, hv⟩ := hne y
    refine hv ((firstCoord_apply _).symm.trans (?_ : l v = 0))
    obtain ⟨w, rfl⟩ := (W.bijective_outCollarDeriv y).2 v
    have hw : w = w.1 0 • ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin m))) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) +
          (0, w.2) := by
      refine Prod.ext ?_ (by simp)
      ext i
      rw [Subsingleton.elim i 0]
      simp
    let k : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
      LinearMap.comp (M₂ := EuclideanSpace ℝ (Fin (m + 1))) l (W.outCollarDeriv y).toLinearMap
    change k w = 0
    rw [hw, map_add, map_smul]
    exact (congrArg₂ (fun s t : ℝ => w.1 0 * s + t) h.symm
      ((congrArg l (W.mfderiv_outEnd_apply y w.2)).symm.trans (hl0 w.2))).trans (by simp)
  have hlC : l (C' 0) = -l (W.outCollarDeriv y (EuclideanSpace.single 0 1, 0)) := by
    have hneg : W.outCollarDeriv y (-(EuclideanSpace.single 0 1), 0) =
        -W.outCollarDeriv y (EuclideanSpace.single 0 1, 0) := by
      rw [← map_neg]
      exact congrArg _ (Prod.ext rfl neg_zero.symm)
    exact (congrArg l (hC'0.trans hneg)).trans (map_neg l _)
  have hlB : l (B 0) = c * l (C' 0) := by
    rw [hB0, map_smul, map_sub, map_sum, Finset.sum_eq_zero, sub_zero, smul_eq_mul]
    intro i _
    rw [map_smul, hC's, hl0, smul_zero]
  refine ((firstCoord_apply _).symm.trans hlB).trans_lt (mul_neg_of_pos_of_neg hc ?_)
  rw [hlC]
  exact neg_neg_of_pos hlpos

end FurtherNotions
