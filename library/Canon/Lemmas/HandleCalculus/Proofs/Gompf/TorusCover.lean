/-
The torus is covered by the plane.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleTubes

/-!
# The plane covers the torus

## Main definitions

* `HandleCalculus.Gompf.torusCover`: the point of the torus with two given angles.

## Main results

* `HandleCalculus.Gompf.isPositive_torusCover`: it is a positive local diffeomorphism.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- The two coordinates of the plane. -/
private def pair : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, v 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => !₂[p.1, p.2]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }

private theorem pair_apply (v : EuclideanSpace ℝ (Fin 2)) : pair v = (v 0, v 1) :=
  rfl

private theorem preserves_pair :
    (Manifold.Orientation.euclidean 2).Preserves
      (Manifold.lineOrientation.prod Manifold.lineOrientation) pair := fun x => by
  let σ := _root_.Orientation.finSumFinrankEquiv ℝ ℝ ℝ
  let b₁ := (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ (ℝ × ℝ) := by simp
  have key : ∀ i, pair (b₂ i) = ((b₁.prod b₁).reindex σ) (Fin.cast hn i) := fun i => by
    obtain ⟨a, ha⟩ := σ.surjective (Fin.cast hn i)
    have h6 : (i : ℕ) = σ a := congrArg Fin.val ha.symm
    rw [← ha, Basis.reindex_apply (b₁.prod b₁), Equiv.symm_apply_apply]
    have h7 : ∀ (k : Fin 2), (i : ℕ) = k → b₂ i = EuclideanSpace.single k 1 := fun k hk => by
      rw [show k = Fin.cast finrank_euclideanSpace_fin i from Fin.ext hk.symm]
      simp [b₂]
    rcases a with a | a
    · have h8 := a.2
      simp only [finrank_self] at h8
      rw [h7 0 (by simpa [σ, _root_.Orientation.finSumFinrankEquiv, show (a : ℕ) = 0 by omega]
        using h6)]
      simp [b₁, pair_apply]
    · have h8 := a.2
      simp only [finrank_self] at h8
      rw [h7 1 (by simpa [σ, _root_.Orientation.finSumFinrankEquiv, show (a : ℕ) = 0 by omega]
        using h6)]
      simp [b₁, pair_apply]
  refine Manifold.Orientation.preservesAt_of_basis hn b₂ (Basis.orientation_reindex _ _)
    ((b₁.prod b₁).reindex σ) ?_ fun i => ?_
  · exact (_root_.Orientation.prod_basis_orientation b₁ b₁).symm
  · let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := pair
    have h := ((ContinuousLinearMap.fst ℝ _ ℝ).comp L).hasMFDerivAt (x := x) |>.prodMk
      (((ContinuousLinearMap.snd ℝ _ ℝ).comp L).hasMFDerivAt (x := x))
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ => A (b₂ i))
      h.mfderiv).trans (key i)

private theorem isPositive_pair :
    IsPositive (Manifold.Orientation.euclidean 2)
      (Manifold.lineOrientation.prod Manifold.lineOrientation) pair := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := pair
  let L' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := pair.symm
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ ℝ × ℝ :=
    { toEquiv := pair.toLinearEquiv.toEquiv
      contMDiff_toFun := ((ContinuousLinearMap.fst ℝ _ ℝ).comp L).contMDiff.prodMk
        ((ContinuousLinearMap.snd ℝ _ ℝ).comp L).contMDiff
      contMDiff_invFun := by
        refine (((L'.comp (ContinuousLinearMap.inl ℝ _ ℝ)).contMDiff.comp contMDiff_fst).add
          ((L'.comp (ContinuousLinearMap.inr ℝ _ ℝ)).contMDiff.comp contMDiff_snd)).congr
            fun p => ?_
        show L' p = L' (p.1, 0) + L' (0, p.2)
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add] }
  exact ⟨Φ.isLocalDiffeomorph, preserves_pair⟩

/-- The point of the torus with two given angles. -/
def torusCover (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (Circle.exp (v 0), Circle.exp (v 1))

/-- **The plane covers the torus** by a positive local diffeomorphism. -/
theorem isPositive_torusCover : IsPositive (Manifold.Orientation.euclidean 2)
    (Surface.circleOrientation.prod Surface.circleOrientation) torusCover :=
  (isPositive_exp.prodMap_id.comp isPositive_exp.id_prodMap).comp isPositive_pair

end HandleCalculus.Gompf
