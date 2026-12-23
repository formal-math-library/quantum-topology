import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinCFour.RestrictionUnique

/-!
# Restrictions on a given pair

If a `Spin^c` structure restricts to a class along a piece of the boundary, each of its pairs has
a positive normal of that class.  A positive normal of one pair gives vectors on the positive side
of the piece, every pair turns these into a positive normal of its own, and the restriction is
unique.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.exists_linearMap_isPositiveNormal_iff`:
  the positive normals at a point form a half-space.
*
  `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.exists_isPositiveNormal_of_restrictsTo`:
  the normal of a given pair. -/

open scoped Manifold ContDiff

open Module Set ContinuousLinearMap FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance

open FurtherProofs.DInvariant

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}

/-- An orientation of a renumbered basis, read on the basis. -/
theorem orientation_reindex_eq_iff {V : Type} [AddCommGroup V] [Module ℝ V] {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (b : Basis ι ℝ V)
    (o : Orientation ℝ V κ) :
    (b.reindex e).orientation = o ↔ b.orientation = (Orientation.reindex ℝ V e).symm o := by
  rw [Equiv.eq_symm_apply, Basis.orientation_reindex]

/-- A linear functional vanishing along the piece decides which vectors at a point are positive
normals of a pair. -/
theorem exists_linearMap_isPositiveNormal_iff (hj : IsBoundaryPiece j) (y : Y) :
    ∃ l : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ,
      (∀ u, l (mfderiv (𝓡 3) (𝓡∂ 4) j y u) = 0) ∧
      ∀ (S : AlmostComplexPair oX), j y ∉ S.punctures → ∀ u : TangentSpace (𝓡 3) y,
        ((∀ w, S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y u) ≠ mfderiv (𝓡 3) (𝓡∂ 4) j y w) ∧
          ∀ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y), b 0 = u →
            S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (b 1)) = mfderiv (𝓡 3) (𝓡∂ 4) j y (b 2) →
              (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oY.toFun y) ↔
        0 < l (S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y u)) := by
  let e₃ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  let e₄ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm
  let o₃ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) :=
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) e₃).symm (oY.toFun y)
  let o₄ : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4) :=
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4)) e₄).symm (oX.toFun (j y))
  let c := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.adjustToOrientation o₃
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.adjustToOrientation o₄
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡 3) (𝓡∂ 4) j y).toLinearMap
  refine ⟨NormalSide.side D c B, NormalSide.side_map (D := D), fun S hP u => ?_⟩
  have hS := S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (j y) hP
  refine Iff.trans (and_congr Iff.rfl (forall_congr' fun b => imp_congr Iff.rfl
    (imp_congr Iff.rfl ?_))) (NormalSide.isNormal_iff (D := D) (c := c) (B := B) (hj.2.2.1 y)
      (J := (S.J (j y)).toLinearMap) hS.1 (fun b h1 h3 => ?_) u)
  · rw [Basis.orientation_adjustToOrientation]
    exact orientation_reindex_eq_iff _ b _
  · rw [Basis.orientation_adjustToOrientation]
    exact (orientation_reindex_eq_iff _ b _).1 (hS.2 b h1 h3)

/-- Each pair of a structure that restricts to `t` has a positive normal of class `t`. -/
theorem exists_isPositiveNormal_of_restrictsTo [T2Space X] [CompactSpace X]
    (T : AlmostComplexPair oX) {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (h : RestrictsTo oY j T.spinC t) :
    ∃ (u : ∀ y : Y, TangentSpace (𝓡 3) y)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      IsPositiveNormal oY j T.J u ∧ Manifold.VectorFieldClass.mk u hu = t := by
  obtain ⟨hj, S, -, v, hv, hn, -⟩ := id h
  have hP : ∀ (R : AlmostComplexPair oX) y, j y ∉ R.punctures := fun R y hy => by
    have h1 := hj.2.2.2 y
    rw [← ModelWithCorners.compl_interior] at h1
    exact h1 (R.isInterior _ hy)
  choose l hl0 hl using exists_linearMap_isPositiveNormal_iff (oX := oX) (oY := oY) hj
  let N : ∀ y, TangentSpace (𝓡∂ 4) (j y) :=
    fun y => S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (v y))
  have hN : ∀ y, 0 < l y (N y) := fun y => (hl y S (hP S y) (v y)).1 (hn y)
  have hinv : ∀ y, ((toSpanSingleton ℝ (N y)).coprod (mfderiv (𝓡 3) (𝓡∂ 4) j y)).IsInvertible :=
    fun y => by
    let A : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (toSpanSingleton ℝ (N y)).coprod (mfderiv (𝓡 3) (𝓡∂ 4) j y)
    have hi : Function.Injective A := (injective_iff_map_eq_zero A).2 fun p hp => by
      let Nv : EuclideanSpace ℝ (Fin 4) := N y
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        mfderiv (𝓡 3) (𝓡∂ 4) j y
      have e : p.1 • Nv + D p.2 = 0 := hp
      have h1 := congrArg (l y) e
      rw [map_add, map_smul, map_zero, show l y (D p.2) = 0 from hl0 y _, add_zero,
        smul_eq_mul] at h1
      have h2 : p.1 = 0 := (mul_eq_zero.1 h1).resolve_right (hN y).ne'
      rw [h2, zero_smul, zero_add] at e
      exact Prod.ext h2 (hj.2.2.1 y (e.trans (map_zero _).symm))
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
        hi⟩).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  let u : ∀ y : Y, TangentSpace (𝓡 3) y := fun y =>
    -(((toSpanSingleton ℝ (N y)).coprod (mfderiv (𝓡 3) (𝓡∂ 4) j y)).inverse
      (T.J (j y) (N y))).2
  have hpos : ∀ y, 0 < l y (T.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (u y))) := fun y => by
    let J : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := T.J (j y)
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡 3) (𝓡∂ 4) j y
    let Nv : EuclideanSpace ℝ (Fin 4) := N y
    let p := ((toSpanSingleton ℝ Nv).coprod D).inverse (J Nv)
    have e : p.1 • Nv + D p.2 = J Nv := (hinv y).self_apply_inverse _
    change 0 < l y (J (D (-p.2)))
    have e2 : J (D (-p.2)) = Nv + p.1 • J Nv := by
      rw [map_neg, show D p.2 = J Nv - p.1 • Nv by rw [← e, add_sub_cancel_left], map_neg,
        map_sub, map_smul, show J (J Nv) = -Nv from T.J_J (hP T y) Nv]
      module
    rw [e2, ← e]
    simp only [map_add, map_smul, smul_eq_mul, show l y (D p.2) = 0 from hl0 y _, add_zero]
    nlinarith [hN y, mul_self_nonneg p.1]
  have hNc : Continuous fun y => (⟨j y, N y⟩ : TangentBundle (𝓡∂ 4) X) :=
    continuous_iff_continuousAt.2 fun y => S.continuousAt_J (hP S)
      ((hj.1.continuous_tangentMap (by simp)).comp hv.1).continuousAt
  have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u := by
    refine ⟨?_, fun y h0 => ?_, fun y hy => ?_⟩
    · refine continuousOn_univ.1 (Manifold.continuousOn_tangent_neg fun y hy => ?_)
      exact Manifold.continuousWithinAt_snd_inverse_coprod (hj.1.contMDiffAt.of_le (by simp))
        hNc.continuousAt hinv continuous_id.continuousWithinAt
        (T.continuousAt_J (hP T) hNc.continuousAt).continuousWithinAt
    · have h1 := hpos y
      rw [h0, map_zero, map_zero] at h1
      exact lt_irrefl _ (h1.trans_eq (map_zero (l y)))
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
      exact hy.elim
  have hn' : IsPositiveNormal oY j T.J u := fun y => (hl y T (hP T y) (u y)).2 (hpos y)
  exact ⟨u, hu, hn', RestrictsTo.eq_of_restrictsTo ⟨hj, T, rfl, u, hu, hn', rfl⟩ h⟩

end FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance
