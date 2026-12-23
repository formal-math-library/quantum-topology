/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Chart signs under diffeomorphisms of manifolds with boundary

A map preserves the chart signs at a point exactly when it preserves the orientations of the
tangent spaces there, the positivity being that of the determinant of its differential times
the signs.  At a boundary point the differential of a diffeomorphism of manifolds with boundary
scales the outward normal by a positive factor, which is the ratio of its determinant to its
effect on the boundary determinant of HQFT.

## Main results

* `HQFT.ManifoldOrientation.preservesAt_toOrientation_iff`.
* `HQFT.boundaryOrientationDet_comp_right`, `HQFT.boundaryOrientationDet_comp_left`: the
  boundary determinant under a change of the source and of the target.
* `HQFT.mfderiv_single_zero_pos`: the normal factor of a diffeomorphism is positive.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace HQFT

namespace ManifoldOrientation

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  (o : ManifoldOrientation I M) (o' : ManifoldOrientation I N) {f : M → N}

/-- Preservation of the orientations of the tangent spaces at a point is positivity of the
determinant of the differential times the two chart signs. -/
theorem preservesAt_toOrientation_iff (m : M) :
    o.toOrientation.PreservesAt o'.toOrientation f m ↔
      0 < (((o.sign m * o'.sign (f m) : ℤˣ) : ℤ) : ℝ) * LinearMap.det
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv I I f m).toLinearMap := by
  set L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv I I f m).toLinearMap
  set e := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation
  have hcard : Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Fintype.card_fin _
  have key : ∀ A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      Orientation.map _ A (if o.sign m = 1 then e else -e) =
          (if o'.sign (f m) = 1 then e else -e) ↔
        0 < (((o.sign m * o'.sign (f m) : ℤˣ) : ℤ) : ℝ) *
          LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
    intro A
    have hneg : Orientation.map _ A (-e) = -Orientation.map _ A e := Module.Ray.map_neg _ e
    have hnn : ∀ v : Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))), -v = -e ↔ v = e :=
      fun v => ⟨fun h => ((@neg_neg (Orientation ℝ (EuclideanSpace ℝ (Fin n)) _) _ v).symm.trans
        (congrArg Neg.neg h)).trans (@neg_neg (Orientation ℝ (EuclideanSpace ℝ (Fin n)) _) _ e),
        congrArg Neg.neg⟩
    have hne' : ∀ v : Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))), -v = e ↔ v = -e :=
      fun v => ⟨fun h => h ▸ (@neg_neg (Orientation ℝ (EuclideanSpace ℝ (Fin n)) _) _ v).symm,
        fun h => h ▸ @neg_neg (Orientation ℝ (EuclideanSpace ℝ (Fin n)) _) _ e⟩
    rcases Int.units_eq_one_or (o.sign m) with h1 | h1 <;>
      rcases Int.units_eq_one_or (o'.sign (f m)) with h2 | h2 <;>
      simp [h1, h2, show (-1 : ℤˣ) ≠ 1 by decide, hneg, hnn, hne',
        e.map_eq_iff_det_pos A hcard, e.map_eq_neg_iff_det_neg A hcard]
  have hr : ∀ σ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), σ = Equiv.refl _ →
      ∀ v : Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))),
      Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) σ v = v := by
    rintro _ rfl v
    rw [Orientation.reindex_refl]
    rfl
  constructor
  · rintro ⟨A, hA, hAo⟩
    set A' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A
    have hL : (A' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = L :=
      LinearMap.ext fun v => hA v
    exact hL ▸ (key A').1
      ((hr (finCongr A'.finrank_eq) (finCongr_refl _) _).symm.trans hAo)
  · intro h
    have hne : LinearMap.det L ≠ 0 := fun h0 => by simp [h0] at h
    let A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.equivOfDetNeZero L hne
    refine ⟨A, fun v => rfl, ?_⟩
    exact (hr (finCongr A.finrank_eq) (finCongr_refl _) _).trans ((key A).2 h)

/-- A map preserves the chart signs exactly when it preserves the orientations of all tangent
spaces. -/
theorem isPreserving_iff_preservesAt :
    o.IsPreserving o' f ↔ ∀ m, o.toOrientation.PreservesAt o'.toOrientation f m :=
  forall_congr' fun m => (preservesAt_toOrientation_iff o o' m).symm

end ManifoldOrientation

variable {n : ℕ}

/-- The tangential part of a map into the boundary hyperplane. -/
private def tangentialPart (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => A (EuclideanSpace.single k 1) i.succ

/-- The matrix of the boundary determinant. -/
private def boundaryMatrix (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i => Fin.cons (-(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) i : ℝ) fun k =>
    A (EuclideanSpace.single k 1) i

private theorem det_boundaryMatrix
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (h0 : ∀ v, A v 0 = 0) : (boundaryMatrix A).det = -(tangentialPart A).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by
    simp [boundaryMatrix, h0]]
  simp [boundaryMatrix, tangentialPart, Matrix.submatrix]

private theorem tangentialPart_comp
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    tangentialPart (A.comp L) = tangentialPart A *
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap := by
  ext i k
  simp only [tangentialPart, Matrix.of_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
  conv_lhs => rw [ContinuousLinearMap.comp_apply,
    ← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (L (EuclideanSpace.single k 1))]
  simp [map_sum, map_smul, mul_comm]

/-- A change of the source multiplies the boundary determinant of a map into the boundary
hyperplane by the determinant. -/
theorem boundaryOrientationDet_comp_right
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} (h0 : ∀ v, A v 0 = 0)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    boundaryOrientationDet (A.comp L) =
      LinearMap.det L.toLinearMap * boundaryOrientationDet A := by
  change (boundaryMatrix (A.comp L)).det = _ * (boundaryMatrix A).det
  rw [det_boundaryMatrix h0, det_boundaryMatrix fun v => h0 (L v), tangentialPart_comp,
    Matrix.det_mul, LinearMap.det_toMatrix]
  ring

/-- A change of the target multiplies the boundary determinant by its determinant divided by
the factor by which it scales the normal coordinate. -/
theorem boundaryOrientationDet_comp_left
    (D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (h0 : ∀ v, D (A v) 0 = 0) :
    D (EuclideanSpace.single 0 1) 0 * boundaryOrientationDet (D.comp A) =
      LinearMap.det D.toLinearMap * boundaryOrientationDet A := by
  change _ * (boundaryMatrix (D.comp A)).det = _ * (boundaryMatrix A).det
  set b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  rw [det_boundaryMatrix (A := D.comp A) h0, ← LinearMap.det_toMatrix b, ← Matrix.det_mul]
  have hP : ∀ i j, (LinearMap.toMatrix b b D.toLinearMap * boundaryMatrix A) i j =
      D ((Fin.cons (-(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))
        (fun k => A (EuclideanSpace.single k 1)) : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
          j) i := by
    have hD : ∀ v i, D v i = ∑ k, LinearMap.toMatrix b b D.toLinearMap i k * v k := by
      intro v i
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr v]
      simp [LinearMap.toMatrix_apply, b, map_sum, map_smul, mul_comm]
    intro i j
    rw [hD, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Fin.cases ?_ (fun l => ?_) j <;> simp [boundaryMatrix]
  rw [Matrix.det_succ_row_zero (LinearMap.toMatrix b b D.toLinearMap * boundaryMatrix A),
    Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by rw [hP]; simp [h0]]
  rw [hP]
  have : (LinearMap.toMatrix b b D.toLinearMap * boundaryMatrix A).submatrix Fin.succ
      (Fin.succAbove 0) = tangentialPart (D.comp A) := by
    ext i k
    simp [Matrix.submatrix, hP, tangentialPart]
  rw [this]
  simp

section HalfSpace

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) N] {f : M → N} {m : M}

/-- At a point with boundary image the differential pushes the inward normal inwards
or along the boundary. -/
theorem mfderiv_single_zero_nonneg (hf : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f m)
    (hfm : f m ∈ (𝓡∂ (n + 1)).boundary N) :
    0 ≤ (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f m) (EuclideanSpace.single 0 1) 0 := by
  set g := writtenInExtChartAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) m f
  set z₀ := extChartAt (𝓡∂ (n + 1)) m m
  set p := (EuclideanSpace.proj (0 : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
  have hd := p.hasFDerivAt.comp_hasFDerivWithinAt z₀ hf.hasMFDerivAt.2
  have hmin : IsLocalMinOn (p ∘ g) (range (𝓡∂ (n + 1))) z₀ := by
    refine Filter.Eventually.of_forall fun z => ?_
    have h0 : g z₀ 0 = 0 := by
      have hb : extChartAt (𝓡∂ (n + 1)) (f m) (f m) ∈ frontier (range (𝓡∂ (n + 1))) := hfm
      rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb
      simp only [g, z₀, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
      exact hb.symm
    have hz : 0 ≤ g z 0 := (chartAt (EuclideanHalfSpace (n + 1)) (f m)
      (f ((extChartAt (𝓡∂ (n + 1)) m).symm z))).2
    simpa [p, h0] using hz
  refine hmin.hasFDerivWithinAt_nonneg hd (mem_posTangentConeAt_of_segment_subset ?_)
  intro z hz
  rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hz₀ : 0 ≤ z₀ 0 := (chartAt (EuclideanHalfSpace (n + 1)) m m).2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true]
  nlinarith [mul_nonneg ha hz₀, mul_nonneg hb hz₀]

/-- The normal factor of the differential of a diffeomorphism at a boundary point is
positive. -/
theorem mfderiv_single_zero_pos (Φ : M ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ N)
    (hΦm : Φ m ∈ (𝓡∂ (n + 1)).boundary N)
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hA : boundaryOrientationDet A ≠ 0)
    (h0 : ∀ v, (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ m) (A v) 0 = 0) :
    0 < (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ m) (EuclideanSpace.single 0 1) 0 := by
  refine lt_of_le_of_ne (mfderiv_single_zero_nonneg (Φ.mdifferentiable (by simp) m) hΦm)
    fun hc => ?_
  have h := boundaryOrientationDet_comp_left _ h0
  rw [← hc, zero_mul, zero_eq_mul] at h
  have hdet := h.resolve_right hA
  exact (LinearEquiv.isUnit_det' (Φ.mfderivToContinuousLinearEquiv (by simp) m).toLinearEquiv
    ).ne_zero hdet

end HalfSpace

end HQFT

end
