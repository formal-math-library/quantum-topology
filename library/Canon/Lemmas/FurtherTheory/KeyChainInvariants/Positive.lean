/-
Solid tori that preserve orientation are positive parametrisations.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# Solid tori that preserve orientation

A solid torus in an oriented 3-manifold is parametrised by `ℝ × ℂ`, the line running along the
core, as in surgery, or by `ℂ × S¹`, as for the tubes of a Seifert fibration.  The standard
orientations agree, since the two orders of the coordinates differ by a cyclic permutation.

## Main results

* `FurtherTheory.KeyChainInvariants.isPositiveAt_of_preservesAt`: a solid torus which preserves
  orientation at a point of its core is positive there.
-/

open Module Filter Topology
open scoped Manifold

namespace FurtherTheory.KeyChainInvariants

open Manifold3

/-- The basis `(0, 1)`, `(0, i)`, `(1, 0)` of `ℝ × ℂ`: the disc first, then the line. -/
noncomputable def discFirstBasis : Basis (Fin 3) ℝ (ℝ × ℂ) :=
  realComplexBasis.reindex (finRotate 3).symm

/-- The combination of the basis with given coefficients. -/
theorem discFirstBasis_equivFun_symm (y : Fin 3 → ℝ) :
    discFirstBasis.equivFun.symm y = (y 2, (y 0 : ℂ) + (y 1 : ℂ) * Complex.I) := by
  have h0 : finRotate 3 0 = 1 := rfl
  have h1 : finRotate 3 1 = 2 := rfl
  have h2 : finRotate 3 2 = 0 := rfl
  rw [Basis.equivFun_symm_apply, Fin.sum_univ_three]
  simp [discFirstBasis, h0, h1, h2, realComplexBasis_zero, realComplexBasis_one,
    realComplexBasis_two]

/-- The cyclic permutation does not change the orientation. -/
theorem orientation_discFirstBasis :
    (discFirstBasis.reindex (finCongr finrank_real_prod_complex.symm)).orientation =
      stdOrientationRealComplex := by
  have h0 : finRotate 3 0 = 1 := rfl
  have h1 : finRotate 3 1 = 2 := rfl
  have h2 : finRotate 3 2 = 0 := rfl
  rw [stdOrientationRealComplex_eq, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex,
    Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, discFirstBasis, h0, h1, h2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Solid tori that preserve orientation are positive.** -/
theorem isPositiveAt_of_preservesAt {h : ℝ × ℂ → M} {g : ℂ × Circle → M}
    (hh : Continuous h)
    (hp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o h
      (0, 0))
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) h (0, 0))
    (hg : ∀ t w, g (w, Circle.exp t) = h (t, w)) : IsPositiveAt o g (0, 1) := by
  obtain ⟨A, hA, hAo⟩ := hp
  have hg0 : g (0, 1) = h (0, 0) := by rw [← hg, Circle.exp_zero]
  let e : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := 
    (discFirstBasis : Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℂ) ((0, 0) : ℝ × ℂ))).map A
  have he : IsPosBasis o (h (0, 0)) e := by
    refine ((orientation_map_reindex
      (discFirstBasis : Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℂ) ((0, 0) : ℝ × ℂ))) A _
        finrank_real_prod_complex.symm A.finrank_eq).trans ?_).trans hAo
    exact congrArg (fun u => _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) (h (0, 0)))
      (finCongr A.finrank_eq) (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) A u))
        orientation_discFirstBasis
  rw [isPositiveAt_iff_read (e := e) (by rw [hg0]; exact he), hg0]
  have hread : coverRead e (h (0, 0)) g (0, 1) = fun y : Fin 3 → ℝ =>
      e.equivFun (extChartAt (𝓡 3) (h (0, 0)) (h (discFirstBasis.equivFun.symm y))) := by
    funext y
    rw [discFirstBasis_equivFun_symm, ← hg (y 2)]
    simp [coverRead, coverMap, coverCoord_apply]
  rw [hread]
  have h0 : discFirstBasis.equivFunL.symm (0 : Fin 3 → ℝ) = ((0, 0) : ℝ × ℂ) := map_zero _
  have hhc : Continuous fun y : Fin 3 → ℝ => h (discFirstBasis.equivFunL.symm y) :=
    hh.comp discFirstBasis.equivFunL.symm.continuous
  refine isOrientationPreservingAt_of_hasFDerivAt_id ?_ ?_
  · have hm : HasFDerivAt (fun v : ℝ × ℂ => extChartAt (𝓡 3) (h (0, 0)) (h v))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) h (0, 0)) (discFirstBasis.equivFunL.symm 0) := by
      rw [h0]
      have := hd.hasMFDerivAt.2
      rw [ModelWithCorners.range_eq_univ] at this
      exact HasFDerivWithinAt.hasFDerivAt (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 3)) this
        univ_mem
    have h1 := (e.equivFunL : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ).hasFDerivAt.comp
      (0 : Fin 3 → ℝ) (HasFDerivAt.comp (0 : Fin 3 → ℝ) hm
        (discFirstBasis.equivFunL.symm : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ).hasFDerivAt)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    show e.equivFun (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) h (0, 0) (discFirstBasis.equivFun.symm v)) = v
    refine (congrArg e.equivFun (hA _).symm).trans ?_
    exact (congrArg discFirstBasis.equivFun (A.symm_apply_apply _)).trans
      (discFirstBasis.equivFun.apply_symm_apply v)
  · have hs : ∀ᶠ v in 𝓝 (0 : Fin 3 → ℝ), h (discFirstBasis.equivFunL.symm v) ∈
        (extChartAt (𝓡 3) (h (0, 0))).source :=
      hhc.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds (by
        rw [h0]; exact mem_extChartAt_source _))
    exact hs.mono fun v hv => e.equivFunL.continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun y : Fin 3 → ℝ => h (discFirstBasis.equivFunL.symm y))
        ((continuousOn_extChartAt _).continuousAt ((isOpen_extChartAt_source _).mem_nhds hv))
        hhc.continuousAt)

end FurtherTheory.KeyChainInvariants
