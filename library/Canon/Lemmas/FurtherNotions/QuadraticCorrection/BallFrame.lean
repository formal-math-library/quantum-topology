/-
The frames of a 2-handlebody along the radii of its ball.
-/
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.NegativeDefiniteFilling.Domain.TubeReading
import Canon.Lemmas.FurtherNotions.SpinSurface.FrameCollar

/-!
# Frames along the radii of the ball

Let `F` be a chart of the 3-sphere on `ℝ³` that respects the orientations.  At the point `t F x` of
the ball the vectors of `ℝ³`, carried by `F`, and the inward radius make a positive frame.  Its image
in a 2-handlebody reads the vectors of `ℝ³ × ℝ`.

## Main definitions

* `FurtherNotions.QuadraticCorrection.radialVector F x`: the frame of `ℝ⁴`.
* `FurtherNotions.QuadraticCorrection.ballFrame T b F p`: its image in the handlebody.

## Main results

* `FurtherNotions.QuadraticCorrection.isTubeReading_ballFrame`
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Function Module FloerAnalysis FloerAnalysis.LoopSurgery FurtherNotions.SpinSurface

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The vectors of `ℝ³` carried by a chart of the sphere, and the inward radius. -/
def radialVector (F : E3 → sphere (0 : E4) 1) (x : E3) : TubeVector →L[ℝ] E4 :=
  (fderiv ℝ (fun y => (F y : E4)) x).comp (ContinuousLinearMap.fst ℝ E3 ℝ) -
    (ContinuousLinearMap.snd ℝ E3 ℝ).smulRight (F x : E4)

theorem radialVector_apply (F : E3 → sphere (0 : E4) 1) (x : E3) (v : TubeVector) :
    radialVector F x v = fderiv ℝ (fun y => (F y : E4)) x v.1 - v.2 • (F x : E4) := rfl

variable {F : E3 → sphere (0 : E4) 1}

/-- The frame is positive. -/
theorem det_radialVector_pos {x : E3} (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F x)
    (h : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3) F x) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det fun i => radialVector F x (tubeBasis i) := by
  let c : Basis (Fin (finrank ℝ E3)) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)
  have h1 := (Manifold.Orientation.preservesAt_sphere_iff_det_pos (n := 3)
    finrank_euclideanSpace_fin hF c (Basis.orientation_reindex _ _)).1 h
  have h3 : tubeBasis (Fin.last 3) = ((0 : E3), (1 : ℝ)) := tubeBasis.repr.injective <|
    Finsupp.ext fun i => by
      rw [Basis.repr_self, tubeBasis_repr]
      fin_cases i <;> simp
  have hj : ∀ j : Fin 3, tubeBasis j.castSucc = (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) :=
    fun j => tubeBasis.repr.injective <| Finsupp.ext fun i => by
      rw [Basis.repr_self, tubeBasis_repr]
      fin_cases i <;> fin_cases j <;> simp
  have e : (fun i => radialVector F x (tubeBasis i)) = Fin.snoc (fun j : Fin 3 =>
      (fderiv ℝ (fun y => (F y : E4)) x (EuclideanSpace.single j 1) : E4)) (-(F x : E4)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, radialVector_apply, h3]
      simp
    · rw [Fin.snoc_castSucc, radialVector_apply, hj]
      simp
  have h4 : ∀ (D : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ) (v : Fin 3 → E4), D (Fin.cons (-(F x : E4)) v) =
      -D (Fin.cons (F x : E4) v) := fun D v => by
    have := D.curryLeft.map_neg (F x : E4)
    exact congrArg (fun f => f v) this
  rw [e, Basis.det_snoc_eq, h4]
  have h5 : (fun j : Fin 3 => (mfderiv (𝓡 3) (𝓡 4) (fun p => (F p : E4)) x
      (c (Fin.cast finrank_euclideanSpace_fin.symm j)) : E4)) = fun j =>
      fderiv ℝ (fun y => (F y : E4)) x (EuclideanSpace.single j 1) := funext fun j => by
    rw [mfderiv_eq_fderiv]
    simp [c]
    rfl
  norm_num
  exact h1.trans_eq (congrArg (fun v : Fin 3 → E4 =>
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons (F x : E4) v)) h5)

/-- The image in a 2-handlebody of the frame at the point `t F x` of the ball. -/
def ballFrame {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L) {W : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] (b : E4 → W)
    (F : E3 → sphere (0 : E4) 1) (p : ℝ × E3) :
    TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b (p.1 • (F p.2 : E4))) :=
  (mfderivWithin (𝓡 4) (𝓡∂ 4) b (smoothBall T) (p.1 • (F p.2 : E4)) : E4 →L[ℝ] E4).comp
    (radialVector F p.2)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : E4 → W}
  {η : Fin m → ℂ × ℂ → W}

/-- **The frame reads the vectors of `ℝ³ × ℝ`.** -/
theorem isTubeReading_ballFrame (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F)
    (hFo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) F) :
    IsTubeReading oW (fun p : {p : ℝ × E3 // p.1 • (F p.2 : E4) ∈ smoothBall T} =>
      b (p.1.1 • (F p.1.2 : E4))) fun p => ballFrame T b F p := by
  have hFc : ContDiff ℝ ∞ fun y => (F y : E4) := by
    have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hF)
  have hdet : ∀ x, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      fun i => radialVector F x (tubeBasis i) := fun x =>
    det_radialVector_pos (hF.mdifferentiableAt (by simp)) (hFo x)
  have hbij : ∀ x, Bijective (radialVector F x) := fun x => by
    obtain ⟨c, -, hc⟩ := Basis.exists_basis_of_det_pos _ (hdet x)
    have e : (tubeBasis.equiv c (Equiv.refl _) : TubeVector →ₗ[ℝ] E4) = radialVector F x :=
      tubeBasis.ext fun i => by simp [hc]
    exact (funext fun v => DFunLike.congr_fun e v : ⇑(tubeBasis.equiv c (Equiv.refl _)) =
      radialVector F x) ▸ (tubeBasis.equiv c (Equiv.refl _)).bijective
  refine ⟨?_, fun p => ?_, fun p B hB => ?_⟩
  · have h1 : Continuous fun q : {p : ℝ × E3 // p.1 • (F p.2 : E4) ∈ smoothBall T} × TubeVector =>
        (⟨q.1.1.1 • (F q.1.1.2 : E4), radialVector F q.1.1.2 q.2⟩ : TangentBundle (𝓡 4) E4) := by
      refine (tangentBundleModelSpaceHomeomorph (𝓡 4)).symm.continuous.comp
        (f := fun q : {p : ℝ × E3 // p.1 • (F p.2 : E4) ∈ smoothBall T} × TubeVector =>
          ((q.1.1.1 • (F q.1.1.2 : E4), radialVector F q.1.1.2 q.2) : E4 × E4)) ?_
      have h2 : Continuous fun q : {p : ℝ × E3 // p.1 • (F p.2 : E4) ∈ smoothBall T} × TubeVector =>
          q.1.1.2 := by fun_prop
      have h3 := hFc.continuous.comp h2
      have h4 : Continuous fun q : {p : ℝ × E3 // p.1 • (F p.2 : E4) ∈ smoothBall T} × TubeVector =>
          q.1.1.1 := by fun_prop
      refine Continuous.prodMk (h4.smul h3) ?_
      simp only [radialVector_apply]
      exact (((hFc.continuous_fderiv (by simp)).comp h2).clm_apply (by fun_prop)).sub
        ((continuous_snd.comp continuous_snd).smul h3)
    exact ((contMDiffOn_smoothBall hW).continuousOn_tangentMapWithin le_rfl
      (uniqueMDiffOn_smoothBall T)).comp_continuous h1 fun q => q.1.2
  · obtain ⟨A, hA, -⟩ := carriesOrientation_ballMap hW p.2
    have := A.bijective.comp (hbij p.1.2)
    exact (funext fun v => hA _ : ⇑A ∘ radialVector F p.1.2 = ballFrame T b F p) ▸ this
  · obtain ⟨A, hA, hAo⟩ := carriesOrientation_ballMap hW p.2
    obtain ⟨c, hc, hcv⟩ := Basis.exists_basis_of_det_pos _ (hdet p.1.2)
    let B' : Basis (Fin 4) ℝ E4 := B
    let i₄ : Fin 4 ≃ Fin (finrank ℝ E4) := finCongr finrank_euclideanSpace_fin.symm
    have e : B'.reindex i₄ = ((c.reindex i₄).map A).reindex (finCongr rfl) :=
      Basis.eq_of_apply_eq fun i => by
        rw [Basis.reindex_apply, Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, hA, hcv]
        exact hB _
    show (B'.reindex i₄).orientation = _
    rw [e, Basis.orientation_reindex, Basis.orientation_map, Basis.orientation_reindex, hc]
    exact hAo

end FurtherNotions.QuadraticCorrection

end
