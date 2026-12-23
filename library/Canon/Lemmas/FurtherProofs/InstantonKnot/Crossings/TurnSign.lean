/-
The sign of the turn of a crossing circle.
-/
import Canon.Lemmas.Clasper.TubeShrink
import Canon.Lemmas.Kirby.CrossingCircle.TwistTube
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Manifold.Orientation.Euclidean

/-!
# The sign of the turn of a crossing circle

The tube round the crossing circle of a box preserves orientation in the coordinates of the box.  So
the tube of the circle in the 3-sphere that preserves orientation is that of the box, conjugated
exactly if the box preserves orientation, which is the sign of the turn.

## Main results

* `FurtherProofs.InstantonKnot.turn_eq_neg_sign`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Knot Kirby.CrossingCircle Complex

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivative of the tube round a crossing circle at a point of the circle. -/
theorem fderiv_tubeCoord_zero (v : ℝ × ℂ) :
    fderiv ℝ tubeCoord 0 v = (-v.2.im / 8, ((v.2.re / 12 : ℝ) : ℂ) + 3 * (v.1 * I)) := by
  obtain ⟨a, b⟩ := v
  have hd0 : discCoord 0 = 0 := by simp [discCoord, OpenPartialHomeomorph.univUnitBall]
  have hz : HasDerivAt (fun s : ℝ => discCoord (s • b)) ((1 / 8 : ℝ) • conj b) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => conj (s • b)) (conj b) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (conj b)
    have h2 : HasFDerivAt Clasper.discShrink (ContinuousLinearMap.id ℝ ℂ)
        (conj ((0 : ℝ) • b)) := by
      rw [zero_smul, map_zero]
      exact Clasper.fderiv_discShrink_zero ▸
        (Clasper.contDiff_discShrink.differentiable (by simp) 0).hasFDerivAt
    exact (h2.comp_hasDerivAt (0 : ℝ) h1).const_smul (1 / 8 : ℝ)
  have hv : HasDerivAt (fun s : ℝ => 2 / (1 - discCoord (s • b))) (conj b / 4) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (2 : ℂ)).div (hz.const_sub 1) (by simp [hd0])).congr_deriv ?_
    simp [hd0]
    ring
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  have him := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  have hfst : HasDerivAt (fun s : ℝ => (halfPlane (discCoord (s • b))).1) (-b.im / 8) 0 := by
    refine (him.div hre (by simp [hd0])).congr_deriv ?_
    simp [hd0]
    ring
  have hsnd : HasDerivAt (fun s : ℝ => (halfPlane (discCoord (s • b))).2) (b.re / 2) 0 := by
    refine ((((hasDerivAt_const (0 : ℝ) (2 : ℝ)).div hre (by simp [hd0])).const_sub 1).const_mul 4
      |>.const_add 9).congr_deriv ?_
    simp [hd0]
    ring
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hroot : HasDerivAt (fun s : ℝ => √(halfPlane (discCoord (s • b))).2) (b.re / 12) 0 := by
    refine (hsnd.sqrt (by simp [hd0, halfPlane])).congr_deriv ?_
    simp [hd0, halfPlane, h9]
    ring
  have hexp : HasDerivAt (fun s : ℝ => exp ((s * a : ℝ) * I)) (a * I) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const a).ofReal_comp).mul_const I).cexp
  have hline : HasDerivAt (fun s : ℝ => tubeCoord (s • (a, b)))
      (-b.im / 8, ((b.re / 12 : ℝ) : ℂ) + 3 * (a * I)) 0 := by
    refine hfst.prodMk ((hroot.ofReal_comp.mul hexp).congr_deriv ?_)
    simp [hd0, halfPlane, h9]
  have h0 : HasDerivAt (fun s : ℝ => s • ((a, b) : ℝ × ℂ)) (a, b) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((a, b) : ℝ × ℂ)
  have hF : HasFDerivAt tubeCoord (fderiv ℝ tubeCoord 0) ((0 : ℝ) • ((a, b) : ℝ × ℂ)) := by
    rw [zero_smul]
    exact (contDiff_tubeCoord.differentiable (by simp) 0).hasFDerivAt
  have h1 := hF.comp_hasDerivAt (0 : ℝ) h0
  exact h1.unique hline

/-- The tube round a crossing circle preserves orientation. -/
theorem preservesAt_tubeCoord_zero :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      tubeCoord 0 := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  change 0 < LinearMap.det (fderiv ℝ tubeCoord 0 : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
  rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, fderiv_tubeCoord_zero]
  norm_num

/-- Thinning the disc coordinate preserves orientation at the origin. -/
theorem preservesAt_thin {ε : ℝ} (hε : 0 < ε) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (fun p : ℝ × ℂ => (p.1, ε • Clasper.discShrink p.2)) 0 := by
  let D : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℂ)
  refine Manifold.Orientation.PreservesAt.comp (g := D)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    (Clasper.preservesAt_discMap_discShrink 0) D.differentiableAt.mdifferentiableAt
    (Clasper.contDiff_discMap_discShrink.differentiable (by simp) 0).mdifferentiableAt
  rw [D.fderiv]
  change 0 < LinearMap.det (LinearMap.prodMap LinearMap.id (ε • LinearMap.id) :
    ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
  positivity

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **The sign of the turn of a crossing circle** is that of its box. -/
theorem turn_eq_neg_sign {m n : ℕ} {L : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3}
    (hbox : IsBox L a b Φ) (s : ℤˣ)
    (hΦ : ∀ p ∈ window, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt
        (if s = 1 then -Manifold.Orientation.euclidean 3 else Manifold.Orientation.euclidean 3) Φ p)
    {LS : Link (𝓡 3) S3 (n + 1)} {T : Tube LS} (hT : T.PreservesOrientation o3) {q : ℤ}
    (hq : q = 1 ∨ q = -1) {ε : ℝ} (hε : 0 < ε)
    (htube : ∀ t w, T (Fin.last n) (t, w) = stereoInv (Φ (tubeCoord
      (t, ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w))))) :
    q = -(s : ℤ) := by
  set ψ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, ε • Clasper.discShrink p.2)
  have hψ0 : ψ 0 = 0 := Prod.ext rfl (by simp [ψ, Clasper.discShrink_zero])
  have hs : ContDiff ℝ ∞ ψ :=
    contDiff_fst.prodMk ((Clasper.contDiff_discShrink.comp contDiff_snd).const_smul ε)
  have h0 : tubeCoord (ψ 0) ∈ window := by
    rw [hψ0, show (0 : ℝ × ℂ) = (0, 0) from rfl, tubeCoord_zero]
    simp [window]
    norm_num
  have h1 := (hψ0 ▸ preservesAt_tubeCoord_zero).comp (preservesAt_thin hε)
    (contDiff_tubeCoord.differentiable (by simp) (ψ 0)).mdifferentiableAt
    (hs.differentiable (by simp) 0).mdifferentiableAt
  have hd1 := ((contDiff_tubeCoord.comp hs).differentiable (by simp) 0).mdifferentiableAt
  have hd2 := (hbox.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds h0)).mdifferentiableAt (by simp)
  have h2 := Manifold.Orientation.PreservesAt.comp (f := tubeCoord ∘ ψ) (hΦ _ h0) h1 hd2 hd1
  have hd3 := contMDiff_stereoInv.mdifferentiableAt (x := Φ (tubeCoord (ψ 0))) (by simp)
  obtain rfl | rfl := hq <;> obtain rfl | rfl := Int.units_eq_one_or s
  · have h3 := Manifold.Orientation.PreservesAt.comp (f := Φ ∘ tubeCoord ∘ ψ)
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_stereoInv _)) h2 hd3
      (hd2.comp 0 hd1)
    have h4 : T (Fin.last n) = stereoInv ∘ Φ ∘ tubeCoord ∘ ψ := funext fun p => htube p.1 p.2
    exact absurd h3 (h4 ▸ hT (Fin.last n) 0).not_neg
  · simp
  · simp
  · have h3 := Manifold.Orientation.PreservesAt.comp (f := Φ ∘ tubeCoord ∘ ψ)
      (preserves_stereoInv _) h2 hd3 (hd2.comp 0 hd1)
    have h4 : T.conj (Fin.last n) = stereoInv ∘ Φ ∘ tubeCoord ∘ ψ := funext fun p =>
      (htube p.1 _).trans (by simp [ψ])
    exact absurd (h4 ▸ Tube.conj_preserves_neg (hT (Fin.last n)) 0) h3.not_neg

end FurtherProofs.InstantonKnot
