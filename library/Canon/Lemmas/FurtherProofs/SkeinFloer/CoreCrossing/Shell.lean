/-
The shell of a tube as a thickened torus.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Defs
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Skein.ChebyshevFrobenius.TubeTwist

/-!
# The shell of a tube

Between two round tubes about the core of a tube `π : ℝ³ → M` lies a thickened torus.  It is covered
by `ℝ³`, with deck group `ℤ² × 0`: the first coordinate of the cover runs along the core, the
second one once round the meridian and once back along the core, and the third one is the height.
In these coordinates the two legs `t = t₀`, `x = 0` of a strip across the tube are the vertical
lines over `(0, 0)` and over `(1 / 2, 1 / 2)`.

## Main definitions and results

* `FurtherProofs.SkeinFloer.shellMap`: the coordinates.
* `FurtherProofs.SkeinFloer.isLatticeCover_comp_shellMap`: they cover a thickened torus.
* `FurtherProofs.SkeinFloer.preserves_shellMap`: the orientation.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

/-- The point of `ℝ³` at the distance `r z` from the axis, at the angle `2 π y` from the negative
half axis of the third coordinate, and at the height `t₀ + x - y` along the axis. -/
def shellMap (t₀ : ℝ) (r : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t₀ + p 0 - p 1, r (p 2) * Real.sin (2 * Real.pi * p 1),
    -(r (p 2) * Real.cos (2 * Real.pi * p 1))]

variable {t₀ : ℝ} {r : ℝ → ℝ}

/-- The coordinates of the shell are smooth. -/
theorem contDiff_shellMap (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (shellMap t₀ r) := by
  unfold shellMap
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => r (p 2) :=
    hr.comp (by fun_prop : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2)
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The Jacobian determinant of the coordinates of the shell. -/
theorem det_fderiv_shellMap (hr : ContDiff ℝ ∞ r) (p : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det (fderiv ℝ (shellMap t₀ r) p).toLinearMap =
      -(2 * Real.pi * r (p 2) * deriv r (p 2)) := by
  have hr' : HasDerivAt r (deriv r (p 2)) (p 2) := (hr.differentiable (by simp) _).hasDerivAt
  have hp : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hd : DifferentiableAt ℝ (shellMap t₀ r) p :=
    (contDiff_shellMap hr).differentiable (by simp) p
  have hcoord : ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)), fderiv ℝ (shellMap t₀ r) p v i =
      fderiv ℝ (fun q => shellMap t₀ r q i) p v := fun i v => by
    have h1 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
      hd.hasFDerivAt).fderiv
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h1).symm
  have hs : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => Real.sin (2 * Real.pi * q 1)) _ p :=
    ((hp 1).const_mul (2 * Real.pi)).sin
  have hc : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => Real.cos (2 * Real.pi * q 1)) _ p :=
    ((hp 1).const_mul (2 * Real.pi)).cos
  have hr2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => r (q 2)) _ p :=
    hr'.comp_hasFDerivAt p (hp 2)
  have h0 : HasFDerivAt (fun q => shellMap t₀ r q 0) _ p :=
    ((hp 0).const_add t₀).sub (hp 1)
  have h1 : HasFDerivAt (fun q => shellMap t₀ r q 1) _ p := hr2.mul hs
  have h2 : HasFDerivAt (fun q => shellMap t₀ r q 2) _ p := (hr2.mul hc).neg
  have e0 : ∀ v, fderiv ℝ (shellMap t₀ r) p v 0 = v 0 - v 1 := fun v => by
    rw [hcoord, h0.fderiv]
    simp
  have e1 : ∀ v, fderiv ℝ (shellMap t₀ r) p v 1 =
      r (p 2) * (Real.cos (2 * Real.pi * p 1) * (2 * Real.pi * v 1)) +
        Real.sin (2 * Real.pi * p 1) * (deriv r (p 2) * v 2) := fun v => by
    rw [hcoord, h1.fderiv]
    simp
  have e2 : ∀ v, fderiv ℝ (shellMap t₀ r) p v 2 =
      r (p 2) * (Real.sin (2 * Real.pi * p 1) * (2 * Real.pi * v 1)) -
        Real.cos (2 * Real.pi * p 1) * (deriv r (p 2) * v 2) := fun v => by
    rw [hcoord, h2.fderiv]
    simp
    ring
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * p 1)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, e0, e1, e2]
  simp
  linear_combination (-(2 * Real.pi * r (p 2) * deriv r (p 2))) * hcs

/-- The coordinates of the shell are regular where the distance to the axis is. -/
theorem injective_fderiv_shellMap (hr : ContDiff ℝ ∞ r) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : r (p 2) ≠ 0) (h' : deriv r (p 2) ≠ 0) : Injective (fderiv ℝ (shellMap t₀ r) p) := by
  have h1 : IsUnit (fderiv ℝ (shellMap t₀ r) p).toLinearMap := by
    rw [LinearMap.isUnit_iff_isUnit_det, det_fderiv_shellMap hr, isUnit_iff_ne_zero]
    have hpi := Real.pi_ne_zero
    exact neg_ne_zero.2 (by positivity)
  exact ((Module.End.isUnit_iff _).1 h1).1

/-- Two points have the same coordinates in the shell, up to the periods of the tube, exactly when
they differ by a vector of the lattice `ℤ² × 0`. -/
theorem shellMap_sub_mem_iff (hr0 : ∀ z, 0 < r z) (hri : Injective r)
    (p q : EuclideanSpace ℝ (Fin 3)) :
    shellMap t₀ r p - shellMap t₀ r q ∈ tubeLattice ↔ p - q ∈ gridLattice := by
  have hpi := Real.pi_pos
  rw [KCF.mem_axisLattice_iff, mem_gridLattice]
  simp only [shellMap, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨k, h0, h1, h2⟩
    have e1 : r (p 2) * Real.sin (2 * Real.pi * p 1) = r (q 2) * Real.sin (2 * Real.pi * q 1) := by
      linarith
    have e2 : r (p 2) * Real.cos (2 * Real.pi * p 1) = r (q 2) * Real.cos (2 * Real.pi * q 1) := by
      linarith
    have hsq : r (p 2) ^ 2 = r (q 2) ^ 2 := by
      have hp := Real.sin_sq_add_cos_sq (2 * Real.pi * p 1)
      have hq := Real.sin_sq_add_cos_sq (2 * Real.pi * q 1)
      calc r (p 2) ^ 2 = (r (p 2) * Real.sin (2 * Real.pi * p 1)) ^ 2 +
            (r (p 2) * Real.cos (2 * Real.pi * p 1)) ^ 2 := by
              linear_combination (-(r (p 2) ^ 2)) * hp
        _ = r (q 2) ^ 2 := by
              rw [e1, e2]
              linear_combination r (q 2) ^ 2 * hq
    have hr1 : r (p 2) = r (q 2) := by
      rwa [sq_eq_sq₀ (hr0 _).le (hr0 _).le] at hsq
    rw [hr1] at e1 e2
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ (hr0 _).ne' e2) (mul_left_cancel₀ (hr0 _).ne' e1))
    have hm1 : p 1 - q 1 = m :=
      mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linarith)
    refine ⟨⟨k + m, ?_⟩, ⟨m, hm1⟩, sub_eq_zero.2 (hri hr1)⟩
    push_cast
    linarith
  · rintro ⟨⟨k, h0⟩, ⟨m, h1⟩, h2⟩
    have e1 : 2 * Real.pi * p 1 = 2 * Real.pi * q 1 + m * (2 * Real.pi) := by
      rw [← h1]
      ring
    refine ⟨k - m, ?_, ?_, ?_⟩
    · push_cast
      linarith
    · rw [sub_eq_zero.1 h2, e1, Real.sin_add_int_mul_two_pi, sub_self]
    · rw [sub_eq_zero.1 h2, e1, Real.cos_add_int_mul_two_pi, sub_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- **The shell of a tube** is a thickened torus, covered by `ℝ³` with deck group `ℤ² × 0`. -/
theorem isLatticeCover_comp_shellMap (hπ : IsLatticeCover I π tubeLattice) (hr : ContDiff ℝ ∞ r)
    (hr0 : ∀ z, 0 < r z) (hri : Injective r) (hr' : ∀ z, deriv r z ≠ 0) :
    IsLatticeCover I (π ∘ shellMap t₀ r) gridLattice := by
  have hs := contDiff_shellMap (t₀ := t₀) hr
  refine ⟨hπ.1.comp hs.contMDiff, fun p => ?_, fun p => hπ.2.2.1 _, fun p q => ?_⟩
  · rw [mfderiv_comp p (hπ.1.mdifferentiableAt (by simp))
      (hs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hπ.2.1 _).comp (injective_fderiv_shellMap hr (hr0 _).ne' (hr' _))
  · rw [comp_apply, comp_apply, hπ.2.2.2, shellMap_sub_mem_iff hr0 hri]

/-- The coordinates of the shell preserve orientation if the distance to the axis decreases. -/
theorem preserves_shellMap (hr : ContDiff ℝ ∞ r) (hr0 : ∀ z, 0 < r z) (hr' : ∀ z, deriv r z < 0) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (shellMap t₀ r) := fun p => by
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl mfderiv_eq_fderiv ?_
  refine lt_of_lt_of_eq ?_ (det_fderiv_shellMap hr p).symm
  rw [← mul_neg]
  exact mul_pos (mul_pos Real.two_pi_pos (hr0 _)) (neg_pos.2 (hr' _))

/-- The coordinates of the shell reverse orientation if the distance to the axis increases. -/
theorem reverses_shellMap (hr : ContDiff ℝ ∞ r) (hr0 : ∀ z, 0 < r z) (hr' : ∀ z, 0 < deriv r z) :
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3)
      (shellMap t₀ r) := fun p => by
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl mfderiv_eq_fderiv ?_
  refine lt_of_eq_of_lt (det_fderiv_shellMap hr p) ?_
  exact neg_neg_of_pos (mul_pos (mul_pos Real.two_pi_pos (hr0 _)) (hr' _))

variable [IsManifold I ∞ M]

/-- **Coordinates of the shell.**  Between the round tubes of radii `ρ₁ < ρ₂` about the core of a
tube of an oriented three-manifold lies a thickened torus with an orientation-preserving cover by
`ℝ³`, on which the distance to the core is an affine function of the height for the heights in
`[-1, 1]`. -/
theorem exists_shellMap (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (hπ : IsLatticeCover I π tubeLattice) (t₀ : ℝ) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : ρ₁ < ρ₂) :
    ∃ (r : ℝ → ℝ) (α β : ℝ), β ≠ 0 ∧ (∀ z, r z ∈ Ioo ρ₁ ρ₂) ∧
      (∀ z ∈ Icc (-1 : ℝ) 1, r z = α + β * z) ∧
      IsLatticeCover I (π ∘ shellMap t₀ r) gridLattice ∧
      (Manifold.Orientation.euclidean 3).Preserves o (π ∘ shellMap t₀ r) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  -- the distance to the core, increasing or decreasing
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (ρ₂ - ρ₁) / 8 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set R : ℝ → ℝ → ℝ := fun s z => (ρ₁ + ρ₂) / 2 + s * δ * compressLine 1 z with hR
  have hRs : ∀ s, ContDiff ℝ ∞ (R s) := fun s =>
    contDiff_const.add (contDiff_const.mul (contDiff_compressLine 1))
  have hRd : ∀ s z, deriv (R s) z = s * δ * deriv (compressLine 1) z := fun s z => by
    have h := ((contDiff_compressLine 1).differentiable (by simp) z).hasDerivAt
    exact ((h.const_mul (s * δ)).const_add ((ρ₁ + ρ₂) / 2)).deriv
  have hRI : ∀ s, |s| = 1 → ∀ z, R s z ∈ Ioo ρ₁ ρ₂ := fun s hs z => by
    have h1 : |s * δ * compressLine 1 z| < δ * 4 := by
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hδ0]
      have := abs_compressLine_lt one_pos z
      exact mul_lt_mul_of_pos_left (by linarith) hδ0
    rw [abs_lt] at h1
    constructor
    · simp only [hR]; linarith [h1.1]
    · simp only [hR]; linarith [h1.2]
  have hRa : ∀ s, ∀ z ∈ Icc (-1 : ℝ) 1, R s z = (ρ₁ + ρ₂) / 2 + s * δ * z := fun s z hz => by
    have h1 : |z| ≤ 3 := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    simp only [hR, compressLine_of_abs_le one_pos h1]
  have hRi : ∀ s, |s| = 1 → Injective (R s) := fun s hs z z' h => by
    have h1 : s * δ ≠ 0 := mul_ne_zero (abs_pos.1 (by rw [hs]; exact one_pos)) hδ0.ne'
    exact (strictMono_of_deriv_pos fun t => deriv_compressLine_pos one_pos t).injective
      (mul_left_cancel₀ h1 (add_left_cancel h))
  have key : ∀ s, |s| = 1 → (Manifold.Orientation.euclidean 3).Preserves o (π ∘ shellMap t₀ (R s)) →
      ∃ (r : ℝ → ℝ) (α β : ℝ), β ≠ 0 ∧ (∀ z, r z ∈ Ioo ρ₁ ρ₂) ∧
        (∀ z ∈ Icc (-1 : ℝ) 1, r z = α + β * z) ∧
        IsLatticeCover I (π ∘ shellMap t₀ r) gridLattice ∧
        (Manifold.Orientation.euclidean 3).Preserves o (π ∘ shellMap t₀ r) := fun s hs h => by
    have h1 : s * δ ≠ 0 := mul_ne_zero (abs_pos.1 (by rw [hs]; exact one_pos)) hδ0.ne'
    refine ⟨R s, _, s * δ, h1, hRI s hs, hRa s, ?_, h⟩
    refine isLatticeCover_comp_shellMap hπ (hRs s) (fun z => h₁.trans (hRI s hs z).1) (hRi s hs)
      fun z => ?_
    rw [hRd]
    exact mul_ne_zero h1 (deriv_compressLine_pos one_pos z).ne'
  have hsm : ∀ s p, MDifferentiableAt (𝓡 3) (𝓡 3) (shellMap t₀ (R s)) p := fun s p =>
    (contDiff_shellMap (hRs s)).contMDiff.mdifferentiableAt (by simp)
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (Manifold.Orientation.euclidean 3) o
    (n := ∞) (by simp) isPreconnected_univ (fun x _ => hπ.isLocalDiffeomorphAt hE x) with h | h
  · refine key (-1) (by simp) fun p => (h _ (mem_univ _)).comp (preserves_shellMap (hRs _)
      (fun z => h₁.trans (hRI _ (by simp) z).1) (fun z => ?_) p)
      (hπ.1.mdifferentiableAt (by simp)) (hsm _ p)
    rw [hRd]
    have := mul_pos hδ0 (deriv_compressLine_pos one_pos z)
    linarith
  · have h' : (-Manifold.Orientation.euclidean 3).Preserves o π :=
      Manifold.Orientation.neg_preserves_iff.2 fun x => h x (mem_univ x)
    refine key 1 (by simp) fun p => (h' _).comp (reverses_shellMap (hRs _)
      (fun z => h₁.trans (hRI _ (by simp) z).1) (fun z => ?_) p)
      (hπ.1.mdifferentiableAt (by simp)) (hsm _ p)
    rw [hRd, one_mul]
    exact mul_pos hδ0 (deriv_compressLine_pos one_pos z)

end FurtherProofs.SkeinFloer
