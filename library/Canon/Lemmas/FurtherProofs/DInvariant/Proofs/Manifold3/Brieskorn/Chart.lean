import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.Brieskorn.Lift
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Coordinates on Brieskorn manifolds

The circle action moves the monomial section to positive coordinates over `ℂ ∖ {0, 1}`; around an
exceptional orbit the map of the solid torus is positive at the core.

## Main results

* `FurtherProofs.DInvariant.Manifold3.sectionVector`,
  `FurtherProofs.DInvariant.Manifold3.preservesAt_sectionVector`
* `FurtherProofs.DInvariant.Manifold3.preservesAt_coreMap` -/

open scoped Manifold ContDiff Topology ComplexConjugate

open Module Complex Set Filter Function Metric

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

variable {p : Fin 3 → ℕ} {u : Fin 3 → ℤ}

/-- The section moved by the angle `φ` along the circle action. -/
def sectionVector (p : Fin 3 → ℕ) (u : Fin 3 → ℤ) (x : ℝ × ℂ) : EuclideanSpace ℂ (Fin 3) :=
  weightScale (brieskornWeight p) ((x.1 : ℂ) * I) (brieskornSection p u x.2)

/-- The points with the coordinate of the section defined. -/
def sectionDomain : Set (ℝ × ℂ) := univ ×ˢ {0, 1}ᶜ

/-- The solid torus on which the coordinate of the cusp has norm less than `1`. -/
def coreDomain : Set (ℝ × ℂ) := univ ×ˢ ball 0 1

/-- The domain of the section is open. -/
theorem isOpen_sectionDomain : IsOpen sectionDomain :=
  isOpen_univ.prod ((toFinite _).isClosed.isOpen_compl)

/-- The domain around the core is open. -/
theorem isOpen_coreDomain : IsOpen coreDomain := isOpen_univ.prod isOpen_ball

variable (hu : ∑ i, u i * brieskornWeight p i = 1) (hp : ∀ i, 0 < p i)

/-- The coordinates of the moved section do not vanish. -/
theorem sectionVector_apply_ne_zero {x : ℝ × ℂ} (hx : x ∈ sectionDomain) (j : Fin 3) :
    sectionVector p u x j ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (brieskornSection_ne_zero hx.2 j)

include hu hp in
/-- The moved section lies on the surface. -/
theorem sectionVector_mem {x : ℝ × ℂ} (hx : x ∈ sectionDomain) :
    sectionVector p u x ∈ surfaceCone p := by
  refine weightScale_mem_surfaceCone _ ⟨fun h => ?_, sum_brieskornSection_pow hu hp hx.2⟩
  exact brieskornSection_ne_zero hx.2 0 (by rw [h]; rfl)

include hp in
/-- The coordinate of the cusp on the solid torus. -/
theorem norm_coreCoord_lt {i : Fin 3} {x : ℝ × ℂ} (hx : x ∈ coreDomain) :
    ‖coreCoord p i x‖ < 1 := by
  rw [coreCoord, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_exp]
  simp only [mul_re, natCast_re, ofReal_re, natCast_im, ofReal_im, I_re, I_im, mul_im]
  simp only [mul_zero, sub_zero, zero_mul, add_zero, mul_one, Real.exp_zero]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hx.2) (hp i).ne'

include hu hp in
/-- The scaled section on the solid torus lies on the surface. -/
theorem coreMap_mem {i : Fin 3} {x : ℝ × ℂ} (hx : x ∈ coreDomain) :
    coreMap p u i x ∈ surfaceCone p := by
  have h4 : ‖coreCoord p i x‖ < 4 := (norm_coreCoord_lt hp hx).trans (by norm_num)
  refine ⟨fun h => coreMap_ne_zero i h4 (j := i + 1)
    ((show ∀ k : Fin 3, k ≠ k + 1 by decide) i) (by rw [h]; rfl),
    sum_coreMap_pow hu hp i h4⟩

/-- The moved section is smooth. -/
theorem contDiffAt_sectionVector {x : ℝ × ℂ} (hx : x ∈ sectionDomain) :
    ContDiffAt ℝ ∞ (sectionVector p u) x := by
  have hx' := hx.2
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx'
  refine contDiffAt_piLp' (p := 2) fun j => ?_
  have hz : ∀ (n : ℤ) {z : ℂ}, z ≠ 0 → ContDiffAt ℝ ∞ (fun y : ℂ => y ^ n) z := fun n z hz =>
    ((analyticAt_id (𝕜 := ℂ)).zpow hz).contDiffAt.restrict_scalars ℝ
  simp only [sectionVector, weightScale_apply, brieskornSection_apply]
  refine ((contDiffAt_const.mul
    ((ofRealCLM.contDiff.comp contDiff_fst).contDiffAt.mul contDiffAt_const)).cexp).mul
    ((contDiffAt_const.mul ?_).mul ?_)
  · exact (hz _ hx'.1).comp x contDiffAt_snd
  · exact (hz _ (sub_ne_zero.2 (Ne.symm hx'.2))).comp x (contDiffAt_const.sub contDiffAt_snd)

include hp in
/-- The scaled section on the solid torus is smooth. -/
theorem contDiffAt_coreMap {i : Fin 3} {x : ℝ × ℂ} (hx : x ∈ coreDomain) :
    ContDiffAt ℝ ∞ (coreMap p u i) x := by
  have h4 : ‖coreCoord p i x‖ < 4 := (norm_coreCoord_lt hp hx).trans (by norm_num)
  have hc : ContDiff ℝ ∞ fun y : ℝ × ℂ => conj y.2 :=
    Complex.conjCLE.contDiff.comp contDiff_snd
  have hξ : ContDiff ℝ ∞ (coreCoord p i) :=
    (hc.pow _).mul ((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)).mul
      contDiff_const).cexp
  refine contDiffAt_piLp' (p := 2) fun j => ?_
  simp only [coreMap_apply]
  refine ((((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)).mul
    contDiff_const).cexp).contDiffAt.mul ?_).mul
    (((contDiffAt_endFactor i j h4).restrict_scalars ℝ).comp x hξ.contDiffAt)
  split_ifs
  · exact hc.contDiffAt
  · exact contDiffAt_const

variable {M : Type*} [Nonempty M] {F : M → EuclideanSpace ℂ (Fin 3)} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (hrange : range F = brieskornLink p)
  (hF : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F)
  (hor : IsLinkOrientationAlong p F o)

include hu hp hrange hF hor in
/-- **The coordinates over the plane without two points are positive.** -/
theorem preservesAt_sectionVector {x : ℝ × ℂ} (hx : x ∈ sectionDomain) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o
      (fun y => brieskornLift p F (sectionVector p u y)) x := by
  obtain ⟨φ, ζ⟩ := x
  have hζ := hx.2
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hζ
  have hζ1 : 1 - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hζ.2)
  set n := endExponent p u with hn
  -- the derivative of the monomials
  set d : Fin 3 → ℂ := fun j =>
    brieskornSection p u ζ j * ((n 1 j : ℂ) / ζ - (n 2 j : ℂ) / (1 - ζ)) with hd
  have hσ : ∀ j, HasDerivAt (fun y => brieskornSection p u y j) (d j) ζ := by
    intro j
    have h1 := (hasDerivAt_zpow (n 1 j) ζ (Or.inl hζ.1)).const_mul (sectionRoot p j)
    have h2 := (hasDerivAt_zpow (n 2 j) (1 - ζ) (Or.inl hζ1)).comp ζ
      ((hasDerivAt_id ζ).const_sub 1)
    refine (h1.mul h2).congr_deriv ?_
    simp only [hd, brieskornSection_apply, Function.comp_apply, ← hn]
    rw [zpow_sub_one₀ hζ.1, zpow_sub_one₀ hζ1]
    field_simp
    ring
  set W := brieskornWeight p
  set U : EuclideanSpace ℂ (Fin 3) := weightScale W ((φ : ℂ) * I) (WithLp.toLp 2 d)
  refine preservesAt_brieskornLift hp hrange hF hor isOpen_sectionDomain
    (fun y hy => contDiffAt_sectionVector hy) (fun y hy => sectionVector_mem hu hp hy) hx
    (U := U) ?_ (T := LinearMap.id) (by simp) fun v => ?_
  · have hcomm : weightMul W (sectionVector p u (φ, ζ)) =
        weightScale W ((φ : ℂ) * I) (weightMul W (brieskornSection p u ζ)) := by
      ext i
      simp [sectionVector, W]
      ring
    have hne : ∀ j, brieskornSection p u ζ j ≠ 0 := brieskornSection_ne_zero hx.2
    have hW0 : ∀ j, (W j : ℂ) ≠ 0 := fun j =>
      Nat.cast_ne_zero.2 (brieskornWeight_pos hp j).ne'
    rw [LinearIndependent.pair_iff' fun h => mul_ne_zero (hW0 0)
      (sectionVector_apply_ne_zero hx 0) (by
        simpa using congrArg (fun z : (EuclideanSpace ℂ (Fin 3)) => z 0) h)]
    intro a h
    rw [hcomm, ← map_smul] at h
    have h' := weightScale_injective _ h
    have hj : ∀ j, a * (brieskornWeight p j : ℂ) =
        (n 1 j : ℂ) / ζ - (n 2 j : ℂ) / (1 - ζ) := fun j => by
      refine mul_left_cancel₀ (hne j) ?_
      have := congrArg (fun z : (EuclideanSpace ℂ (Fin 3)) => z j) h'
      simp [hd, W, -brieskornSection_apply] at this
      linear_combination this
    have e : ∀ j, a * (∏ k, p k : ℕ) =
        ((n 1 j * p j : ℤ) : ℂ) / ζ - ((n 2 j * p j : ℤ) : ℂ) / (1 - ζ) := fun j => by
      rw [← brieskornWeight_mul p j]
      push_cast
      linear_combination (p j : ℂ) * hj j
    have := (e 1).symm.trans (e 0)
    simp only [hn, endExponent_mul hu] at this
    simp at this
    rw [div_left_inj' hζ.1] at this
    exact one_ne_zero (by linear_combination this)
  · ext j
    have h1 : HasFDerivAt (fun y : ℝ × ℂ => cexp ((W j : ℂ) * ((y.1 : ℂ) * I)))
        (cexp ((W j : ℂ) * ((φ : ℂ) * I)) •
          ((W j : ℂ) • I • ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))) (φ, ζ) :=
      (((ofRealCLM.hasFDerivAt.comp (φ, ζ) hasFDerivAt_fst).mul_const I).const_mul _).cexp
    have h2 := ((hσ j).hasFDerivAt.restrictScalars ℝ).comp (φ, ζ)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := (φ, ζ)))
    rw [fderiv_apply_coord ((contDiffAt_sectionVector hx).differentiableAt (by simp))
      (h1.mul h2)]
    simp [U, W, sectionVector, hd, Complex.real_smul]
    ring

include hu hp hrange hF hor in
/-- **The solid torus is positive at the core.** -/
theorem preservesAt_coreMap (i : Fin 3) (hi : 2 ≤ p i) (t : ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o
      (fun y => brieskornLift p F (coreMap p u i y)) (t, 0) := by
  have hx : ((t, 0) : ℝ × ℂ) ∈ coreDomain := ⟨mem_univ _, mem_ball_self one_pos⟩
  set Z := coreMap p u i
  set W := brieskornWeight p
  set U : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single i (endFactor p u i i 0)
  have hc0 : coreCoord p i (t, 0) = 0 := by simp [coreCoord, zero_pow (by omega : p i ≠ 0)]
  have hZi : Z (t, 0) i = 0 := by simp [Z]
  let T : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ :=
    LinearMap.prodMap ((-(p i : ℝ)⁻¹) • LinearMap.id) Complex.conjAe.toLinearMap
  refine preservesAt_brieskornLift hp hrange hF hor isOpen_coreDomain
    (fun y hy => contDiffAt_coreMap hp hy) (fun y hy => coreMap_mem hu hp hy) hx (U := U) ?_
    (T := T) ?_ fun v => ?_
  · have hne : i ≠ i + 1 := (show ∀ k : Fin 3, k ≠ k + 1 by decide) i
    rw [LinearIndependent.pair_iff' fun h => mul_ne_zero
      (Nat.cast_ne_zero (R := ℂ) |>.2 (brieskornWeight_pos hp (i + 1)).ne')
      (coreMap_ne_zero (x := (t, (0 : ℂ))) (u := u) i (by rw [hc0]; simp) hne)
      (by simpa using congrArg (fun z : (EuclideanSpace ℂ (Fin 3)) => z (i + 1)) h)]
    intro a h
    have := congrArg (fun z : (EuclideanSpace ℂ (Fin 3)) => z i) h
    simp [U] at this
    exact endFactor_ne_zero i i (by simp : ‖(0 : ℂ)‖ < 4) this.symm
  · simp only [T, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, Complex.det_conjAe,
      finrank_self]
    simp [hp i]
  · ext j
    have hconj : HasFDerivAt (fun y : ℝ × ℂ => conj y.2)
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
      Complex.conjCLE.hasFDerivAt.comp (t, 0) hasFDerivAt_snd
    have hcast : HasFDerivAt (fun y : ℝ × ℂ => (y.1 : ℂ))
        (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) (t, 0) :=
      ofRealCLM.hasFDerivAt.comp (t, 0) hasFDerivAt_fst
    have hξ : HasFDerivAt (coreCoord p i) (0 : ℝ × ℂ →L[ℝ] ℂ) (t, 0) := by
      have h := (hconj.pow (p i)).fun_mul
        (((hcast.const_mul (brieskornWeight p i : ℂ)).mul_const I).cexp)
      refine h.congr_fderiv ?_
      ext <;> simp [zero_pow (by omega : p i ≠ 0), zero_pow (by omega : p i - 1 ≠ 0)]
    have hR : HasFDerivAt (fun y => endFactor p u i j (coreCoord p i y))
        (0 : ℝ × ℂ →L[ℝ] ℂ) (t, 0) := by
      have h := (((contDiffAt_endFactor (p := p) (u := u) i j (ξ := coreCoord p i (t, 0))
        (by rw [hc0]; simp)).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp
          (t, (0 : ℂ)) hξ
      simpa [Function.comp_def] using h
    have hE := ((hcast.const_mul (-(coreTwist p u i j : ℂ))).mul_const I).cexp
    have hD := (contDiffAt_coreMap (u := u) (i := i) hp hx).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have htw : (coreTwist p u i j : ℂ) * p i = if i = j then 0 else (brieskornWeight p j : ℂ) := by
      have hPj : (brieskornWeight p i : ℂ) * p i = brieskornWeight p j * p j := by
        exact_mod_cast (brieskornWeight_mul p i).trans (brieskornWeight_mul p j).symm
      have hpj : (p j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp j).ne'
      have := congrArg (Int.cast : ℤ → ℂ) (coreTwist_mul hu i j)
      push_cast at this
      refine mul_right_cancel₀ hpj ?_
      rw [mul_right_comm, this]
      split_ifs <;> simp [hPj]
    have hpi : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl] at htw
      have h := (hE.fun_mul hconj).fun_mul hR
      rw [fderiv_apply_coord hD (h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        simp [coreMap_apply]))]
      simp [T, U, hc0, (mul_eq_zero.1 htw).resolve_right hpi]
      ring
    · rw [if_neg hij] at htw
      have h := (hE.fun_mul (hasFDerivAt_const (1 : ℂ) (t, (0 : ℂ)))).fun_mul hR
      rw [fderiv_apply_coord hD (h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        simp [coreMap_apply, hij]))]
      simp [T, U, hc0, hij, hij.symm, Complex.real_smul]
      field_simp
      rw [← htw]
      ring

end FurtherProofs.DInvariant.Manifold3
