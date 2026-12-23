import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Manifold.FrameBundle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotations of the circle

The velocities of the rotation of the unit circle are positively oriented frames that depend
continuously on the point.
-/

open Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace Published2.CircleRotation

/-- The counterclockwise quarter turn of the plane. -/
def quarterTurn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := !₂[-x 1, x 0]
      map_add' x y := by ext i; fin_cases i <;> simp; ring
      map_smul' c x := by ext i; fin_cases i <;> simp }

/-- The coordinates of a point of the unit circle. -/
theorem sq_add_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq] at h
  simpa [Fin.sum_univ_two] using h

/-- The turned point lies on the unit circle. -/
theorem turn_mem (t : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Real.cos t • (x : EuclideanSpace ℝ (Fin 2)) + Real.sin t • quarterTurn x ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, quarterTurn]
  linear_combination (x.1 0 ^ 2 + x.1 1 ^ 2) * Real.sin_sq_add_cos_sq t + sq_add_sq x

/-- The point `x` of the unit circle, turned counterclockwise by the angle `t`. -/
def turn (t : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨Real.cos t • x + Real.sin t • quarterTurn x, turn_mem t x⟩

/-- The turned point depends smoothly on the angle and on the point. -/
theorem contMDiff_turn :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => turn p.1 p.2 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => (p.2 : EuclideanSpace ℝ (Fin 2)) :=
    (contMDiff_coe_sphere (n := 1)).comp contMDiff_snd
  have h2 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => f p.1 :=
    hf.contMDiff.comp contMDiff_fst
  exact ContMDiff.codRestrict_sphere (n := 1) (((h2 Real.contDiff_cos).smul h1).add
    ((h2 Real.contDiff_sin).smul (quarterTurn.contMDiff.comp h1))) fun p => turn_mem p.1 p.2

/-- The velocity at the point `x` when the circle turns counterclockwise with the speed `c`. -/
def velocity (c : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  tangentMap 𝓘(ℝ) (𝓡 1) (fun t => turn t x) ⟨0, c⟩

/-- The velocity depends continuously on the point. -/
theorem continuous_velocity (c : ℝ) : Continuous (velocity c) := by
  have h1 := contMDiff_turn.continuous_tangentMap (by simp)
  have h2 := (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ)) (M := ℝ) (I' := 𝓡 1)
    (M' := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).continuous
  have h3 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((⟨0, c⟩ : TangentBundle 𝓘(ℝ) ℝ),
        (⟨x, 0⟩ : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
    continuous_const.prodMk (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (𝓡 1) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Type) (n := ∞) (IB := 𝓡 1)
      (F := EuclideanSpace ℝ (Fin 1))).continuous
  refine ((h1.comp h2).comp h3).congr fun x => ?_
  simp only [Function.comp_apply, tangentMap, velocity]
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  refine (mfderiv_prod_eq_add_apply (contMDiff_turn.mdifferentiableAt (by simp))).trans ?_
  exact add_eq_left.2 (map_zero _)

/-- In the plane the velocity is a multiple of the position vector, turned by a right angle. -/
theorem exists_velocity_eq (c : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ v : TangentSpace (𝓡 1) x, velocity c x = ⟨x, v⟩ ∧
      mvfderiv (𝓡 1) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) x v =
        c • quarterTurn x := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  have h0 : turn 0 x = x := Subtype.ext (by simp [turn])
  have h1 : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (fun t => turn t x) 0 :=
    (contMDiff_turn.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have h2 : HasDerivAt (fun t => Real.cos t • (x : EuclideanSpace ℝ (Fin 2)) +
      Real.sin t • quarterTurn x) (quarterTurn x) 0 := by
    simpa using ((Real.hasDerivAt_cos 0).smul_const x.1).fun_add
      ((Real.hasDerivAt_sin 0).smul_const (quarterTurn x))
  have h3 : mvfderiv (𝓡 1) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) (turn 0 x)
      (velocity c x).2 = c • quarterTurn x := by
    refine (DFunLike.congr_fun (Manifold.mvfderiv_comp_mfderiv
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)) h1) c).symm.trans ?_
    simp only [mvfderiv, mfderiv_eq_fderiv]
    exact (fderiv_eq_smul_deriv c).trans (congrArg (c • ·) h2.deriv)
  have h4 : velocity c x = ⟨turn 0 x, (velocity c x).2⟩ := rfl
  generalize (velocity c x).2 = v at h3 h4
  change TangentSpace (𝓡 1) (turn 0 x) at v
  generalize turn 0 x = y at *
  subst h0
  exact ⟨v, h4, h3⟩

/-- The velocity is a positively oriented frame. -/
theorem isOrientedFrame_velocity {c : ℝ} (hc : 0 < c)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Manifold.IsOrientedFrame (Manifold.sphereOrientation 1) (x, fun _ => velocity c x) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  obtain ⟨v, h0, h1⟩ := exists_velocity_eq c x
  have hne : c • quarterTurn x ≠ 0 := fun h => by
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simp [quarterTurn, hc.ne'] at h2 h3
    simpa [h2, h3] using sq_add_sq x
  obtain ⟨b, hb⟩ := Manifold.exists_basis_tangentSpace_sphere 1 x (fun _ => c • quarterTurn x)
    (linearIndependent_unique_iff.2 hne) fun _ => by
      simp [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn]
      ring
  refine ⟨b, (Manifold.basis_orientation_eq_sphereOrientation_iff 1 x b).2 ?_, fun i => ?_⟩
  · simp only [hb]
    simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, quarterTurn]
    nlinarith [sq_add_sq x]
  · rw [h0, injective_mvfderiv_subtypeVal_sphere x (h1.trans (hb (Fin.cast (by simp) i)).symm)]
    rfl

end Published2.CircleRotation
