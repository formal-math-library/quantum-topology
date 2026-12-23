/-
Two framings of a three-manifold differ up to homotopy by a map to the rotations.
-/
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotorLift

/-!
# Framings and rotations

A map to the matrices of positive determinant is joined to a map to the rotations by the process of
Gram and Schmidt.  So the change between two framings of a three-manifold may be taken to be a
rotation at every point, if one of them is replaced by a homotopic one.

## Main results

* `FurtherProofs.KuperbergFramed.exists_rotation_segment`: the map to the rotations.
* `FurtherProofs.KuperbergFramed.exists_framingHomotopic_rotor`: two framings.
-/

open Manifold Manifold3.KKT Manifold.ClosedBall InnerProductSpace
open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.KuperbergFramed

/-- The determinant of an endomorphism is that of its columns. -/
theorem det_eq_basis_det (T : EndThree) :
    T.det = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun i => T (EuclideanSpace.single i 1) := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_comp (T : VecThree →ₗ[ℝ] VecThree)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [Module.Basis.det_self, mul_one] at h
  rw [ContinuousLinearMap.det, ← h]
  congr 1
  ext i
  simp

/-- A positive map to the endomorphisms is joined to a map to the rotations, with the same direction
of the first column. -/
theorem exists_rotation_segment {X : Type*} [TopologicalSpace X] {A : X → EndThree}
    (hA : Continuous A) (hdet : ∀ x, 0 < (A x).det) :
    ∃ R : X → EndThree, Continuous R ∧
      (∀ x, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R x = rotor q) ∧
      (∀ x, ∃ c : ℝ, 0 < c ∧
        R x (EuclideanSpace.single 0 1) = c • A x (EuclideanSpace.single 0 1)) ∧
      (∀ x, A x = 1 → R x = 1) ∧
      ∀ (t : unitInterval) x, 0 < ((1 - (t : ℝ)) • A x + (t : ℝ) • R x).det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb (i) : b i = EuclideanSpace.single i 1 := by simp [b]
  let w : X → PositiveFrames 3 := fun x =>
    ⟨fun i => A x (EuclideanSpace.single i 1), (hdet x).trans_eq (det_eq_basis_det _)⟩
  have hw : Continuous w := Continuous.subtype_mk (by fun_prop) _
  let u : X → Fin 3 → VecThree := fun x => PositiveFrames.orthonormalize 3 (w x)
  have hu : Continuous u :=
    continuous_subtype_val.comp ((PositiveFrames.orthonormalize 3).continuous.comp hw)
  have hR (x) (i) : b.constrL (u x) (EuclideanSpace.single i 1) = u x i := by
    rw [← hb, Module.Basis.constrL_basis]
  refine ⟨fun x => b.constrL (u x), continuous_clm_apply.2 fun v => ?_, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun t x => ?_⟩
  · simp only [Module.Basis.constrL_apply]
    fun_prop
  · obtain ⟨q, hq, h⟩ := exists_rotor_of_orthonormal
      (PositiveFrames.orthonormal_orthonormalize (w x)) (PositiveFrames.orthonormalize 3 (w x)).2
    refine ⟨q, hq, ContinuousLinearMap.coe_injective (b.ext fun i => ?_)⟩
    rw [hb]
    exact (hR x i).trans (h i).symm
  · have h0 : A x (EuclideanSpace.single 0 1) ≠ 0 := fun h => by
      have := (bijective_of_det_pos (hdet x)).1 (h.trans (map_zero _).symm)
      simp at this
    refine ⟨‖A x (EuclideanSpace.single 0 1)‖⁻¹, by positivity, (hR x 0).trans ?_⟩
    have h1 : gramSchmidt ℝ (w x : Fin 3 → VecThree) 0 = A x (EuclideanSpace.single 0 1) :=
      gramSchmidt_bot ℝ _
    exact (gramSchmidtNormed_eq_inv_norm_smul _ _).trans (by rw [h1])
  · have h0 : (w x : Fin 3 → VecThree) = EuclideanSpace.basisFun (Fin 3) ℝ := funext fun i => by
      simp [w, hx]
    have h1 : PositiveFrames.orthonormalize 3 (w x) = w x := PositiveFrames.orthonormalize_eq_self
      (h0 ▸ (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal)
    refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
    rw [hb]
    refine (hR x i).trans ?_
    change (PositiveFrames.orthonormalize 3 (w x) : Fin 3 → VecThree) i = _
    rw [h1]
    exact congrArg (· (EuclideanSpace.single i 1)) hx
  · rw [det_eq_basis_det]
    refine (PositiveFrames.lineMap_gramSchmidtNormed_mem (w x).2 t.2.1 t.2.2).trans_eq ?_
    congr 1
    ext1 i
    exact congrArg (_ + (t : ℝ) • ·) (hR x i).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The change between two framings is continuous. -/
theorem continuous_frameRatio_of_isFraming (hF : IsFraming o F) (hF' : IsFraming o F') :
    Continuous (frameRatio F F') :=
  (continuous_frameRatio (X := Unit) (G := fun _ => F') (hF'.1.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) hF).comp
    (Continuous.prodMk_right ())

/-- **Two framings differ up to homotopy by a rotation at every point.** -/
theorem exists_framingHomotopic_rotor (hF : IsFraming o F) (hF' : IsFraming o F') :
    ∃ R : M → EndThree, Continuous R ∧
      (∀ x, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R x = rotor q) ∧
      FramingHomotopic o F' (frameMul F R) := by
  have hc := continuous_frameRatio_of_isFraming hF hF'
  obtain ⟨R, hR, hR1, -, -, hseg⟩ := exists_rotation_segment hc
    fun x => det_frameRatio_pos (hF.2 x) (hF'.2 x)
  have h := framingHomotopic_frameMul_segment hF hc hR hseg
  rw [frameMul_frameRatio] at h
  exact ⟨R, hR, hR1, h⟩

end FurtherProofs.KuperbergFramed
