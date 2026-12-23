/-
Charts that straighten a surface exist.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# Surface charts

Around every point of the surface `h = 0` at which the differential of `h` does not vanish there is
a chart which straightens the surface.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isSurfaceChart`: the chart.
-/

open Set Kuperberg
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → ℝ}

/-- **Surface charts exist** around the regular points of a surface. -/
theorem exists_isSurfaceChart (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {p : M} (hp : h p = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) : ∃ χ, IsSurfaceChart o h χ ∧ χ 0 = p := by
  obtain ⟨φ, hφ, hpφ, -, hφh⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero isOpen_univ
    (mem_univ p) hh.contMDiffOn hreg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hpφ)
  let B : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 2)
  let u := OpenPartialHomeomorph.univBall (φ p) r
  let χ : EuclideanSpace ℝ (Fin 3) → M := fun v => φ.symm (u (B v))
  have hu : ∀ v, u v ∈ Metric.ball (φ p) r := fun v => by
    have := u.map_source (x := v) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target (φ p) hr] at this
  have hut : ∀ v, u v = φ p + (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := fun v => by
    simp [u, OpenPartialHomeomorph.univBall, dif_pos hr, OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.unitBallBall, smul_smul, add_comm]
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := fun v => by
    have h0 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B v :=
      B.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ u (B v) :=
      (Manifold.partialDiffeomorphUnivBall (φ p) hr).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (by simp [Manifold.partialDiffeomorphUnivBall])
    exact IsLocalDiffeomorphAt.comp (𝓡 3) M (IsLocalDiffeomorphAt.comp (𝓡 3) _ h0 h1)
      (Manifold.isLocalDiffeomorphAt_chart_symm hφ (hball (hu (B v))))
  have hinj : Function.Injective χ := fun v w hvw => by
    have h1 : u (B v) = u (B w) := φ.symm.injOn (hball (hu _)) (hball (hu _)) hvw
    exact B.injective (u.injOn (by simp [u]) (by simp [u]) h1)
  have hsign : ∀ v, SignType.sign (h (χ v)) = SignType.sign (v 2) := fun v => by
    have h1 : h (χ v) = u (B v) 0 := by
      rw [← hφh _ (φ.map_target (hball (hu _))), φ.right_inv (hball (hu _))]
    have h2 : B v 0 = v 2 := by simp [B]
    have h3 : φ p 0 = 0 := by rw [hφh p hpφ, hp]
    rw [h1, hut, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2, h3, zero_add, sign_mul,
      sign_pos (by positivity), one_mul]
  have h0 : χ 0 = p := by
    simp only [χ, map_zero, hut, smul_zero, add_zero]
    exact φ.left_inv hpφ
  have hpres : ∀ o' : Manifold.Orientation (𝓡 3) M,
      (Manifold.Orientation.euclidean 3).PreservesAt o' χ 0 →
        (Manifold.Orientation.euclidean 3).Preserves o' χ := fun o' h1 v =>
    h1.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
      (fun v _ => hloc v) (mem_univ 0) (mem_univ v)
  rcases Manifold.Orientation.preservesAt_or_neg (.euclidean 3) o
    ((hloc 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h1 | h1
  · exact ⟨χ, ⟨hloc.contMDiff, hinj, hpres o h1, hsign⟩, h0⟩
  · let R := (Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection
    have hR2 : ∀ v, R v 2 = v 2 := fun v => by
      simp [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    refine ⟨χ ∘ R, ⟨hloc.contMDiff.comp R.toContinuousLinearEquiv.contDiff.contMDiff,
      hinj.comp R.injective, fun v => ?_, fun v => ?_⟩, by simp [h0]⟩
    · exact (Manifold.Orientation.preservesAt_neg_left_iff.2 (hpres (-o) h1 (R v))).comp
        (Manifold.Orientation.euclidean_reverses_reflection (EuclideanSpace.single 0 1) (by simp) v)
        (hloc.contMDiff.mdifferentiableAt (by simp))
        (R.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt)
    · rw [Function.comp_apply, hsign, hR2]

end FurtherProofs.KuperbergFramed
