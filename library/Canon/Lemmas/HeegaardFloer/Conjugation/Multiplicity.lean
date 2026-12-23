/-
The multiplicities of a conjugate Whitney disk.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Disk
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant

/-!
# Multiplicities under conjugation

A disk and its conjugate by an antiholomorphic homeomorphism `h` have the same intersection
numbers with the divisors of `w` and of `h w`: the reflection of the disk and the map of the
surfaces both reverse orientation.

## Main results

* `HeegaardFloer.Conjugation.hasMultiplicity_conjDisk`: the multiplicity at the image point.
-/

open Set Topology SymmetricProductSpace Metric
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

/-- An antilinear endomorphism of the plane has determinant minus the square of the absolute
value of its value at `1`. -/
theorem det_eq_neg_normSq {f : ℂ →ₗ[ℝ] ℂ} (hf : ∀ v, f v = conj v * f 1) :
    LinearMap.det f = -Complex.normSq (f 1) := by
  have hI : f Complex.I = -(Complex.I * f 1) := by
    rw [hf Complex.I, Complex.conj_I, neg_mul]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, hI,
    Complex.normSq_apply]
  ring

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d : ℕ} {h : S ≃ₜ S'}

/-- A transverse crossing of the divisor of a point gives, with the same sign, one of the
divisor of its image by the conjugate disk. -/
theorem isTransverseCrossing_conjDisk (hh : IsAntiBiholomorphic h) {w : S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {z₀ : ℂ} {ε : ℤ}
    (hu : IsTransverseCrossing SymmetricProductSpace.mk w u z₀ ε) :
    IsTransverseCrossing SymmetricProductSpace.mk (h w)
      (conjDisk (symMap h d) u) (-conj z₀) ε := by
  obtain ⟨huniq, r, L, hr, hrc, hev, hd, hε, hsign⟩ := hu
  have hback : -conj (-conj z₀) = z₀ := by simp
  have hcont : ContinuousAt (fun z : ℂ => -conj z) (-conj z₀) := by fun_prop
  refine ⟨fun p' hp' => ?_, fun z => h (r (-conj z)),
    ((surfaceDeriv h w).comp L).comp (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)), ?_, ?_, ?_, ?_, hε, ?_⟩
  · have hp : mk (h.symm ∘ p') = diskExtension u z₀ := by
      have h1 : symHomeomorph h d (mk (h.symm ∘ p')) = symHomeomorph h d (diskExtension u z₀) := by
        rw [symHomeomorph_mk, show (h : S → S') ∘ h.symm ∘ p' = p' from
          funext fun j => h.apply_symm_apply _, hp', diskExtension_conjDisk, hback]
        rfl
      exact (symHomeomorph h d).injective h1
    exact (existsUnique_congr fun k => by simp [h.symm_apply_eq]).1 (huniq _ hp)
  · simp [hr]
  · exact h.continuous.continuousAt.comp (hrc.comp_of_eq hcont hback)
  · have hev' : ∀ᶠ z in 𝓝 (-conj z₀), ∃ p, mk p = diskExtension u (-conj z) ∧
        ∃ k, p k = r (-conj z) :=
      Filter.Tendsto.eventually (f := fun z : ℂ => -conj z)
        (hcont.tendsto.mono_right (le_of_eq (congrArg 𝓝 hback))) hev
    filter_upwards [hev'] with z hz
    obtain ⟨p, hp, k, hk⟩ := hz
    refine ⟨h ∘ p, ?_, k, congrArg h hk⟩
    rw [diskExtension_conjDisk, ← hp]
    exact (symHomeomorph_mk h p).symm
  · have h1 : HasFDerivWithinAt (chartAt ℂ (h w) ∘ h ∘ (chartAt ℂ w).symm) (surfaceDeriv h w)
        (Set.range 𝓘(ℝ, ℂ)) (chartAt ℂ w w) :=
      ((hh.apply.1 w).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [ModelWithCorners.Boundaryless.range_eq_univ] at h1
    have h2 : HasFDerivAt (fun z : ℂ => -conj z) (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)) (-conj z₀) :=
      (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)).hasFDerivAt
    have h4 : HasFDerivAt (fun z => chartAt ℂ w (r z)) L (-conj (-conj z₀)) := by
      rw [hback]
      exact hd
    have h3 : HasFDerivAt (chartAt ℂ (h w) ∘ h ∘ (chartAt ℂ w).symm) (surfaceDeriv h w)
        (chartAt ℂ w (r (-conj (-conj z₀)))) := by
      rw [hback, hr]
      exact hasFDerivWithinAt_univ.1 h1
    refine ((h3.comp (f := fun z => chartAt ℂ w (r z)) _ h4).comp
      (f := fun z : ℂ => -conj z) _ h2).congr_of_eventuallyEq ?_
    have hsrc : (fun z : ℂ => r (-conj z)) ⁻¹' (chartAt ℂ w).source ∈ 𝓝 (-conj z₀) :=
      (hrc.comp_of_eq hcont hback).preimage_mem_nhds
        ((chartAt ℂ w).open_source.mem_nhds (by simp [hr]))
    filter_upwards [hsrc] with z hz
    simp [(chartAt ℂ w).left_inv hz]
  · have hne : surfaceDeriv h w 1 ≠ 0 := fun h0 =>
      one_ne_zero (α := ℂ) (hh.injective_mfderiv w (h0.trans (map_zero _).symm))
    have hdet : (((surfaceDeriv h w).comp L).comp (-(Complex.conjCLE : ℂ →L[ℝ] ℂ))).det =
        Complex.normSq (surfaceDeriv h w 1) * L.det := by
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp]
      rw [det_eq_neg_normSq (f := (surfaceDeriv h w : ℂ →ₗ[ℝ] ℂ))
          (mfderiv_apply_eq hh.apply w),
        det_eq_neg_normSq
          (f := ((-(Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
          (fun v => by simp)]
      simp
    rw [hdet, mul_left_comm]
    exact mul_pos (Complex.normSq_pos.2 hne) hsign

/-- **The multiplicity of the conjugate disk at the image point is that of the disk.** -/
theorem hasMultiplicity_conjDisk (hh : IsAntiBiholomorphic h) {w : S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ}
    (hn : HasMultiplicity SymmetricProductSpace.mk w u n) :
    HasMultiplicity SymmetricProductSpace.mk (h w)
      (conjDisk (symMap h d) u) n := by
  classical
  obtain ⟨Z, ε, hZ, hcross, rfl⟩ := hn
  have hinj : Function.Injective fun z : ℂ => -conj z := fun a b hab => by
    simpa using congrArg (fun z : ℂ => -conj z) hab
  refine ⟨Z.image fun z => -conj z, fun z => ε (-conj z), fun z hz => ?_, fun z hz => ?_, ?_⟩
  · have hiff : (∃ p, mk p = diskExtension (conjDisk (symMap h d) u) z ∧
        ∃ k, p k = h w) ↔ ∃ p, mk p = diskExtension u (-conj z) ∧ ∃ k, p k = w := by
      rw [diskExtension_conjDisk]
      constructor
      · rintro ⟨p, hp, k, hk⟩
        refine ⟨h.symm ∘ p, (symHomeomorph h d).injective ?_, k, by simp [hk]⟩
        rw [symHomeomorph_mk, show (h : S → S') ∘ h.symm ∘ p = p from
          funext fun j => h.apply_symm_apply _, hp]
        rfl
      · rintro ⟨p, hp, k, rfl⟩
        exact ⟨h ∘ p, by rw [← hp]; exact (symHomeomorph_mk h p).symm, k, rfl⟩
    rw [hiff, hZ _ (by simpa using hz), Finset.mem_image]
    exact ⟨fun h1 => ⟨_, h1, by simp⟩, fun ⟨z', h1, h2⟩ => by rw [← h2]; simpa using h1⟩
  · obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
    refine ⟨by simpa using (hcross z' hz').1, ?_⟩
    have h1 := isTransverseCrossing_conjDisk hh (hcross z' hz').2
    simpa using h1
  · rw [Finset.sum_image fun a _ b _ hab => hinj hab]
    simp

end Conjugation
end HeegaardFloer
