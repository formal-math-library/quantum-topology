/-
The two-sphere and its image under a Hamiltonian isotopy.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Joined
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Phase
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Poles
import Canon.Lemmas.FurtherNotions.KahlerFloer.FlowImage

/-!
# A pair of two-spheres

A Hamiltonian isotopy with compact support carries the sphere of Hermitian matrices in the fibre
over two points to the bent sphere.  The grading of the sphere is continued along it, and the two
common points then have the Maslov degrees zero and two.

## Main results

* `FurtherNotions.KahlerFloer.exists_spherePair`
-/

open Function Set EmbeddedKahler SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov KhovanovStudies.SymplecticKhovanov SeidelSmith.Transport
open FurtherNotions.AbouzaidSmith.Sphere
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KahlerFloer

/-- The fibre over two points, a complex surface. -/
abbrev sphereFibre : Set (Slice 1) := fibre 1 fun k => (symmetricPoints 1 k : ℂ)

theorem injective_symmetricPoints : Injective fun k => (symmetricPoints 1 k : ℂ) :=
  Complex.ofReal_injective.comp (strictMono_symmetricPoints 1).injective

/-- The sphere is the Lagrangian submanifold of one arc. -/
theorem isNestedMatchingLagrangian_roundSphere :
    IsNestedMatchingLagrangian 1 (symmetricPoints 1) roundSphere := by
  have h : symmetricPoints 1 0 = -1 ∧ symmetricPoints 1 1 = 1 := by simp [symmetricPoints]
  rw [isNestedMatchingLagrangian_one_iff (by norm_num [h]), h.1, h.2]
  norm_num

/-- The motion of the sphere is exact. -/
theorem isExactPath_roundSphere : IsExactPath (2 * 1) (fun _ => sphereFibre) roundSphere motion :=
  have hA := isExactPath_of_isNested isNestedMatchingLagrangian_roundSphere
  isExactPath_motion hA.isCompact hA.isSubmanifold

/-- **The sphere and its image.** -/
theorem exists_spherePair : ∃ (θ₀ : ℝ) (H : ℝ → Slice 1 → ℝ) (Φ : ℝ → Slice 1 → Slice 1)
    (θ : Slice 1 → ℝ → ℝ), IsCompact roundSphere ∧
      IsGradedLagrangian sphereFibre (fibreVolume 1) roundSphere (fun _ => θ₀) ∧
      IsHamiltonianFlow sphereFibre H Φ ∧
      ContinuousOn (uncurry θ) (roundSphere ×ˢ Icc 0 1) ∧ (∀ y ∈ roundSphere, θ y 0 = θ₀) ∧
      (∀ y ∈ roundSphere, ∀ s ∈ Icc (0 : ℝ) 1, HasSquaredPhase (fibreVolume 1 (Φ s y))
        (tangent (Φ s '' roundSphere) (Φ s y)) (Circle.exp (2 * Real.pi * θ y s))) ∧
      Φ 1 '' roundSphere = bentSphere ∧ ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → Φ 1 (pole σ) = pole σ ∧
        ∀ k : ℤ, (k : ℝ) = 1 - σ → HasMaslovDegree sphereFibre (pole σ)
          (tangent roundSphere (pole σ)) θ₀ (tangent bentSphere (pole σ)) (θ (pole σ) 1) k := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨θ₀, hg⟩ := exists_isGrading_realSphere
  replace hg : IsGrading (fibreVolume 1) roundSphere fun _ => θ₀ := hg 2 two_pos
  have hA := isExactPath_of_isNested isNestedMatchingLagrangian_roundSphere
  have hM := isExactPath_roundSphere
  obtain ⟨θ, hθ, h0⟩ := IsExactPath.exists_isGradedPath (isTameFamily_fibreEquation le_rfl)
    (isVolumeFamily_fibreEquation le_rfl) (β := fun _ k => (symmetricPoints 1 k : ℂ))
    (fun _ _ => injective_symmetricPoints) (by simpa only [level_fibreEquation le_rfl] using hM) hg
  simp only [level_fibreEquation le_rfl] at hθ
  obtain ⟨H, Φ, hΦ, hΦM⟩ :=
    (isRegularFibre_fibre le_rfl injective_symmetricPoints).exists_flow_of_isExactPath hM
  have him : ∀ s ∈ Icc (0 : ℝ) 1, Φ s '' roundSphere = motion s '' roundSphere := fun s hs =>
    image_congr (hΦM s hs)
  obtain ⟨k, hk, hkL⟩ := hA.exists_primitive
  refine ⟨θ₀, H, Φ, θ, hA.isCompact, ⟨hA.mapsTo 0 (left_mem_Icc.2 zero_le_one), hA.isSubmanifold,
      fun y hy v hv w hw => hA.symplecticForm_eq_zero hy hv hw,
      ⟨univ, k, isOpen_univ, subset_univ _, hk.contDiffOn, hkL⟩, hg⟩, hΦ, hθ.continuousOn, h0,
    fun y hy s hs => ?_, him 1 h1, fun {σ} hσ => ⟨?_, fun k hk => ?_⟩⟩
  · rw [him s hs, hΦM s hs y hy]
    exact hθ.hasSquaredPhase y hy s hs
  · exact (hΦM 1 h1 _ (pole_mem_roundSphere hσ)).trans (motion_pole hσ 1)
  · have h4 := hasMaslovDegree_pole hσ hθ hk
    rwa [h0 _ (pole_mem_roundSphere hσ)] at h4

end FurtherNotions.KahlerFloer
