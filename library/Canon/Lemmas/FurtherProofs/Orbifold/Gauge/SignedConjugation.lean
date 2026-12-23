/-
Automorphisms of bundles over orbifolds which are conjugations by sections up to a sign.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationMap

/-!
# Conjugations by sections up to a sign

Let unit quaternions be a smooth section of a bundle off a set where they are `1` or `-1`, and there
they may jump.  The conjugations by them are an automorphism of the bundle, and its square is a
gauge transformation.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_sign`: the automorphism.
* `FurtherProofs.Orbifold.QuaternionBundle.mul_self_mem_gaugeGroup`: its square.
-/

open scoped Manifold Quaternion Topology

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {v : X → ℍ[ℝ]} (h1 : ∀ x, ‖v x‖ = 1)
  (h : ∀ x, (∀ᶠ y in 𝓝 x, F.IsSmoothAt v y) ∨ ∀ᶠ y in 𝓝 x, v y = 1 ∨ v y = -1)
include h1 h

/-- **The automorphism** which is the conjugation by the unit quaternions. -/
theorem exists_isBundleMap_of_sign :
    ∃ U b, F.IsBundleMap F (.refl X) U 1 b ∧ ∀ x q, U x q = v x * q * (v x)⁻¹ := by
  choose U hU using fun x => exists_forall_eq_mul_mul_inv (h1 x)
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_conj (F := F) (U := U) fun x => by
    obtain h2 | h2 := h x
    · exact ⟨v, h2.mono fun y hy => ⟨hy, norm_ne_zero_iff.1 (by simp [h1]), hU y⟩⟩
    · refine ⟨1, h2.mono fun y hy => ⟨isSmooth_one.isSmoothAt y, one_ne_zero, fun q => ?_⟩⟩
      obtain h3 | h3 := hy <;> simp [hU, h3]
  exact ⟨U, b, hb, hU⟩

/-- **The square** of the unit quaternions is a gauge transformation. -/
theorem mul_self_mem_gaugeGroup : (fun x => v x * v x) ∈ F.gaugeGroup := by
  refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x => by simp [h1]⟩
  obtain h2 | h2 := h x
  · exact isSmoothAt_mul h2.self_of_nhds h2.self_of_nhds
  · refine (isSmooth_one.isSmoothAt x).congr_of_eventuallyEq (h2.mono fun y hy => ?_)
    obtain h3 | h3 := hy <;> simp [h3]

end FurtherProofs.Orbifold.QuaternionBundle
