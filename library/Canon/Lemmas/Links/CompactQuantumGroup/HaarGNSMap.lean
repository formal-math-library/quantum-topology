import Canon.Lemmas.Links.CompactQuantumGroup.FiniteGroup
import Canon.Published.CompactQuantumGroup.HaarGNSMap

/-!
# GNS maps of the Haar state

The GNS maps `Λ` of the Haar state `h` are the bounded linear maps with dense range for which the
inner product of `Λ a` and `Λ b` is `h (a* b)`.

## Main results

* `Published.CompactQuantumGroup.isHaarGNSMap_iff`: this description.
* `Published.CompactQuantumGroup.IsHaarGNSMap.clm_ext`: the image of `Λ` determines a continuous
  linear map.
* `Published.CompactQuantumGroup.isHaarGNSMap_toL2`: the case of a finite group.
-/

open scoped InnerProductSpace
open FinitePoints Published.Links.GNSMap

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : A →ₗ[ℂ] ℂ} {Λ : A →L[ℂ] H}

/-- The GNS maps of the Haar state are the bounded linear maps with dense range for which the inner
product of `Λ a` and `Λ b` is `h (a* b)`. -/
theorem isHaarGNSMap_iff : IsHaarGNSMap Δ h Λ ↔ CompactMatrixQuantumGroup.IsHaarState Δ h ∧
    (∀ a b, ⟪Λ a, Λ b⟫_ℂ = h (star a * b)) ∧ DenseRange Λ := by
  refine and_congr_right fun hh => ⟨?_, fun ⟨hin, hd⟩ => ?_⟩
  · rintro ⟨π, Ω, hπ, hΛ⟩
    refine ⟨fun a b => ?_, (funext hΛ : ⇑Λ = fun a => π a Ω) ▸ hπ.denseRange⟩
    rw [hΛ, hΛ, ← hπ.inner_apply, map_mul, StarHomClass.map_star π, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  · obtain ⟨π, hπ, hΛ⟩ := exists_isGNSTriple hh.1 hin hd
    exact ⟨π, Λ 1, hπ, hΛ⟩

namespace IsHaarGNSMap

variable (hΛ : IsHaarGNSMap Δ h Λ)
include hΛ

/-- The inner product of two images is `h (a* b)`. -/
theorem inner_apply (a b : A) : ⟪Λ a, Λ b⟫_ℂ = h (star a * b) := (isHaarGNSMap_iff.1 hΛ).2.1 a b

/-- The GNS map has dense range. -/
theorem denseRange : DenseRange Λ := (isHaarGNSMap_iff.1 hΛ).2.2

/-- Continuous linear maps that agree on the image of the GNS map are equal. -/
theorem clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : H →L[ℂ] E}
    (hST : ∀ a, S (Λ a) = T (Λ a)) : S = T :=
  DFunLike.ext' (hΛ.denseRange.equalizer S.continuous T.continuous (funext hST))

/-- The vector `Λ 1` is a unit vector. -/
theorem norm_map_one : ‖Λ 1‖ = 1 := by
  have h1 := hΛ.inner_apply 1 1
  rw [star_one, mul_one, hΛ.1.1.apply_one, inner_self_eq_norm_sq_to_K] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h1))

end IsHaarGNSMap

/-- The square summable functions are the space of the Haar state of a finite group. -/
theorem isHaarGNSMap_toL2 {G : Type} [Group G] [Fintype G] [DecidableEq G] :
    IsHaarGNSMap (comul fun x y : G => x * y) (average G).toLinearMap (toL2 G) := by
  obtain ⟨g, -, hg⟩ := exists_toL2_inverse G
  exact isHaarGNSMap_iff.2 ⟨Links.FiniteGroup.isHaarState_average, inner_toL2,
    Function.Surjective.denseRange fun v => ⟨g v, hg v⟩⟩

end Published.CompactQuantumGroup
