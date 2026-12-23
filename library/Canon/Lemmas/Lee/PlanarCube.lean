import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.Lee.AlternatingStates

/-!
# Lee's differential on the enhanced states of a planar diagram

For a planar diagram `D`, a rational matrix on the enhanced states of `D` whose entries are the
numbers `KhovanovB.cubeIncidence m Δ D` for the structure constants of Lee's algebra
(`x * x = 1`, `Δ 1 = 1 ⊗ x + x ⊗ 1`, `Δ x = x ⊗ x + 1 ⊗ 1`) squares to zero, and the homology
`ker / im` of the endomorphism `v ↦ v ᵥ* L` has dimension `2 ^ numComponentsB`.
-/

namespace KhovanovB

open Diagram

variable {D : PD}

/-- **Lee's differential of a planar diagram squares to zero.** -/
theorem lee_mul_self_of_isPlanar (h : D.IsPlanar) (m Δ : Bool → Bool → Bool → ℤ)
    (hm : ∀ a b c, m a b c = if c = xor a b then 1 else 0)
    (hΔ : ∀ a b c, Δ a b c = if xor b c = !a then 1 else 0)
    (L : Matrix (EnhancedState D) (EnhancedState D) ℚ)
    (hL : ∀ x y, L x y = (cubeIncidence m Δ D x y : ℚ)) : L * L = 0 := by
  classical
  let L₀ : Matrix (Σ s : D.State, D.Circle s → Bool) (Σ s : D.State, D.Circle s → Bool) ℚ :=
    Matrix.of fun x y => (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) m Δ x y : ℚ)
  have h0 : L₀ * L₀ = 0 := h.lee_mul_self m Δ hm hΔ L₀ (fun _ _ => rfl)
  ext x z
  have h1 : (L₀ * L₀) (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D z) = 0 := by
    rw [h0]
    rfl
  rw [Matrix.mul_apply, ← Equiv.sum_comp (EnhancedState.equivSigma D)] at h1
  rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hL, hL, cubeIncidence_eq_of_isPlanar h, cubeIncidence_eq_of_isPlanar h]
  rfl

/-- **Lee's theorem for the cube of a planar diagram.** The homology of Lee's differential on the
rational functions on the enhanced states of a planar diagram has dimension
`2 ^ numComponentsB`. -/
theorem finrank_lee_homology_of_isPlanar (h : D.IsPlanar) (m Δ : Bool → Bool → Bool → ℤ)
    (hm : ∀ a b c, m a b c = if c = xor a b then 1 else 0)
    (hΔ : ∀ a b c, Δ a b c = if xor b c = !a then 1 else 0)
    (L : Matrix (EnhancedState D) (EnhancedState D) ℚ)
    (hL : ∀ x y, L x y = (cubeIncidence m Δ D x y : ℚ)) :
    Module.finrank ℚ (LinearMap.ker L.vecMulLinear ⧸
      (LinearMap.range L.vecMulLinear).submoduleOf (LinearMap.ker L.vecMulLinear)) =
      2 ^ D.numComponentsB := by
  classical
  let L₀ : Matrix (Σ s : D.State, D.Circle s → Bool) (Σ s : D.State, D.Circle s → Bool) ℚ :=
    Matrix.of fun x y => (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) m Δ x y : ℚ)
  rw [← h.finrank_lee_homology m Δ hm hΔ L₀ (fun _ _ => rfl)]
  refine (homologyCongrSigma L L₀ fun x y => ?_).finrank_eq
  rw [hL, cubeIncidence_eq_of_isPlanar h]
  rfl

end KhovanovB
