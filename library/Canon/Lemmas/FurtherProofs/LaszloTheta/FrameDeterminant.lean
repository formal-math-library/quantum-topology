/-
The determinant of a lattice projected along a subspace.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinants of projected lattices

A subspace `L` has a frame `u` modulo a subspace `Q` of `P`, and the elements of `P` have
coordinates `c` modulo `Q`.  The components `y` of the frame in `P` along a complement of `P` have a
determinant, which is not zero if the complement does not meet `L`.  When the complement is the
kernel of linear conditions the determinant depends on them like the determinant of the conditions
on `L`, divided by that of the conditions on `P`.

## Main definitions

* `LaszloTheta.IsFrame`.

## Main results

* `LaszloTheta.IsFrame.det_ne_zero`.
* `LaszloTheta.IsFrame.det_mul_det`.
-/

open Module

namespace LaszloTheta

variable {k V Z Y O : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommMonoid O] [Module k O]

/-- The determinant of the identity plus a product does not depend on the order of the factors. -/
theorem det_one_add_comp [FiniteDimensional k Z] [FiniteDimensional k Y] (A : Y →ₗ[k] Z)
    (B : Z →ₗ[k] Y) : LinearMap.det (1 + A ∘ₗ B) = LinearMap.det (1 + B ∘ₗ A) := by
  classical
  let b := finBasis k Z
  let b' := finBasis k Y
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b', map_add, map_add,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp b b' b,
    LinearMap.toMatrix_comp b' b b', Matrix.det_one_add_mul_comm]

/-- The map `u` is a frame of `L` modulo `Q`, and `c` gives the coordinates of the elements of `P`
modulo `Q`. -/
structure IsFrame (L P Q : Submodule k V) (u : Z →ₗ[k] V) (c : V →ₗ[k] Z) : Prop where
  mem_iff : ∀ x, x ∈ L ↔ ∃ t, x - u t ∈ Q
  eq_zero : ∀ t, u t ∈ Q → t = 0
  coordinates_eq_zero_iff : ∀ x ∈ P, c x = 0 ↔ x ∈ Q

namespace IsFrame

variable {L P Q : Submodule k V} {u : Z →ₗ[k] V} {c : V →ₗ[k] Z} [FiniteDimensional k Z]

/-- **The determinant of a frame is not zero** if the subspace of the projection does not meet the
lattice. -/
theorem det_ne_zero (hF : IsFrame L P Q u c) {y : Z →ₗ[k] V} (hy : ∀ t, y t ∈ P)
    (h : ∀ t, u t - y t ∈ L → u t = y t) : LinearMap.det (c ∘ₗ y) ≠ 0 := by
  refine mt LinearMap.det_eq_zero_iff_ker_ne_bot.1
    (not_not.2 (LinearMap.ker_eq_bot'.2 fun t ht => ?_))
  have h1 : y t ∈ Q := (hF.coordinates_eq_zero_iff _ (hy t)).1 ht
  refine hF.eq_zero t ?_
  rwa [h t ((hF.mem_iff _).2 ⟨t, ?_⟩)]
  simpa using Q.neg_mem h1

/-- If the determinant is not zero every element of `P` is one of the lattice up to the subspace of
the projection. -/
theorem exists_add_mem (hF : IsFrame L P Q u c) {y : Z →ₗ[k] V} (hy : ∀ t, y t ∈ P)
    (hdet : LinearMap.det (c ∘ₗ y) ≠ 0) :
    ∃ s : V →ₗ[k] Z, (c ∘ₗ y) ∘ₗ s = c ∧ ∀ p ∈ P, p + (u (s p) - y (s p)) ∈ L := by
  obtain ⟨s, hs⟩ := (LinearMap.isUnit_iff_isUnit_det (c ∘ₗ y)).2 hdet.isUnit
  have h1 : (c ∘ₗ y) ∘ₗ (s⁻¹.1 ∘ₗ c) = c := by
    rw [← LinearMap.comp_assoc, ← hs, ← Module.End.mul_eq_comp, s.mul_inv]
    rfl
  refine ⟨s⁻¹.1 ∘ₗ c, h1, fun p hp => (hF.mem_iff _).2 ⟨(s⁻¹.1 ∘ₗ c) p, ?_⟩⟩
  have h2 : p - y ((s⁻¹.1 ∘ₗ c) p) ∈ Q :=
    (hF.coordinates_eq_zero_iff _ (P.sub_mem hp (hy _))).1 <| by
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun h1 p).symm
  convert h2 using 1
  abel

/-- **The determinants for two systems of conditions.** -/
theorem det_mul_det [FiniteDimensional k Y] (hF : IsFrame L P Q u c) {j : O →ₗ[k] V}
    {T₀ T₁ : O →ₗ[k] Y} {o₀ o₁ : Z →ₗ[k] O} (h₀ : T₀ ∘ₗ o₀ = 0) (h₁ : T₁ ∘ₗ o₁ = 0)
    (hy₀ : ∀ t, u t - j (o₀ t) ∈ P) (hy₁ : ∀ t, u t - j (o₁ t) ∈ P)
    (hdet : LinearMap.det (c ∘ₗ (u - j ∘ₗ o₀)) ≠ 0) {G : Y →ₗ[k] O} (hG : T₁ ∘ₗ G = 1)
    (hGP : ∀ y, j (G y) ∈ P) (hP : ∀ o o', j o - j o' ∈ P → T₁ o = T₁ o' → j o = j o')
    {B D : Y →ₗ[k] Y}
    (hB : ∀ o, j o ∈ L → B (T₀ o) = T₁ o) (hD : ∀ o, j o ∈ P → D (T₀ o) = T₁ o) :
    LinearMap.det (c ∘ₗ (u - j ∘ₗ o₁)) * LinearMap.det D =
      LinearMap.det (c ∘ₗ (u - j ∘ₗ o₀)) * LinearMap.det B := by
  have h₀' : ∀ t, T₀ (o₀ t) = 0 := LinearMap.congr_fun h₀
  have h₁' : ∀ t, T₁ (o₁ t) = 0 := LinearMap.congr_fun h₁
  have hG' : ∀ y, T₁ (G y) = y := LinearMap.congr_fun hG
  obtain ⟨s, hs, hsL⟩ := hF.exists_add_mem (y := u - j ∘ₗ o₀) hy₀ hdet
  have h1 : c ∘ₗ (u - j ∘ₗ o₁) = c ∘ₗ (u - j ∘ₗ o₀) ∘ₗ (1 + (s ∘ₗ j ∘ₗ G) ∘ₗ (T₁ ∘ₗ o₀)) := by
    ext t
    have h2 := hP (o₀ t) (o₁ t + G (T₁ (o₀ t))) ?_ ?_
    · have h3 := LinearMap.congr_fun hs (j (G (T₁ (o₀ t))))
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_add,
        Module.End.one_apply, map_sub, h2] at h3 ⊢
      rw [h3]
      abel
    · have h3 := P.sub_mem (P.sub_mem (hy₁ t) (hy₀ t)) (hGP (T₁ (o₀ t)))
      rw [map_add]
      convert h3 using 1
      abel
    · rw [map_add, h₁', hG', zero_add]
  have h2 : 1 + (T₁ ∘ₗ o₀) ∘ₗ (s ∘ₗ j ∘ₗ G) = B ∘ₗ (T₀ ∘ₗ G) := by
    ext y
    have h3 := hB (G y + o₀ (s (j (G y)))) (by
      have h4 := hsL _ (hGP y)
      simpa using h4)
    rw [map_add T₀, map_add T₁, h₀', hG', add_zero] at h3
    exact h3.symm
  have h3 : D ∘ₗ (T₀ ∘ₗ G) = 1 := by
    rw [← hG]
    exact LinearMap.ext fun y => hD _ (hGP y)
  have h4 : LinearMap.det (T₀ ∘ₗ G) * LinearMap.det D = 1 := by
    rw [mul_comm, ← LinearMap.det_comp, h3, map_one]
  rw [h1, ← LinearMap.comp_assoc, LinearMap.det_comp, det_one_add_comp, h2, LinearMap.det_comp,
    mul_assoc, mul_assoc, h4, mul_one]

end IsFrame

end LaszloTheta
