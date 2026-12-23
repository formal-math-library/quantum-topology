import Canon.Lemmas.EulerStructure.ZeroSurgeryCharge
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.ZeroSurgery

/-!
# Surgeries on the unknot

On every rational surgery along the great circle the structures `e_1` and `e_{-1}` of the exterior
are glued to the distinguished structure of the new solid torus.

## Main results

* `FurtherTheorems.SurgeryNumber.exists_isGluedField_greatCircle`
* `FurtherTheorems.SurgeryNumber.exists_isGluedField_conj_eq`: on `S¹ × S²` the structure glued from
  `e_1` is its own conjugate.
-/

open Knot.SphereTube Manifold3 Manifold3.IsChargeStructure Manifold3.UnknotCharge Set
open SmoothEulerStructure
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.SurgeryNumber

/-- **Surgeries on the unknot.**  The structure `e_k` of the exterior of the great circle, `k = ±1`,
is glued to the distinguished structure of the new solid torus. -/
theorem exists_isGluedField_greatCircle {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n p r : ℤ}
    {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hr : r ≠ 0)
    (hψ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube n) (fun _ => p) (fun _ => r) o ψ)
    {k : ℤ} (hk : k = 1 ∨ k = -1) :
    ∃ (C : Knot.Link (𝓡 3) M 1) (V : Knot.Tube C) (x y : ℤ)
      (u : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
      (u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x) (_ : IsRelativeVectorField (𝓡 3) G),
      r * x - p * y = 1 ∧ (∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
        ψ (tube n 0 (y * t - r * θ, Complex.exp (a + (x * t - p * θ) * Complex.I)))) ∧
      IsChargeField (tube n) (fun _ => k) u ∧
      (∀ y ∈ (tube n).exterior, u₀ (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (u y)) ∧
      IsDistinguishedField V 0 u₁ ∧ IsGluedField V u₀ u₁ G := by
  have := hψ.1
  obtain ⟨C, V, x, y, hd, hV⟩ := exists_fillingTube hψ
  have hrange : range (fun y : greatCircle.complement => ψ y) = (C.complement : Set M) := by
    ext z
    rw [SetLike.mem_coe, Knot.Link.mem_complement, ← not_iff_not]
    have h := notMem_image_iff_fillingTube hψ hd hV (z := z)
    rw [image_eq_range] at h
    refine h.trans ?_
    simp [V.core, Fin.forall_fin_one]
  obtain ⟨v, hv, u₀, u₁, G, hG, -, hu₀, hdist, hglued, -⟩ :=
    exists_isGluedField_filling hψ hd hr hV hrange (k := k)
      (by rcases hk with rfl | rfl <;> norm_num)
  exact ⟨C, V, x, y, _, u₀, u₁, G, hG, hd, hV, isChargeField_zeroExterior_sign k hk, hu₀, hdist 0,
    hglued⟩

/-- On some surgery `S¹ × S²` the structure glued from `e_1` is its own conjugate. -/
theorem exists_isGluedField_conj_eq :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace.MetrizableSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M) (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (C : Knot.Link (𝓡 3) M 1) (V : Knot.Tube C) (x y : ℤ)
      (u : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
      (u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G),
      IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) (fun _ => 0) (fun _ => 1) o ψ ∧
      1 * x - 0 * y = 1 ∧ (∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
        ψ (tube 0 0 (y * t - (1 : ℤ) * θ,
          Complex.exp (a + (x * t - (0 : ℤ) * θ) * Complex.I)))) ∧
      IsChargeField (tube 0) (fun _ => 1) u ∧
      (∀ y ∈ (tube 0).exterior, u₀ (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (u y)) ∧
      IsDistinguishedField V 0 u₁ ∧ IsGluedField V u₀ u₁ G ∧
      (SmoothEulerStructure.mk G hG).conj = SmoothEulerStructure.mk G hG := by
  obtain ⟨M, i₁, i₂, i₃, o, hM⟩ := exists_isOrientedDehnSurgery_sphere (tube 0)
    (fun i => preserves_sphereOrientation 0 i) (p := fun _ => 0) (q := fun _ => 1)
    fun _ => isCoprime_one_right
  obtain ⟨ψ, hψ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ o).1 hM
  have i₄ := hψ.compactSpace_and_metrizableSpace.2
  obtain ⟨C, V, x, y, u, u₀, u₁, G, hG, hd, hV, hu, hu₀, hu₁, hgl⟩ :=
    exists_isGluedField_greatCircle one_ne_zero hψ (Or.inl rfl)
  obtain ⟨D, hinj, hconj, hD⟩ := exists_degree_greatCircle_zero hψ
  obtain ⟨l, W, s, w, hs, hw, hl, hW⟩ := exists_knot_of_isDistinguishedField hu₁
  
  
  have h := hD 1 (tube 0) 0 x y 1 (-1) C l V W s w u u₀ u₁ G hG (by simpa using hψ)
    (by simpa using hd) (by simpa using hV) hu hu₀ hs hw hl hW hgl
  exact ⟨M, i₁, i₄, i₂, i₃, o, ψ, C, V, x, y, u, u₀, u₁, G, hG, hψ, hd, hV, hu, hu₀, hu₁, hgl,
    hinj (by rw [hconj]; omega)⟩

end FurtherTheorems.SurgeryNumber
