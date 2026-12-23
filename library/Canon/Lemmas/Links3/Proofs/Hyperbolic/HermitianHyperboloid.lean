/-
The Hermitian matrices of determinant one as the upper sheet of the hyperboloid.
-/
import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Lemmas.Hyperbolic.SiteCells.Horoballs

/-!
# Hermitian matrices and the hyperboloid

The positive definite Hermitian `2 × 2` matrices of determinant one, on which the group of a
symmetric system of sites acts, are the upper sheet of the hyperboloid in Minkowski space of
dimension four. The determinant goes to minus the Minkowski form and the group acts by isometries
of hyperbolic space.

* `Published3.Links.HermitianHyperboloid.homeomorph`: the homeomorphism.
* `Published3.Links.HermitianHyperboloid.exists_lorentz`: the group acts through the group of
  isometries of hyperbolic space.
-/

noncomputable section

open Hyperbolic.SiteCells Hyperboloid Matrix

namespace Published3.Links.HermitianHyperboloid

/-- The coordinates of the Hermitian matrix `(α, w; conj w, β)` in Minkowski space. -/
def coordinates : Space ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![(x.1 + x.2.1) / 2, (x.1 - x.2.1) / 2, x.2.2.re, x.2.2.im]
  invFun v := (v 0 + v 1, v 0 - v 1, ⟨v 2, v 3⟩)
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring_nf
  left_inv x := by ext <;> simp <;> ring
  right_inv v := by ext i; fin_cases i <;> simp

/-- The polar form of the determinant is minus twice the Minkowski form. -/
theorem minkowskiForm_coordinates (x y : Space) :
    minkowskiForm (coordinates x) (coordinates y) = -(polar x y / 2) := by
  simp [minkowskiForm, coordinates, Fin.sum_univ_three, polar_apply]
  ring

/-- The positive definite matrices of determinant one are those with coordinates on the upper
sheet. -/
theorem coordinates_mem_upperSheet (x : Space) :
    coordinates x ∈ upperSheet 3 ↔ x ∈ future ∧ quad x = 1 := by
  have h : coordinates x 0 = (x.1 + x.2.1) / 2 := rfl
  change minkowskiForm _ _ = -1 ∧ _ ↔ _
  rw [minkowskiForm_coordinates, polar_self, h]
  constructor
  · rintro ⟨hq, hp⟩
    have hq : quad x = 1 := by linarith
    refine ⟨⟨?_, by rw [hq]; exact one_pos⟩, hq⟩
    have := Complex.normSq_nonneg x.2.2
    rw [quad] at hq
    by_contra! h₀
    nlinarith
  · rintro ⟨hx, hq⟩
    exact ⟨by rw [hq]; ring, half_pos (add_pos hx.1 (snd_pos_of_mem_future hx))⟩

variable {ι G : Type*} [Group G] [MulAction G ι] {S : Sites ι} (ρ : S.Action G)

/-- **The hyperboloid.**  The positive definite Hermitian matrices of determinant one are the
points of the upper sheet of the hyperboloid. -/
def homeomorph : ρ.Point ≃ₜ upperSheet 3 where
  toEquiv := coordinates.toEquiv.subtypeEquiv fun x => (coordinates_mem_upperSheet x).symm
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    exact (LinearMap.continuous_of_finiteDimensional coordinates.toLinearMap).comp
      Sites.Action.Point.continuous_vec
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    exact (LinearMap.continuous_of_finiteDimensional coordinates.symm.toLinearMap).comp
      continuous_subtype_val

/-- **The isometries.**  The group of a symmetric system of sites acts on the upper sheet of the
hyperboloid through the group of isometries of hyperbolic space. -/
theorem exists_lorentz :
    ∃ r : G →* lorentzGroup 3, ∀ (g : G) (x : ρ.Point),
      (homeomorph ρ (g • x) : Fin 4 → ℝ) =
        ((r g : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ (homeomorph ρ x : Fin 4 → ℝ) := by
  let b : Module.Basis (Fin 4) ℝ Space := .ofEquivFun coordinates
  let r : G →* GL (Fin 4) ℝ :=
    (Units.map ((LinearMap.toMatrixAlgEquiv b : Module.End ℝ Space →* _))).comp ρ.rep.toHomUnits
  have hr : ∀ g x, (r g : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ coordinates x = coordinates (ρ.rep g x) :=
    fun g x => LinearMap.toMatrix_mulVec_repr b b (ρ.rep g) x
  refine ⟨r.codRestrict _ fun g => ⟨fun v w => ?_, fun v => ?_⟩, fun g x => (hr g x.vec).symm⟩
  · obtain ⟨x, rfl⟩ := coordinates.surjective v
    obtain ⟨y, rfl⟩ := coordinates.surjective w
    rw [hr, hr, minkowskiForm_coordinates, minkowskiForm_coordinates, ρ.polar_rep]
  · obtain ⟨x, rfl⟩ := coordinates.surjective v
    rw [hr, coordinates_mem_upperSheet, coordinates_mem_upperSheet, ρ.quad_rep]
    refine and_congr_left fun _ => ⟨fun h => ?_, ρ.rep_mem_future g x⟩
    have := ρ.rep_mem_future g⁻¹ _ h
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this

end Published3.Links.HermitianHyperboloid

end
