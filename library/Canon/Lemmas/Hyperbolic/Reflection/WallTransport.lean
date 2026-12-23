/-
Oriented planes moved by isometries.
-/
import Canon.Lemmas.Hyperbolic.Reflection.LinearCoordinates
import Canon.Lemmas.Hyperbolic.Reflection.TileBoundary
import Canon.Lemmas.Hyperbolic.Reflection.TileLocallyFinite

/-!
# Planes moved by isometries

The Lorentz transformation of an isometry carries the vector of an oriented plane to that of
another, whose function at the moved points is the function of the first.  So the reflections are
conjugate, the caps correspond on the sphere and the products of moved planes are the old ones.
An isometry preserving the orientation has a square root, so its Lorentz transformation has
positive determinant.

## Main results

* `Hyperbolic.Wall.exists_value_apply_eq`: the moved plane.
* `Hyperbolic.Wall.normalVector_eq_lorentzMap`: its vector.
* `Hyperbolic.Wall.inner_eq_of_value_apply_eq`, `Hyperbolic.Wall.cap_eq_image_of_value_apply_eq`,
  `Hyperbolic.Wall.closure_cap_eq_image`: products and caps.
* `Hyperbolic.det_lorentzMap_pos`: the determinant.
-/

open Set Topology Matrix
open scoped OnePoint MatrixGroups

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

namespace Wall

variable {u u' v v' : Wall} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- A vector of Lorentz square one is the vector of a plane. -/
theorem exists_normalVector_eq {x : Fin 4 → ℝ} (h : lorentz x x = 1) :
    ∃ u : Wall, u.normalVector = x := by
  refine ⟨⟨x 3 - x 0, ⟨x 1, x 2⟩, -x 0 - x 3, ?_⟩, ?_⟩
  · rw [lorentz_apply] at h
    rw [Complex.normSq_mk]
    linear_combination h
  · funext i
    fin_cases i <;> simp [normalVector] <;> ring

/-- **The moved plane.** -/
theorem exists_value_apply_eq (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : Wall) :
    ∃ v : Wall, ∀ p, v.value (g p) = u.value p := by
  obtain ⟨v, hv⟩ := exists_normalVector_eq (x := lorentzMap g u.normalVector)
    (by rw [lorentz_lorentzMap, lorentz_normalVector_self])
  exact ⟨v, fun p => by rw [value_eq_lorentz, hv, ← lorentzMap_toHyperboloid, lorentz_lorentzMap,
    ← value_eq_lorentz]⟩

/-- The vector of the moved plane is the image of the vector of the plane. -/
theorem normalVector_eq_lorentzMap (h : ∀ p, v.value (g p) = u.value p) :
    v.normalVector = lorentzMap g u.normalVector := by
  obtain ⟨a, -, ha⟩ :=
    exists_linearIndependent_toHyperboloid isOpen_univ ⟨basePoint, Set.mem_univ _⟩
  refine sub_eq_zero.1 (eq_zero_of_lorentz_eq_zero ha fun j => ?_)
  obtain ⟨p, hp⟩ := g.surjective (a j)
  rw [map_sub, LinearMap.sub_apply, ← hp]
  have := h p
  rw [value_eq_lorentz, value_eq_lorentz] at this
  rw [show lorentz (lorentzMap g u.normalVector) (toHyperboloid (g p)) =
    lorentz u.normalVector (toHyperboloid p) by
      rw [← lorentzMap_toHyperboloid, lorentz_lorentzMap]]
  linarith

/-- Moved planes have the products of the planes. -/
theorem inner_eq_of_value_apply_eq (h : ∀ p, u'.value (g p) = u.value p)
    (h' : ∀ p, v'.value (g p) = v.value p) : u'.inner v' = u.inner v := by
  rw [inner_eq_lorentz, inner_eq_lorentz, normalVector_eq_lorentzMap h,
    normalVector_eq_lorentzMap h', lorentz_lorentzMap]

/-- The cap of the moved plane is the image of the cap. -/
theorem cap_eq_image_of_value_apply_eq (h : ∀ p, v.value (g p) = u.value p) :
    v.cap = sphereMap g '' u.cap := by
  refine Subset.antisymm (fun w hw => ⟨sphereMap g⁻¹ w, ?_, sphereMap_apply_inv g w⟩) ?_
  · rw [← sphereMap_mem_cap_iff h, sphereMap_apply_inv]
    exact hw
  · rintro _ ⟨w, hw, rfl⟩
    exact (sphereMap_mem_cap_iff h w).2 hw

/-- The closed cap of the moved plane is the image of the closed cap. -/
theorem closure_cap_eq_image (h : ∀ p, v.value (g p) = u.value p) :
    closure v.cap = sphereMap g '' closure u.cap := by
  rw [cap_eq_image_of_value_apply_eq h]
  refine subset_antisymm (fun w hw => ⟨sphereMap g⁻¹ w, ?_, sphereMap_apply_inv g w⟩)
    (image_closure_subset_closure_image (continuous_sphereMap g))
  have := image_closure_subset_closure_image (continuous_sphereMap g⁻¹) (mem_image_of_mem _ hw)
  rwa [image_image, image_congr (fun x _ => sphereMap_inv_apply g x), image_id'] at this

end Wall

/-- An element of `SL(2, ℂ)` is, up to sign, a square. -/
theorem exists_moebius_eq_sq (A : SL(2, ℂ)) :
    ∃ B : SL(2, ℂ), moebius A = moebius B * moebius B := by
  have key : ∀ C : SL(2, ℂ), C 0 0 + C 1 1 + 2 ≠ 0 → ∃ B : SL(2, ℂ), B * B = C := by
    intro C hC
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (C 0 0 + C 1 1 + 2) two_pos
    have hr0 : r ≠ 0 := fun h => hC (by rw [← hr, h]; ring)
    have hdet := C.det_coe
    rw [det_fin_two] at hdet
    refine ⟨⟨!![(C 0 0 + 1) / r, C 0 1 / r; C 1 0 / r, (C 1 1 + 1) / r], ?_⟩, ?_⟩
    · rw [det_fin_two_of]
      field_simp
      linear_combination hdet - hr
    · refine Subtype.ext (Matrix.ext fun i j => ?_)
      show ((!![(C 0 0 + 1) / r, C 0 1 / r; C 1 0 / r, (C 1 1 + 1) / r] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![(C 0 0 + 1) / r, C 0 1 / r; C 1 0 / r, (C 1 1 + 1) / r]) i j = C i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
      · linear_combination -(C 0 0) * hr - hdet
      · linear_combination -(C 0 1) * hr
      · linear_combination -(C 1 0) * hr
      · linear_combination -(C 1 1) * hr - hdet
  rcases eq_or_ne (A 0 0 + A 1 1 + 2) 0 with h | h
  · obtain ⟨B, hB⟩ := key (-A) (by simp; intro h'; exact absurd (by linear_combination h + h' : (4 : ℂ) = 0) (by norm_num))
    refine ⟨B, ?_⟩
    have hneg : moebius (A⁻¹ * -A) = 1 := (moebius_eq_one_iff _).2 (Or.inr (by simp))
    rw [← map_mul, hB, ← mul_inv_cancel_left A (-A), map_mul, hneg, mul_one]
  · obtain ⟨B, hB⟩ := key A h
    exact ⟨B, by rw [← map_mul, hB]⟩

/-- An isometry preserving the orientation has a Lorentz transformation of positive
determinant. -/
theorem det_lorentzMap_pos {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ orientationPreserving) :
    0 < LinearMap.det (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
  obtain ⟨A, rfl⟩ := hg
  obtain ⟨B, hB⟩ := exists_moebius_eq_sq A
  have h : (lorentzMap (moebius A) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (lorentzMap (moebius B) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)).comp
        (lorentzMap (moebius B) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) :=
    LinearMap.ext fun x => by rw [hB]; exact lorentzMap_mul _ _ x
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

end Hyperbolic
