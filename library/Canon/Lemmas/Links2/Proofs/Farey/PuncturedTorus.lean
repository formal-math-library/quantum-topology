/-
The Farey triangulation of the torus with one puncture.
-/
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.Links2.Farey.Geodesic
import Canon.Published2.Farey.Triangulation
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The Farey triangulation of the torus with one puncture

The proofs describe the fundamental group of the torus with one puncture by congruences between the
entries of matrices. It is the commutator subgroup of the modular group, and the triangulation of
the torus in the proofs is the official Farey triangulation of the quotient by this subgroup.

## Main results

* `Published2.Links.Farey.torusGroup_eq_commutator`: the group.
* `Published2.Links.Farey.exists_equiv_puncturedTorus`: the triangulation.
-/

open FareySet.Modular Matrix ModularGroup Published2.Farey Published2.Farey.Tessellation
open scoped MatrixGroups UpperHalfPlane

namespace Published2.Links.Farey

/-- The group of the proofs is invariant under conjugation by the generator `S`. -/
theorem conj_S_mem_torusGroup_iff {g : SL(2, ℤ)} : S * g * S⁻¹ ∈ torusGroup ↔ g ∈ torusGroup := by
  have h3 : ∀ a b c d : ZMod 3, IsQuaternion d (-c) (-b) a ↔ IsQuaternion a b c d := by decide
  have h4 : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      (IsAlternating d (-c) (-b) a ↔ IsAlternating a b c d) := by decide
  have h : ∀ i j, (S * g * S⁻¹) i j = !![g 1 1, -g 1 0; -g 0 1, g 0 0] i j := fun i j => by
    rw [S_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg,
      coe_S, eta_fin_two g.1]
    simp
  rw [mem_torusGroup, mem_torusGroup, h, h, h, h]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Int.cast_neg]
  exact and_congr (h3 _ _ _ _) (h4 _ _ _ _ (det_intCast g 4))

/-- The group of the proofs is invariant under conjugation by the generator `T`. -/
theorem conj_T_mem_torusGroup_iff {g : SL(2, ℤ)} : T * g * T⁻¹ ∈ torusGroup ↔ g ∈ torusGroup := by
  have h3 : ∀ a b c d : ZMod 3,
      IsQuaternion (a + c) (-(a + c) + (b + d)) c (-c + d) ↔ IsQuaternion a b c d := by decide
  have h4 : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      (IsAlternating (a + c) (-(a + c) + (b + d)) c (-c + d) ↔ IsAlternating a b c d) := by decide
  have h : ∀ i j, (T * g * T⁻¹) i j = !![g 0 0 + g 1 0, -(g 0 0 + g 1 0) + (g 0 1 + g 1 1);
      g 1 0, -g 1 0 + g 1 1] i j := fun i j => by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_T_inv, coe_T, eta_fin_two g.1]
    simp
  rw [mem_torusGroup, mem_torusGroup, h, h, h, h]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Int.cast_neg,
    Int.cast_add]
  exact and_congr (h3 _ _ _ _) (h4 _ _ _ _ (det_intCast g 4))

/-- The group of the proofs is a normal subgroup. -/
theorem normal_torusGroup : torusGroup.Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact Subgroup.mem_normalizer_iff.2 fun _ => conj_S_mem_torusGroup_iff.symm
  · exact Subgroup.mem_normalizer_iff.2 fun _ => conj_T_mem_torusGroup_iff.symm

/-- A subgroup of the modular group that contains `S T³` generates it together with `T`. -/
theorem sup_zpowers_eq_top {N : Subgroup SL(2, ℤ)} (h : S * T ^ 3 ∈ N) :
    N ⊔ Subgroup.zpowers T = ⊤ := by
  have hT : T ∈ N ⊔ Subgroup.zpowers T := Subgroup.mem_sup_right (Subgroup.mem_zpowers T)
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact (Subgroup.mul_mem_cancel_right _ (pow_mem hT 3)).1 (Subgroup.mem_sup_left h)
  · exact hT

/-- The commutator subgroup of the modular group contains `S T³` and `T¹²`. -/
theorem mem_commutator : S * T ^ 3 ∈ commutator SL(2, ℤ) ∧ T ^ 12 ∈ commutator SL(2, ℤ) := by
  have h1 : (S * T) ^ 3 = S ^ 2 := by decide
  have h2 : S ^ 4 = 1 := by decide
  replace h1 := congrArg Abelianization.of h1
  replace h2 := congrArg Abelianization.of h2
  simp only [map_pow, map_mul, map_one] at h1 h2
  have h3 : Abelianization.of S * Abelianization.of T ^ 3 = 1 := by
    refine mul_left_cancel (a := Abelianization.of S ^ 2) ?_
    rw [mul_one, ← mul_assoc, ← pow_succ, ← mul_pow, h1]
  simp only [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_pow]
  refine ⟨h3, ?_⟩
  have h4 := congrArg (· ^ 4) h3
  simpa [mul_pow, h2, ← pow_mul] using h4

/-- Only the powers of `T¹²` lie in the group of the proofs. -/
theorem dvd_of_T_zpow_mem {k : ℤ} (h : T ^ k ∈ torusGroup) : 12 ∣ k := by
  have h3 : ∀ k : ZMod 3, IsQuaternion 1 k 0 1 → k = 0 := by decide
  have h4 : ∀ k : ZMod 4, IsAlternating 1 k 0 1 → k = 0 := by decide
  have h' : ∀ i j, (T ^ k) i j = !![1, k; 0, 1] i j := fun i j => by rw [coe_T_zpow]
  rw [mem_torusGroup, h', h', h', h'] at h
  have e3 := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).1 (h3 _ (by simpa using h.1))
  have e4 := (ZMod.intCast_zmod_eq_zero_iff_dvd k 4).1 (h4 _ (by simpa using h.2))
  omega

/-- **The fundamental group of the torus with one puncture** in the proofs is the commutator
subgroup of the modular group. -/
theorem torusGroup_eq_commutator : torusGroup = commutator SL(2, ℤ) := by
  have := normal_torusGroup
  have hle : commutator SL(2, ℤ) ≤ torusGroup :=
    Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top (sup_zpowers_eq_top (by
      rw [mem_torusGroup]
      decide)) inferInstance
  refine le_antisymm (fun g hg => ?_) hle
  obtain ⟨c, hc, _, ⟨k, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1
    (sup_zpowers_eq_top mem_commutator.1 ▸ Subgroup.mem_top g)
  obtain ⟨m, rfl⟩ := dvd_of_T_zpow_mem ((Subgroup.mul_mem_cancel_left _ (hle hc)).1 hg)
  exact mul_mem hc (by simpa [zpow_mul] using zpow_mem mem_commutator.2 m)

/-- **The Farey triangulation of the torus with one puncture** in the proofs is the official Farey
triangulation of the quotient by the commutator subgroup of the modular group: a pair of cusps has a
label exactly when the cusps are neighbours in the Farey tessellation, and this is the label of the
official edge that is the image of the geodesic between them. -/
theorem exists_equiv_puncturedTorus : ∃ e : Fin 3 ≃ triangulation torusGroup,
    ∀ x y i, puncturedTorus.label s(x, y) = some i ↔ |det (vec x) (vec y)| = 1 ∧
      (e i : Set (MulAction.orbitRel.Quotient torusGroup ℍ)) = Quotient.mk _ '' geodesic x y := by
  obtain ⟨e, he⟩ := exists_equiv_arc puncturedTorus isEdge_puncturedTorus
  refine ⟨e, fun x y i => ⟨fun h => ⟨(isEdge_puncturedTorus x y).1 ?_, he x y i h⟩, ?_⟩⟩
  · rw [FareySet.IdealTriangulation.IsEdge, h]
    rfl
  · rintro ⟨h, hi⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((isEdge_puncturedTorus x y).2 h)
    obtain rfl := e.injective (Subtype.ext (hi.trans (he x y j hj).symm))
    exact hj

end Published2.Links.Farey
