/-
Groups with the presentation of a Seifert fibration, and a representation by quaternions.
-/
import Canon.Lemmas.Gauge.SeifertRigid.Classes
import Canon.Lemmas.Links2.Seifert.SpecialUnitary
import Canon.Published2.Seifert.FundamentalGroup
import Mathlib.GroupTheory.PresentedGroup

/-!
# A representation of the group of a Seifert fibration by quaternions

## Main results

* `Published2.Seifert.exists_isPresentation`: for all invariants there is a group with the
  presentation of a Seifert fibration over the sphere.
* `Published2.Seifert.exists_quaternion_rep`: for three exceptional fibres of order two the group
  has an irreducible representation in `SU(2)` that sends the generators to elements of trace zero.
-/

open Gauge
open scoped Quaternion

namespace Published2.Seifert

/-- There is a group with the presentation of a Seifert fibration over the sphere. -/
theorem exists_isPresentation {r : ℕ} (b : ℤ) (p : Fin r → ℕ × ℤ) : ∃ (G : Type) (_ : Group G)
    (a : Fin r → G) (h : G), IsPresentation b p a ![] ![] h := by
  let y (i : Option (Fin r)) : FreeGroup (Option (Fin r)) := .of i
  let R : Set (FreeGroup (Option (Fin r))) :=
    {w | (∃ i, w = y none * y (some i) * (y none)⁻¹ * (y (some i))⁻¹) ∨
      (∃ i, w = y (some i) ^ (p i).1 * y none ^ (p i).2) ∨
        w = (List.ofFn fun i ↦ y (some i)).prod * (y none ^ b)⁻¹}
  let m : FreeGroup (Option (Fin r)) →* PresentedGroup R := PresentedGroup.mk R
  have hm {w} (hw : w ∈ R) : m w = 1 := PresentedGroup.one_of_mem hw
  refine ⟨PresentedGroup R, inferInstance, fun i ↦ m (y (some i)), m (y none),
    ⟨fun i ↦ ?_, nofun, nofun, fun i ↦ ?_, ?_⟩, ?_, ?_⟩
  · have := hm (.inl ⟨i, rfl⟩)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at this
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 this)
  · have := hm (.inr (.inl ⟨i, rfl⟩))
    rwa [map_mul, map_pow, map_zpow] at this
  · have := hm (.inr (.inr rfl))
    rw [map_mul, map_inv, map_zpow, map_list_prod, List.map_ofFn, mul_inv_eq_one] at this
    simpa [Function.comp_def] using this
  · refine top_unique ((PresentedGroup.closure_range_of R).symm.le.trans (Subgroup.closure_mono ?_))
    rintro _ ⟨_ | i, rfl⟩
    · exact .inl (.inl (.inl rfl))
    · exact .inl (.inl (.inr ⟨i, rfl⟩))
  · intro K _ a' u' v' h' H
    let f (i : Option (Fin r)) : K := i.elim h' a'
    have hf : ∀ w ∈ R, FreeGroup.lift f w = 1 := by
      rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl)
      · simpa [y, f, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using (H.commute_a i).eq
      · simpa [y, f] using H.pow_mul_zpow i
      · simpa [y, f, map_list_prod, List.map_ofFn, Function.comp_def, mul_inv_eq_one]
          using H.prod_mul_prod
    exact ⟨PresentedGroup.toGroup hf, PresentedGroup.toGroup.of hf,
      fun i ↦ PresentedGroup.toGroup.of hf, nofun, nofun⟩

/-- For three exceptional fibres of order two the group has an irreducible representation in `SU(2)`
that sends the class of the fibre to `-1` and the generators to elements of trace zero. -/
theorem exists_quaternion_rep : ∃ (G : Type) (_ : Group G) (x : Fin 3 → G) (h : G)
    (α : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ), IsPresentation 0 (fun _ ↦ (2, 1)) x ![] ![] h ∧
      (∀ v : Fin 2 → ℂ, (∀ g, ∃ a : ℂ, (α g).1.mulVec v = a • v) → v = 0) ∧ (α h).1 = -1 ∧
        ∀ k, (specialUnitaryToQuaternion (α (x k))).re = 0 := by
  obtain ⟨G, _, x, h, hG⟩ := exists_isPresentation 0 fun _ : Fin 3 ↦ (2, 1)
  have hrel (X : ℍ[ℝ]) (hX : Quaternion.normSq X = 1) (hre : X.re = 0) :
      X ^ 2 * (((-1 : ℝ) : ℍ[ℝ]) ^ (1 : ℤ)) = 1 := by
    rw [Quaternion.pow_eq_neg_one_pow_of_re_eq_cos hX two_ne_zero (k := 1) (by simp [hre])]
    simp
  obtain ⟨φ, hnc, hH, h0, h1, h2⟩ := exists_representation_of_triangle_lt
    (y₀ := (2, 1)) (y₁ := (2, 1)) (y₂ := (2, 1)) (b := 0) (h := h) (x₀ := x 0) (x₁ := x 1)
    (x₂ := x 2) (a := 0) (c := 0) (d := 0) (e := -1)
    (fun H Xs hXs hprod => by
      obtain ⟨X₀, _, h0, hr0, rfl⟩ := List.forall₂_cons_right_iff.1 hXs
      obtain ⟨X₁, _, h1, hr1, rfl⟩ := List.forall₂_cons_right_iff.1 hr0
      obtain ⟨X₂, _, h2, hr2, rfl⟩ := List.forall₂_cons_right_iff.1 hr1
      obtain rfl := List.forall₂_nil_right_iff.1 hr2
      obtain ⟨φ, hφh, hφx, -, -⟩ := hG.exists_hom (a' := ![X₀, X₁, X₂]) (u' := ![]) (v' := ![])
        (h' := H) ⟨by simpa [Fin.forall_fin_succ] using ⟨h0.1, h1.1, h2.1⟩, nofun, nofun,
          fun i ↦ by fin_cases i; exacts [h0.2, h1.2, h2.2],
          by simpa [List.ofFn_succ] using hprod⟩
      exact ⟨φ, hφh, by simp [hφx]⟩)
    (.inr rfl) (by norm_num) (by norm_num) hrel hrel hrel (by norm_num)
  refine ⟨G, _, x, h, φ, hG, (forall_eigenvector_eq_zero_iff φ).2 ⟨_, _, hnc⟩,
    by simpa using (coe_eq_neg_one_pow_iff (φ h) 1).2 (by simpa using hH), fun k ↦ ?_⟩
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals assumption

end Published2.Seifert
