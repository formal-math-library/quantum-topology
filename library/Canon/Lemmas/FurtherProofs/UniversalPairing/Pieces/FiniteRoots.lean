/-
Finitely many elements that generate a group over a normal subgroup.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Generators of cyclic groups over a normal subgroup

Let a group map onto another one.  An element of infinite order whose powers contain the kernel is
known up to its inverse by its image.  So if the images of such elements are finitely many up to
conjugation, then the elements themselves are finitely many up to conjugation.

## Main results

* `UniversalPairing.exists_finite_of_ker_le`
-/

open Function Subgroup

namespace UniversalPairing

variable {H P : Type*} [Group H] [Group P] {ρ : H →* P}

/-- The powers of an element that contain the kernel are known by the image of the element. -/
theorem zpowers_eq_comap_of_ker_le {x : H} (hx : ρ.ker ≤ zpowers x) :
    zpowers x = (zpowers (ρ x)).comap ρ := by
  rw [← MonoidHom.map_zpowers, comap_map_eq_self hx]

/-- **Finitely many elements up to conjugation**: those of infinite order whose powers contain the
kernel and whose images are conjugate into a finite set. -/
theorem exists_finite_of_ker_le (hρ : Surjective ρ) {F : Set P} (hF : F.Finite) :
    ∃ E : Set H, E.Finite ∧ ∀ x, ¬ IsOfFinOrder x → ρ.ker ≤ zpowers x →
      (∃ u, u * ρ x * u⁻¹ ∈ F) → ∃ h, h * x * h⁻¹ ∈ E := by
  refine ⟨⋃ f ∈ F, {x | (¬ IsOfFinOrder x ∧ ρ.ker ≤ zpowers x) ∧ ρ x = f},
    hF.biUnion fun f _ => ?_, fun x hx hker hu => ?_⟩
  · obtain h | ⟨x₀, ⟨h1, h2⟩, rfl⟩ := Set.eq_empty_or_nonempty
      {x | (¬ IsOfFinOrder x ∧ ρ.ker ≤ zpowers x) ∧ ρ x = f}
    · rw [h]
      exact Set.finite_empty
    · refine (Set.toFinite {x₀, x₀⁻¹}).subset fun x ⟨⟨_, h4⟩, h5⟩ => ?_
      exact ((zpowers_eq_zpowers_iff h1).1 ((zpowers_eq_comap_of_ker_le h2).trans
        ((zpowers_eq_comap_of_ker_le h4).trans (by rw [h5])).symm)).imp Eq.symm Eq.symm
  · obtain ⟨u, hu⟩ := hu
    obtain ⟨h, rfl⟩ := hρ u
    refine ⟨h, Set.mem_biUnion hu ⟨⟨fun hfin => hx ?_, fun k hk => ?_⟩, by simp⟩⟩
    · have := (MulAut.conj h⁻¹).toMonoidHom.isOfFinOrder hfin
      rwa [show (MulAut.conj h⁻¹).toMonoidHom (h * x * h⁻¹) = x by simp [mul_assoc]] at this
    · have h1 : h⁻¹ * k * h ∈ ρ.ker := by
        have := (inferInstance : ρ.ker.Normal).conj_mem k hk h⁻¹
        rwa [inv_inv] at this
      obtain ⟨n, hn⟩ := hker h1
      refine ⟨n, ?_⟩
      change (h * x * h⁻¹) ^ n = k
      rw [conj_zpow, show x ^ n = h⁻¹ * k * h from hn]
      group

end UniversalPairing
