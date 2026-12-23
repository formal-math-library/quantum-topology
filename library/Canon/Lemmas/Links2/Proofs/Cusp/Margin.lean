/-
Horoballs slightly larger than those of a truncation: the margins used in the proofs and precisely
invariant sets.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Ends
import Canon.Published2.Cusp.PreciselyInvariant

/-!
# The margin of a horoball truncation

A truncation of a cusped hyperbolic manifold deletes horoball neighbourhoods of its cusps.  The
proofs call heights `c i` a margin if the horoballs above these heights meet their translates only
along the lattices of translations of the cusps.  Officially the horoballs are then precisely
invariant under the groups of translations.

## Main results

* `Published2.Links.Cusp.isMargin_iff`: the two notions agree.
-/

namespace Published2.Links.Cusp

open Canon Canon.UpperHalfSpace3
open scoped MatrixGroups Pointwise

variable {ι M : Type*} [TopologicalSpace M]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

/-- The translations at the cusp `i`, as a homomorphism from the pairs of integers. -/
noncomputable def translationHom (H : IsHoroballTruncationBy Γ g h a b j e) (i : ι) :
    Multiplicative (ℤ × ℤ) →* Γ :=
  MonoidHom.mk' (fun x => H.translation i x.toAdd.1 x.toAdd.2) fun _ _ =>
    (H.translation_mul i _ _ _ _).symm

/-- A translation at a cusp preserves every horoball about its fixed point. -/
theorem translation_smul_horoball (H : IsHoroballTruncationBy Γ g h a b j e) (c : ι → ℝ) (i : ι)
    (m n : ℤ) : H.translation i m n • horoball g c i = horoball g c i := by
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem, H.translation_inv, mem_horoball, mem_horoball,
    H.height_translation_smul]

/-- **Margins.**  Heights `c i` are a margin of a horoball truncation exactly if the horoballs above
these heights are precisely invariant under the groups of translations of the cusps. -/
theorem isMargin_iff (H : IsHoroballTruncationBy Γ g h a b j e) (c : ι → ℝ) :
    H.IsMargin c ↔
      IsPreciselyInvariant (fun i => (translationHom H i).range) fun i => horoball g c i := by
  constructor
  · intro hc
    have key : ∀ i k (γ : Γ), ¬ Disjoint (γ • horoball g c i) (horoball g c k) →
        i = k ∧ γ ∈ (translationHom H i).range := by
      intro i k γ hγ
      obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := Set.not_disjoint_iff.1 hγ
      obtain ⟨hik, m, n, hmn⟩ := hc i k 1 γ p (by rwa [one_smul]) hq
      exact ⟨hik, .ofAdd (m, n), hmn.symm ▸ (mul_one _).symm⟩
    refine ⟨?_, fun i γ hγ => ?_, fun i k hik γ => ?_⟩
    · rintro i _ ⟨x, rfl⟩
      exact translation_smul_horoball H c i _ _
    · exact not_not.1 fun hd => hγ (key i i γ hd).2
    · exact not_not.1 fun hd => hik (key i k γ hd).1
  · intro hc i k γ δ p hp hq
    have hm : (δ * γ⁻¹) • γ • p ∈ horoball g c k := by rwa [mul_smul, inv_smul_smul]
    obtain rfl : i = k := by
      by_contra hik
      exact Set.disjoint_left.1 (hc.disjoint_smul_of_ne i k hik _) (Set.smul_mem_smul_set hp) hm
    refine ⟨rfl, ?_⟩
    obtain ⟨x, hx⟩ : δ * γ⁻¹ ∈ (translationHom H i).range := by
      by_contra hd
      exact Set.disjoint_left.1 (hc.disjoint_smul i _ hd) (Set.smul_mem_smul_set hp) hm
    exact ⟨x.toAdd.1, x.toAdd.2, eq_mul_of_mul_inv_eq hx.symm⟩

end Published2.Links.Cusp
