/-
The interior of a truncated cusped hyperbolic 3-manifold.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Links2.Cusp.PushQuotient

/-!
# The interior of a truncated hyperbolic manifold

Let a complete hyperbolic 3-manifold be truncated at the height `r > 1` in the coordinates of
horoballs any two translates of which are equal or disjoint. The interior of the truncation consists
of the points whose heights in all horoballs are less than `r`.

## Main results

* `Published2.CuspPush.hasDisjointTranslates`: the horoballs of a horoball system are of this kind.
* `Published2.CuspPush.mem_interior_truncation_iff`: the interior of the truncation.
-/

open Hyperbolic Set MulAction

namespace Published2.CuspPush

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
  {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {r : ℝ}

/-- Any two translates of the open horoballs of a horoball system are equal or disjoint. -/
theorem hasDisjointTranslates (hg : B.IsHoroballSystem g) : HasDisjointTranslates S.Γ g := by
  intro γ hγ i j
  refine or_iff_not_imp_right.2 fun h => ?_
  have hsub : ∀ i, horoball (g i) ⊆ closedHoroball (g i) := fun i =>
    image_mono fun p (hp : 1 < p.t) => show 1 ≤ p.t from hp.le
  obtain ⟨rfl, h1⟩ := hg.2.1 i j γ hγ ((not_disjoint_iff_nonempty_inter.1 h).mono
    (inter_subset_inter (image_mono (hsub i)) (hsub j)))
  obtain ⟨a, b, -, ha, hb⟩ := hg.1 i
  have key : ∀ δ ∈ Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)},
      δ '' horoball (g i) ⊆ horoball (g i) := by
    rintro δ hδ _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have h2 := inv_smul_apply_t_of_mem_closure ha hb hδ p
    exact ⟨(g i)⁻¹ • δ (g i • p), lt_of_lt_of_eq hp h2.symm, smul_inv_smul _ _⟩
  refine (key γ h1).antisymm fun q hq => ⟨γ⁻¹ q, key _ (inv_mem h1) ⟨q, hq, rfl⟩, ?_⟩
  exact γ.apply_symm_apply q

/-- A manifold truncated at the height `r` is a truncated orbit space of hyperbolic 3-space. -/
theorem truncation_eq_preimage {hr : 0 < r}
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix r hr) :
    S.truncation hg = S.homeomorph ⁻¹' (Quotient.mk (orbitRel S.Γ UpperHalfSpace) ''
      Cusp.truncatedSpace S.Γ fun i => (fun p => g i • p) '' {p | r < p.t}) := by
  ext x
  obtain ⟨p, rfl⟩ := S.proj_surj x
  have h2 : S.homeomorph (S.proj p) = Quotient.mk _ p := S.homeomorph.apply_symm_apply _
  simp only [CompleteStructure.truncation, CompleteStructure.horoballNeighbourhood,
    horoball_mul_dilationMatrix, mem_compl_iff, mem_iUnion, not_exists, mem_preimage, h2]
  constructor
  · refine fun h => ⟨p, fun γ hγ i ⟨q, hq, hp⟩ => h i ⟨q, hq, ?_⟩, rfl⟩
    exact S.proj_eq_iff_exists_mem.2 ⟨γ, hγ, hp⟩
  · rintro ⟨q, hq, h⟩ i ⟨y, hy, hp⟩
    obtain ⟨γ, rfl⟩ := Quotient.exact h
    obtain ⟨δ, hδ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hp
    exact hq (γ * δ) (mul_mem γ.2 hδ) i ⟨y, hy, rfl⟩

/-- The interior of the truncated manifold consists of the points of heights less than `r`. -/
theorem mem_interior_truncation_iff (hr : 1 < r)
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr))
    (hd : HasDisjointTranslates S.Γ g) {x : X} :
    x ∈ interior (S.truncation hg) ↔ S.homeomorph x ∈ lowPart S.Γ g r := by
  rw [truncation_eq_preimage, ← S.homeomorph.preimage_interior, interior_truncation hd hr]
  rfl

end Published2.CuspPush
