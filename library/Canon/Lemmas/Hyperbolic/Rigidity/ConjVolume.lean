/-
Conjugate groups of isometries of hyperbolic space have orbit spaces of equal volume.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry

/-!
# Conjugate groups have orbit spaces of equal volume

If the groups of two complete hyperbolic structures are conjugate in the group of all isometries
of hyperbolic 3-space, `Γ' = h Γ h⁻¹`, then the two structures have the same volume: the isometry
`h` carries the sets that are disjoint from their translates under `Γ` to the sets that are
disjoint from their translates under `Γ'`, and it preserves the hyperbolic volume.

## Main results

* `Hyperbolic.iSup_volume_map_conj`: the supremum of the volumes of the measurable sets disjoint
  from their translates is the same for a group and for each of its conjugates.
* `Hyperbolic.CompleteStructure.volume_eq_of_Γ_eq_map_conj`: complete hyperbolic structures with
  conjugate groups have equal volumes.
-/

open MeasureTheory
open scoped ENNReal

namespace Hyperbolic

/-- The supremum of the volumes of the measurable sets disjoint from their translates under a
group of isometries is at most the same supremum for a conjugate of the group. -/
theorem iSup_volume_le_iSup_volume_map_conj (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧ ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' B) B},
        volume B ≤
      ⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧
          ∀ g ∈ Γ.map (MulAut.conj h).toMonoidHom, g ≠ 1 → Disjoint (g '' B) B}, volume B := by
  refine iSup₂_le fun B hB => ?_
  have himg : h '' B = h.symm ⁻¹' B := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa using hq
    · intro hp
      exact ⟨h.symm p, hp, h.apply_symm_apply p⟩
  have hm : MeasurableSet (h '' B) := by
    rw [himg]
    exact h.symm.continuous.measurable hB.1
  have hvol : volume (h '' B) = volume B := by
    rw [himg]
    exact (UpperHalfSpace.measurePreserving_isometryEquiv h.symm).measure_preimage
      hB.1.nullMeasurableSet
  refine le_iSup₂_of_le (h '' B) ⟨hm, fun g hg hg1 => ?_⟩ hvol.ge
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have hg₀1 : g₀ ≠ 1 := by
    rintro rfl
    exact hg1 (map_one _)
  have hd := hB.2 g₀ hg₀ hg₀1
  rw [Set.disjoint_left] at hd ⊢
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨q', hq', hqq'⟩
  refine hd ⟨q, hq, rfl⟩ ?_
  have e : (MulAut.conj h).toMonoidHom g₀ (h q) = h (g₀ q) := by
    change h (g₀ (h⁻¹ (h q))) = h (g₀ q)
    rw [IsometryEquiv.inv_apply_self]
  rw [e] at hqq'
  rwa [← h.injective hqq']

/-- The supremum of the volumes of the measurable sets disjoint from their translates under a
group of isometries of hyperbolic space does not change when the group is conjugated. -/
theorem iSup_volume_map_conj (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧
        ∀ g ∈ Γ.map (MulAut.conj h).toMonoidHom, g ≠ 1 → Disjoint (g '' B) B}, volume B =
      ⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧ ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' B) B},
        volume B := by
  refine le_antisymm ?_ (iSup_volume_le_iSup_volume_map_conj Γ h)
  have e : (Γ.map (MulAut.conj h).toMonoidHom).map (MulAut.conj h⁻¹).toMonoidHom = Γ := by
    rw [Subgroup.map_map]
    have e' : ((MulAut.conj h⁻¹).toMonoidHom.comp (MulAut.conj h).toMonoidHom) =
        MonoidHom.id (UpperHalfSpace ≃ᵢ UpperHalfSpace) := by
      ext g : 1
      change h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g
      group
    rw [e', Subgroup.map_id]
  have key := iSup_volume_le_iSup_volume_map_conj (Γ.map (MulAut.conj h).toMonoidHom) h⁻¹
  rwa [e] at key

namespace CompleteStructure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Conjugate groups have orbit spaces of equal volume.**  If the group of the complete
hyperbolic structure `S'` is the conjugate `h Γ h⁻¹` of the group `Γ` of `S` by an isometry `h` of
hyperbolic space, then `S` and `S'` have the same volume. -/
theorem volume_eq_of_Γ_eq_map_conj (S : CompleteStructure X) (S' : CompleteStructure Y)
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hΓ : S'.Γ = S.Γ.map (MulAut.conj h).toMonoidHom) : S'.volume = S.volume := by
  rw [CompleteStructure.volume, CompleteStructure.volume, hΓ]
  exact iSup_volume_map_conj S.Γ h

end CompleteStructure

end Hyperbolic
