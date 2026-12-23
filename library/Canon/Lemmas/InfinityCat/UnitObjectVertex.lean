import Canon.InfinityCat.UnitAndTensor
import Canon.InfinityCat.UnitVertex

/-!
# Unit objects as unit vertices

A value of coCartesian transport along the map from `{*}` to `{*, 1}` is the end of a coCartesian
edge over it, so unit objects are unit vertices.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsUnitObject.isUnitVertex`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SymmetricMonoidalInfinityCategory

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- A unit object is a unit vertex. -/
theorem IsUnitObject.isUnitVertex {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) : IsUnitVertex C.proj x.1 := by
  obtain ⟨F, z, ⟨h, ⟨hp, hc⟩, -, h₁⟩, rfl⟩ := hx
  refine ⟨SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h), ?_, hc z, ?_⟩
  · rw [← yonedaEquiv_comp, Category.assoc, hp, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    have e : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const z) (𝟙 Δ[1]) =
        SSet.const z ≫ (ι₁ : (fibre C.proj (NFin.pt 0) : SSet.{u}) ⟶ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, ι₁_fst, Category.comp_id, comp_const]
      · rw [Category.assoc, Category.assoc, lift_snd, Category.comp_id, ι₁_snd, comp_const]
        exact stdSimplex.δ_zero_eq_const
    rw [← Category.assoc, e, Category.assoc, h₁, const_comp]
    refine (congrArg _ (yonedaEquiv_symm_zero _).symm).trans ?_
    exact Equiv.apply_symm_apply _ _

end InfinityCat.SymmetricMonoidalInfinityCategory
