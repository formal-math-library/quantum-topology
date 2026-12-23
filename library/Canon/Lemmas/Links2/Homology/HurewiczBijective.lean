/-
The Hurewicz theorem in degree one for the Hurewicz map.
-/
import Canon.Lemmas.Links2.Homology.Hurewicz

/-!
# The Hurewicz theorem in degree one

## Main result

* `Published2.Homology.bijective_lift_hurewiczMap`: on a path-connected space the Hurewicz map
  induces a bijection from the abelianisation of the fundamental group to the first homology group.
-/

universe u

namespace Published2.Homology

/-- On a path-connected space the map that the Hurewicz map induces on the abelianisation of the
fundamental group is bijective. -/
theorem bijective_lift_hurewiczMap {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (x₀ : X) : Function.Bijective (Abelianization.lift (hurewiczMap x₀)) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha => ?_, fun c => ?_⟩
  · obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
    have h : (hurewiczMap x₀ p).toAdd = 0 := ha
    rw [toAdd_hurewiczMap, Hurewicz.loopClass_eq_zero_iff] at h
    exact (QuotientGroup.eq_one_iff p).2 h
  · obtain ⟨p, hp⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x₀
      c.toAdd
    exact ⟨Abelianization.of p.toMul,
      Multiplicative.toAdd.injective ((toAdd_hurewiczMap x₀ _).trans hp)⟩

end Published2.Homology
