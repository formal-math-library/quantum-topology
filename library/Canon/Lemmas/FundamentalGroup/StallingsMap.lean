/-
Stallings' theorem for a map out of a space with free fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.StallingsTheorem
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Stallings' theorem for maps of spaces

A continuous map from a path-connected space with free fundamental group to a path-connected
space with vanishing second homology, bijective on first homology, induces isomorphisms of the
quotients of the fundamental groups by the terms of their lower central series.  Both ends of a
homology cylinder over a surface with boundary are such maps.

## Main results

* `FundamentalGroup.bijective_abelianization_map_of_isIso`: first homology isomorphisms are
  bijective on abelianised fundamental groups.
* `FundamentalGroup.bijective_quotient_map_of_isIso`: the isomorphisms of nilpotent quotients.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace FundamentalGroup

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
  [PathConnectedSpace Y]

/-- The abelianised fundamental group map of a map that is bijective on first homology is
bijective. -/
theorem bijective_abelianization_map_of_isIso (f : C(Y, X)) (y : Y)
    (h1 : IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f))) :
    Function.Bijective (Abelianization.map (FundamentalGroup.map f y)) := by
  obtain ⟨ψ⟩ : Nonempty ((ModuleCat.of ℤ (ULift.{u} ℤ) : ModuleCat.{u} ℤ) ≃ₗ[ℤ] ℤ) :=
    ⟨ULift.moduleEquiv⟩
  have hb : Function.Bijective (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom :=
    ConcreteCategory.bijective_of_isIso _
  constructor
  · intro a b hab
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective b
    refine (Hurewicz.loopClass_eq_iff ψ y p q).1 (hb.1 ?_)
    rw [Hurewicz.loopClass_map, Hurewicz.loopClass_map]
    exact (Hurewicz.loopClass_eq_iff ψ (f y) _ _).2 hab
  · intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨z, hz⟩ := hb.2 (Hurewicz.loopClass ψ (f y) (Additive.ofMul g))
    obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective ψ y z
    rw [Hurewicz.loopClass_map] at hz
    exact ⟨Abelianization.of p.toMul, (Hurewicz.loopClass_eq_iff ψ (f y) _ _).1 hz⟩

/-- A map from a space with free fundamental group that is bijective on first homology, into a
space with vanishing second homology, is bijective on the quotients by the terms of the lower
central series, and no element outside a term maps into the term. -/
theorem bijective_quotient_map_of_isIso {α : Type u} (f : C(Y, X)) (y : Y)
    (e : FreeGroup α ≃* FundamentalGroup Y y)
    (h1 : IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)))
    (h2 : Subsingleton ((singularChainsOver ℤ X).homology 2)) (m : ℕ) :
    ∃ h : ((⊤ : Subgroup (FundamentalGroup Y y)).lowerCentralSeries m) =
        ((⊤ : Subgroup (FundamentalGroup X (f y))).lowerCentralSeries m).comap
          (FundamentalGroup.map f y),
      Function.Bijective (QuotientGroup.map
        ((⊤ : Subgroup (FundamentalGroup Y y)).lowerCentralSeries m)
        ((⊤ : Subgroup (FundamentalGroup X (f y))).lowerCentralSeries m)
        (FundamentalGroup.map f y) h.le) := by
  let g : FreeGroup α →* FundamentalGroup X (f y) :=
    (FundamentalGroup.map f y).comp e.toMonoidHom
  have hab : Function.Bijective (Abelianization.map g) := by
    rw [← Abelianization.map_comp]
    exact (bijective_abelianization_map_of_isIso f y h1).comp
      e.abelianizationCongr.bijective
  have hc := comap_lowerCentralSeries_of_homology_two (f y) g hab h2 m
  have hmap : ((⊤ : Subgroup (FreeGroup α)).lowerCentralSeries m).map e.toMonoidHom =
      (⊤ : Subgroup (FundamentalGroup Y y)).lowerCentralSeries m := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]
  have h : ((⊤ : Subgroup (FundamentalGroup Y y)).lowerCentralSeries m) =
      ((⊤ : Subgroup (FundamentalGroup X (f y))).lowerCentralSeries m).comap
        (FundamentalGroup.map f y) := by
    rw [← hmap, ← hc, ← Subgroup.comap_comap]
    exact Subgroup.map_comap_eq_self_of_surjective e.surjective _
  refine ⟨h, ?_, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
    refine (QuotientGroup.eq_one_iff p).2 ?_
    rw [h]
    exact (QuotientGroup.eq_one_iff (FundamentalGroup.map f y p)).1 (MonoidHom.mem_ker.1 ha)
  · intro c
    obtain ⟨b, hb⟩ := (bijective_map_lowerCentralSeries_of_homology_two (f y) g hab h2 m).2 c
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨QuotientGroup.mk (e w), hb⟩

end FundamentalGroup
