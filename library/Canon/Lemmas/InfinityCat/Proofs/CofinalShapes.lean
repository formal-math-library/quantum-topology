import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit

/-!
# Colimits of shapes related by cofinal maps

Along a cofinal map `p : A ⟶ B`, colimits indexed by `A` give colimits indexed by `B`, and maps
that preserve the former preserve the latter (Lurie, *Higher topos theory*, Proposition 4.1.1.8).

## Main results

* `InfinityCat.IsCofinal.hasColimitsOfShape`
* `InfinityCat.IsCofinal.preservesColimitsOfShape`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {A B X Y : SSet.{u}} {p : A ⟶ B}

/-- Colimits of the source shape of a cofinal map give colimits of its target shape. -/
theorem IsCofinal.hasColimitsOfShape [SSet.Quasicategory X] (hp : IsCofinal p)
    (h : HasColimitsOfShape A X) : HasColimitsOfShape B X := by
  intro d
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := ((Export.isCofinal_iff_o p).1 hp).exists_factorisation
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  have : Mono t := rightAnodyne_le_monomorphisms _ ht
  obtain ⟨k', z, h₀, hk'⟩ := h (p ≫ d)
  obtain ⟨k, hk₀, hk₁, hk⟩ := exists_cylinder_extension_rightAnodyne i hi (q ≫ d)
    (by rw [h₀, reassoc_of% hiq]) hk'.1
  refine ⟨t ▷ Δ[1] ≫ k, z, by rw [ι₀_comp_assoc, hk₀, reassoc_of% htq], ?_⟩
  refine isColimitCocone_iff_isColimitCylinder.2
    ((IsColimitCylinder.precomp_iff_rightAnodyne hk₁ t ht).2
      ((IsColimitCylinder.precomp_iff_rightAnodyne hk₁ i hi).1 ?_))
  exact hk ▸ isColimitCocone_iff_isColimitCylinder.1 hk'

/-- A map that preserves colimits of the source shape of a cofinal map preserves those of its
target shape. -/
theorem IsCofinal.preservesColimitsOfShape [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (hp : IsCofinal p) {F : X ⟶ Y} (h : PreservesColimitsOfShape A F) :
    PreservesColimitsOfShape B F := by
  intro k z hk
  have e : ι₁ ≫ k ≫ F = SSet.const (F.app _ z) := by rw [← Category.assoc, hk.1, const_comp]
  refine (hp.isColimitCocone_precomp_iff e).1 ?_
  rw [← Category.assoc]
  exact h _ z ((hp.isColimitCocone_precomp_iff hk.1).2 hk)

end InfinityCat
