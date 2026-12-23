import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Preservation of small colimits along natural equivalences

A map naturally equivalent to one that preserves small colimits preserves them, when the target
has them.

## Main results

* `InfinityCat.preservesSmallColimits_of_areNaturallyEquivalent`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- A map naturally equivalent to one that preserves small colimits preserves them. -/
theorem preservesSmallColimits_of_areNaturallyEquivalent
    (hY : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Y) {f g : X ⟶ Y}
    (hf : SSet.PreservesSmallColimits.{w} f) (e : AreNaturallyEquivalent f g) :
    SSet.PreservesSmallColimits.{w} g := by
  rw [preservesSmallColimits_iff] at hf ⊢
  obtain ⟨W, W₀, W₁, hW⟩ := e
  intro K hK c x hc
  obtain ⟨h, z, hp, hh⟩ := hY K hK (ι₀ ≫ c ≫ ι₁ ≫ W)
  rw [← W₁]
  exact IsColimitCocone.of_invertibleTransformation hc.1 W hW
    (by rw [W₀]; exact hf K hK c x hc) hh hp

end InfinityCat
