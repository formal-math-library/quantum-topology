import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Detection

/-!
# Right adjoints between presentable quasicategories are accessible

A small set of generators of the target of a right adjoint and its images under the left adjoint
are compact for one regular cardinal, so the right adjoint preserves colimits of diagrams filtered
for that cardinal (Lurie, *Higher topos theory*, Proposition 5.4.7.7).

## Main results

* `InfinityCat.IsPresentable.sset`: the two forms of presentability.
* `InfinityCat.isAccessibleFunctor_of_isLeftAdjoint`: right adjoints are accessible.
-/

universe w u

open CategoryTheory Simplicial SSet

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- Presentability by filtered colimits of generators gives presentability by colimits of them. -/
theorem IsPresentable.sset (hC : IsPresentable.{w} C) : SSet.IsPresentable.{w} C := by
  obtain ⟨κ, S, hκ, hS, hcpt, hgen⟩ := hC.2.2
  exact ⟨inferInstance, hC.1, hC.2.1, κ, S, hκ, hS, hcpt, fun x =>
    let ⟨K, hK, p, c, _, hp, hc, hx⟩ := hgen x
    ⟨K, hK, p, c, hp, hc, hx⟩⟩

/-- **A functor between presentable quasicategories with a left adjoint is accessible.** -/
theorem isAccessibleFunctor_of_isLeftAdjoint (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
    {F : C ⟶ D} {L : D ⟶ C} (h : IsLeftAdjoint L F) : IsAccessibleFunctor.{w} F := by
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction
    (F := (ObjectProperty.homMk L : (⟨D, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨C, inferInstance⟩))
    (G := ObjectProperty.homMk F) h
  obtain ⟨κ, S, -, hS, hScpt, hdet⟩ := IsPresentable.exists_detecting hD.sset
  obtain ⟨τ, hτ, hκτ, hLS⟩ :=
    exists_cardinal_isCardinalCompact hC.sset (fun s : S => L.app _ s.1) κ
  exact adj.isAccessibleFunctor_right hτ hD.1
    (fun s hs => isCardinalCompact_of_le hκτ (hScpt s hs)) (fun s hs => hLS ⟨s, hs⟩) hdet

end InfinityCat
