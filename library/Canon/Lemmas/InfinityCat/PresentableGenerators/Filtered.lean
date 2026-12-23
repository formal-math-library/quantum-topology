import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators

/-!
# Detection gives presentability by filtered diagrams of generators

A cocomplete, locally small quasicategory with a small detecting set of compact objects is
presentable: every object is a small filtered colimit of a small set of compact generators.

## Main results

* `InfinityCat.isPresentable_of_detectsInvertible`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- A cocomplete, locally small quasicategory with a small detecting set of compact objects is
presentable, with filtered diagrams of generators. -/
theorem isPresentable_of_detectsInvertible [Quasicategory C] (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f)
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (G₀ : Set (C _⦋0⦌)) [Small.{w} G₀]
    (hG₀ : ∀ g ∈ G₀, SSet.IsCardinalCompact.{w} κ g) (hdet : DetectsInvertible G₀) :
    InfinityCat.IsPresentable.{w} C := by
  obtain ⟨G, hG, -, hGc, -, hgen⟩ := exists_filteredGenerators hC hloc hκ G₀ hG₀ hdet
  refine ⟨hC, hloc, κ, G, hκ, hG, hGc, fun x => ?_⟩
  obtain ⟨K, hK, h, hKκ, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hKκ, hk, hh.sset, ha⟩

end InfinityCat
