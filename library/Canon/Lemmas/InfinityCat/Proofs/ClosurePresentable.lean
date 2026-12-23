import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.Proofs.ClosureGenerators
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable

/-!
# Compactly generated subcategories

A cocomplete locally small quasicategory with a small set of compact objects which detects
invertible edges is compactly generated.  Hence in any cocomplete locally small quasicategory
the small colimit closure of a small set of compact objects spans a compactly generated full
subcategory, in particular a presentable one.

See more: Lurie, *Higher topos theory*, Theorem 5.5.1.1 and its proof.

## Main results

* `InfinityCat.isPresentableRelativeTo_of_detecting`: detection gives generators.
* `InfinityCat.Generation.isCompactlyGenerated_fullSubcomplex`: the closure of compact objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- A cocomplete locally small quasicategory with a small set of `κ`-compact objects that detects
invertible edges is presentable relative to `κ`. -/
theorem isPresentableRelativeTo_of_detecting {κ : Cardinal.{w}} (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (hκ : κ.IsRegular) (G₀ : Set (C _⦋0⦌)) [Small.{w} G₀]
    (hG₀ : ∀ g ∈ G₀, SSet.IsCardinalCompact.{w} κ g) (hdet : DetectsInvertible G₀) :
    IsPresentableRelativeTo κ C := by
  obtain ⟨G, hGsmall, -, hG, -, hgen⟩ := exists_filteredGenerators hC hloc hκ G₀ hG₀ hdet
  refine ⟨hC, hloc, G, hGsmall, hG, fun x => ?_⟩
  obtain ⟨K, hK, h, hKf, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hKf, hk, hh.sset, ha⟩

/-- A cocomplete locally small quasicategory with a small set of compact objects that detects
invertible edges is compactly generated. -/
theorem isCompactlyGenerated_of_detecting (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (G₀ : Set (C _⦋0⦌)) [Small.{w} G₀]
    (hG₀ : ∀ g ∈ G₀, SSet.IsCardinalCompact.{w} ℵ₀ g) (hdet : DetectsInvertible G₀) :
    IsCompactlyGenerated.{w} C :=
  ⟨inferInstance, isPresentableRelativeTo_of_detecting hC hloc Cardinal.isRegular_aleph0 G₀ hG₀
    hdet⟩

namespace Generation

/-- **The closure of compact objects is compactly generated.**  The small colimit closure of a
small set of compact objects of a cocomplete locally small quasicategory spans a compactly
generated full subcategory. -/
theorem isCompactlyGenerated_fullSubcomplex (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (G : Set (C _⦋0⦌)) [Small.{w} G] (hG : ∀ g ∈ G, SSet.IsCardinalCompact.{w} ℵ₀ g) :
    IsCompactlyGenerated.{w} (fullSubcomplex C (smallColimitClosure.{w} C G) : SSet.{u}) := by
  have hQ := isClosedUnderSmallColimits_smallColimitClosure (C := C) (G := G)
  let G₀ : Set ((fullSubcomplex C (smallColimitClosure.{w} C G) : SSet.{u}) _⦋0⦌) :=
    {x | x.1 ∈ G}
  have : Small.{w} G₀ := small_of_injective (f := fun x : G₀ => (⟨x.1.1, x.2⟩ : G))
    fun x y h => Subtype.ext (Subtype.ext ((congrArg Subtype.val h) :))
  refine isCompactlyGenerated_of_detecting (fun K hK p => ?_)
    (exists_small_homSpace_fullSubcomplex hloc) G₀
    (fun g hg => hQ.isCardinalCompact hC g (hG _ hg)) detectsInvertible_fullSubcomplex
  obtain ⟨c, hc, -⟩ := hQ.exists_isColimitCocone hC K hK p
  exact ⟨c, hc⟩

/-- The small colimit closure of a small set of compact objects spans a presentable full
subcategory. -/
theorem isPresentable_fullSubcomplex (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (G : Set (C _⦋0⦌)) [Small.{w} G] (hG : ∀ g ∈ G, SSet.IsCardinalCompact.{w} ℵ₀ g) :
    IsPresentable.{w} (fullSubcomplex C (smallColimitClosure.{w} C G) : SSet.{u}) := by
  obtain ⟨-, h₁, h₂, S, hS, hSc, hgen⟩ := isCompactlyGenerated_fullSubcomplex hC hloc G hG
  exact ⟨h₁, h₂, ℵ₀, S, Cardinal.isRegular_aleph0, hS, hSc, hgen⟩

/-- The small colimit closure of a small set of objects of a presentable quasicategory spans a
presentable full subcategory: the objects are compact for some regular cardinal. -/
theorem isPresentable_fullSubcomplex_of_isPresentable (hC : InfinityCat.IsPresentable.{w} C)
    (G : Set (C _⦋0⦌)) [Small.{w} G] :
    IsPresentable.{w} (fullSubcomplex C (smallColimitClosure.{w} C G) : SSet.{u}) := by
  obtain ⟨κ, hκ, -, hκG⟩ := exists_cardinal_isCardinalCompact hC.sset
    (fun g : G => g.1) ℵ₀
  have hQ := isClosedUnderSmallColimits_smallColimitClosure (C := C) (G := G)
  let G₀ : Set ((fullSubcomplex C (smallColimitClosure.{w} C G) : SSet.{u}) _⦋0⦌) :=
    {x | x.1 ∈ G}
  have : Small.{w} G₀ := small_of_injective (f := fun x : G₀ => (⟨x.1.1, x.2⟩ : G))
    fun x y h => Subtype.ext (Subtype.ext ((congrArg Subtype.val h) :))
  obtain ⟨h₁, h₂, S, hS, hSc, hgen⟩ := isPresentableRelativeTo_of_detecting
    (C := (fullSubcomplex C (smallColimitClosure.{w} C G) : SSet.{u})) (fun K hK p => by
      obtain ⟨c, hc, -⟩ := hQ.exists_isColimitCocone hC.1 K hK p
      exact ⟨c, hc⟩)
    (exists_small_homSpace_fullSubcomplex hC.2.1) hκ G₀
    (fun g hg => hQ.isCardinalCompact hC.1 g (hκG ⟨g.1, hg⟩)) detectsInvertible_fullSubcomplex
  exact ⟨h₁, h₂, κ, S, hκ, hS, hSc, hgen⟩

end Generation

end InfinityCat
