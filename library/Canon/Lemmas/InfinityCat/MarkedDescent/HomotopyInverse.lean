import Canon.Lemmas.InfinityCat.MarkedDescent.Slices
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# Descent along homotopy inverses over the base

CoCartesian sections descend along a map with a homotopy inverse, the homotopies being constant
over the base of the sections.  So descent along a pulled back map `a ↦ a ×_B K` depends on `a`
only up to homotopy equivalence over `B`.

## Main results

* `InfinityCat.MarkedPair.descends_of_homotopyInverse`
* `InfinityCat.MarkedPair.descends_toBase_iff_of_homotopyInverse`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MappingFamily (family toBase toFamily toFamily_comp range_lift_le_family)

namespace InfinityCat

namespace MappingFamily

variable {A A' B K : SSet.{u}} {a : A ⟶ B} {a' : A' ⟶ B} (pr : K ⟶ B)

/-- The pullback of a map over `B`. -/
noncomputable def pullMap (r : A' ⟶ A) (hr : r ≫ a = a') :
    (family a' pr : SSet.{u}) ⟶ family a pr :=
  Subcomplex.lift (lift (toFamily a' pr ≫ r) (toBase a' pr))
    (range_lift_le_family a pr (by rw [Category.assoc, hr, toFamily_comp]))

/-- The pullback of a homotopy over `B`. -/
noncomputable def pullHomotopy (H : A' ⊗ Δ[1] ⟶ A) (hH : H ≫ a = fst _ _ ≫ a') :
    (family a' pr : SSet.{u}) ⊗ Δ[1] ⟶ family a pr :=
  Subcomplex.lift (lift ((toFamily a' pr ▷ Δ[1]) ≫ H) (fst _ _ ≫ toBase a' pr))
    (range_lift_le_family a pr (by
      ext d x
      refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
        ((toFamily a' pr ▷ Δ[1]).app d x)) ?_
      exact x.1.2))

/-- The pullback of a map over `B` is over the base. -/
theorem pullMap_toBase (r : A' ⟶ A) (hr : r ≫ a = a') :
    pullMap pr r hr ≫ toBase a pr = toBase a' pr :=
  rfl

end MappingFamily

namespace MarkedPair

variable {X S B K : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} [Quasicategory S]

/-- **Sections descend along a map with a homotopy inverse over the base.** -/
theorem descends_of_homotopyInverse (hq : InnerFibration q) (r : B ⟶ K) (s : K ⟶ B)
    (hsv : s ≫ r ≫ v = v) (H : K ⊗ Δ[1] ⟶ K) (hH : H ≫ v = fst _ _ ≫ v) (h₀ : ι₀ ≫ H = 𝟙 K)
    (h₁ : ι₁ ≫ H = s ≫ r) (H' : B ⊗ Δ[1] ⟶ B) (hH' : H' ≫ r ≫ v = fst _ _ ≫ r ≫ v)
    (h₀' : ι₀ ≫ H' = 𝟙 B) (h₁' : ι₁ ≫ H' = r ≫ s) : Descends q v r := by
  have := quasicategory_sectionsOver hq v
  have := quasicategory_sectionsOver hq (r ≫ v)
  refine ⟨inferInstance, inferInstance, restriction q s hsv, ?_, ?_⟩
  · rw [restriction_comp (rfl : r ≫ v = r ≫ v) hsv]
    have h := areNaturallyEquivalent_restriction hq H hH h₀ h₁ (Category.id_comp v)
      ((Category.assoc _ _ _).trans hsv)
    rw [restriction_id] at h
    exact h
  · rw [restriction_comp hsv rfl]
    have h := areNaturallyEquivalent_restriction hq H' hH' h₀' h₁' (Category.id_comp _)
      (by rw [Category.assoc, hsv])
    rw [restriction_id] at h
    exact h.symm

open MappingFamily in
/-- Descent along the pullback of a map is descent along that of a map homotopy equivalent to it
over the target. -/
theorem descends_toBase_iff_of_homotopyInverse (hq : InnerFibration q) {A A' P : SSet.{u}}
    {a : A ⟶ P} {a' : A' ⟶ P} (pr : K ⟶ P) (r : A' ⟶ A) (hr : r ≫ a = a') (s : A ⟶ A')
    (hs : s ≫ a' = a) (H : A ⊗ Δ[1] ⟶ A) (hH : H ≫ a = fst _ _ ≫ a) (h₀ : ι₀ ≫ H = 𝟙 A)
    (h₁ : ι₁ ≫ H = s ≫ r) (H' : A' ⊗ Δ[1] ⟶ A') (hH' : H' ≫ a' = fst _ _ ≫ a')
    (h₀' : ι₀ ≫ H' = 𝟙 A') (h₁' : ι₁ ≫ H' = r ≫ s) :
    Descends q v (toBase a pr) ↔ Descends q v (toBase a' pr) := by
  suffices key : ∀ {A A' : SSet.{u}} {a : A ⟶ P} {a' : A' ⟶ P} (r : A' ⟶ A) (hr : r ≫ a = a')
      (s : A ⟶ A') (_ : s ≫ a' = a) (H : A ⊗ Δ[1] ⟶ A) (_ : H ≫ a = fst _ _ ≫ a)
      (_ : ι₀ ≫ H = 𝟙 A) (_ : ι₁ ≫ H = s ≫ r) (H' : A' ⊗ Δ[1] ⟶ A')
      (_ : H' ≫ a' = fst _ _ ≫ a') (_ : ι₀ ≫ H' = 𝟙 A') (_ : ι₁ ≫ H' = r ≫ s),
      Descends q v (toBase a pr) → Descends q v (toBase a' pr) from
    ⟨key r hr s hs H hH h₀ h₁ H' hH' h₀' h₁', key s hs r hr H' hH' h₀' h₁' H hH h₀ h₁⟩
  intro A A' a a' r hr s hs H hH h₀ h₁ H' hH' h₀' h₁' h
  rw [← pullMap_toBase pr r hr]
  refine h.comp (descends_of_homotopyInverse hq _ (pullMap pr s hs) ?_
    (pullHomotopy pr H hH) ?_ ?_ ?_ (pullHomotopy pr H' hH') ?_ ?_ ?_)
  · rfl
  · rfl
  · ext d x
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) x.1.1
  · ext d x
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x.1.1
  · rfl
  · ext d x
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀' d) x.1.1
  · ext d x
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁' d) x.1.1

end MarkedPair

end InfinityCat
