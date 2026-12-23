import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Sets that detect zero objects detect invertible edges

When the homotopy category of a quasicategory is triangulated, a set of objects, closed under
desuspension up to isomorphism, outside of whose reach only the zero objects lie detects
invertible edges: the cone of an edge with bijective composition on the maps out of the set is zero.

## Main results

* `InfinityCat.detectsInvertible_of_isZero`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial Limits Pretriangulated

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- A set of objects that detects zero objects of the triangulated homotopy category detects
invertible edges. -/
theorem detectsInvertible_of_isZero [HasZeroObject ((truncation 2).obj C).HomotopyCategory]
    [HasShift ((truncation 2).obj C).HomotopyCategory ℤ]
    [Preadditive ((truncation 2).obj C).HomotopyCategory]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj C).HomotopyCategory] (S : Set (C _⦋0⦌))
    (hshift : ∀ s ∈ S, ∃ t ∈ S, Nonempty
      ((Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) t)⟦(1 : ℤ)⟧ ≅
        Truncated.HomotopyCategory.mk s))
    (horth : ∀ Z : ((truncation 2).obj C).HomotopyCategory,
      (∀ s ∈ S, ∀ f : Truncated.HomotopyCategory.mk s ⟶ Z, f = 0) → IsZero Z) :
    DetectsInvertible S := by
  intro a b e he
  let u : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) a ⟶
    Truncated.HomotopyCategory.mk b := edgeClass e
  have hinj : ∀ s ∈ S, ∀ g : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) s ⟶
      Truncated.HomotopyCategory.mk a, g ≫ u = 0 → g = 0 := fun s hs g hg => by
    obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨q, hq⟩ := TwoCells.exists_homMk_eq (E := C)
      (0 : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) s ⟶
        Truncated.HomotopyCategory.mk a)
    exact (edgeClass_eq_of_solvesBoxes e (he s hs) p q
      (hg.trans (zero_comp.symm.trans (congrArg (· ≫ u) hq.symm)))).trans hq
  have hsurj : ∀ s ∈ S, ∀ h : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) s ⟶
      Truncated.HomotopyCategory.mk b, ∃ g, g ≫ u = h := fun s hs h => by
    obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq h
    obtain ⟨q, hq⟩ := exists_lift_of_solvesBoxes e (he s hs) p
    exact ⟨_, hq⟩
  obtain ⟨Z, m, δ, hT⟩ := distinguished_cocone_triangle u
  have hZ : IsZero Z := horth Z fun s hs f => by
    obtain ⟨t, ht, ⟨i⟩⟩ := hshift s hs
    let g := (shiftFunctor ((truncation 2).obj C).HomotopyCategory (1 : ℤ)).preimage
      (i.hom ≫ f ≫ δ)
    have hg : g ≫ u = 0 := (shiftFunctor _ (1 : ℤ)).map_injective (by
      rw [Functor.map_comp, Functor.map_preimage, Functor.map_zero, Category.assoc,
        Category.assoc, show δ ≫ u⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT,
        comp_zero, comp_zero])
    have hfδ : f ≫ δ = 0 := by
      have h := Functor.map_preimage (shiftFunctor ((truncation 2).obj C).HomotopyCategory (1 : ℤ))
        (i.hom ≫ f ≫ δ)
      rw [show (shiftFunctor ((truncation 2).obj C).HomotopyCategory (1 : ℤ)).map g = 0 by
        rw [hinj t ht g hg, Functor.map_zero]] at h
      rw [← cancel_epi i.hom, ← h, comp_zero]
    obtain ⟨h, rfl⟩ := Triangle.coyoneda_exact₃ _ hT f hfδ
    obtain ⟨g', rfl⟩ := hsurj s hs h
    change (g' ≫ u) ≫ m = 0
    rw [Category.assoc, show u ≫ m = 0 from comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
  have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e this
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
