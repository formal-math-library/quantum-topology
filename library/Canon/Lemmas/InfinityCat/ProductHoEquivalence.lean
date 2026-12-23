import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Operators.ProductHomotopy
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Maps to a product that are equivalences of homotopy categories

A map from a quasicategory to a product of quasicategories is an equivalence of homotopy
categories as soon as the induced functor to the product of the homotopy categories is one.

## Main results

* `InfinityCat.isEquivalence_pi'_mapHomotopyCategory_π`
* `InfinityCat.isEquivalence_mapHomotopyCategory_pi_lift`,
  `InfinityCat.isEquivalence_pi'_of_isEquivalence_pi_lift`: maps to products.
-/

universe u

open CategoryTheory SSet Simplicial Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {I : Type} {Y : SSet.{u}} {Z : I → SSet.{u}} [∀ i, Quasicategory (Z i)]

/-- The homotopy category of a product of quasicategories is the product of the homotopy
categories. -/
theorem isEquivalence_pi'_mapHomotopyCategory_π :
    (Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (Pi.π Z i))).IsEquivalence := by
  let P := Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (Pi.π Z i))
  have : P.Faithful := ⟨fun {X X'} f g hfg => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨x', rfl⟩ := HomotopyCategory.mk_surjective X'
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    exact Operators.homMk_eq_of_pi fun i => congrFun hfg i⟩
  have : P.Full := ⟨fun {X X'} g => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨x', rfl⟩ := HomotopyCategory.mk_surjective X'
    choose e he using fun i => TwoCells.exists_homMk_eq (E := Z i)
      (x := (Pi.π Z i).app _ x) (y := (Pi.π Z i).app _ x') (g i)
    obtain ⟨E, hE⟩ := Operators.exists_pi_edge e
    refine ⟨HomotopyCategory.homMk E.toTruncated, funext fun i => ?_⟩
    exact (congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) (hE i)).trans (he i)⟩
  have : P.EssSurj := ⟨fun W => by
    choose z hz using fun i => HomotopyCategory.mk_surjective (W i)
    refine ⟨HomotopyCategory.mk (Operators.piSimplex z), ⟨Pi.isoMk fun i => eqToIso ?_⟩⟩
    exact (congrArg (HomotopyCategory.mk (V := (truncation 2).obj (Z i)))
      (Operators.π_piSimplex z i)).trans (hz i)⟩
  exact { }

/-- A map to a product is an equivalence of homotopy categories when its components jointly are. -/
theorem isEquivalence_mapHomotopyCategory_pi_lift (F : ∀ i, Y ⟶ Z i)
    (h : (Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (F i))).IsEquivalence) :
    (mapHomotopyCategory ((truncation 2).map (Pi.lift F))).IsEquivalence := by
  let G := mapHomotopyCategory ((truncation 2).map (Pi.lift F))
  let P := Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (Pi.π Z i))
  have hGP : G ⋙ P = Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (F i)) := by
    refine Functor.pi_ext _ _ fun i => ?_
    have := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (Pi.lift F) (Pi.π Z i))
    rw [Pi.lift_π] at this
    exact this.symm
  have hGP' : (G ⋙ P).IsEquivalence := hGP ▸ h
  have : P.IsEquivalence := isEquivalence_pi'_mapHomotopyCategory_π
  exact Functor.isEquivalence_of_comp_right G P

/-- If a map to a product is an equivalence its components jointly give an equivalence of
homotopy categories. -/
theorem isEquivalence_pi'_of_isEquivalence_pi_lift {F : ∀ i, Y ⟶ Z i}
    (h : IsEquivalence (Pi.lift F)) :
    (Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (F i))).IsEquivalence := by
  have := isEquivalence_pi'_mapHomotopyCategory_π (Z := Z)
  have : (mapHomotopyCategory ((truncation 2).map (Pi.lift F))).IsEquivalence :=
    isEquivalence_hoFunctor_map h
  have e : mapHomotopyCategory ((truncation 2).map (Pi.lift F)) ⋙
      Functor.pi' (fun i => mapHomotopyCategory ((truncation 2).map (Pi.π Z i))) =
        Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (F i)) := by
    refine Functor.pi_ext _ _ fun i => ?_
    have := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (Pi.lift F) (Pi.π Z i))
    rw [Pi.lift_π] at this
    exact this.symm
  rw [← e]
  infer_instance

end InfinityCat
