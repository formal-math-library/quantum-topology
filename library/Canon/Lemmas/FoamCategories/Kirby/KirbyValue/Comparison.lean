/-
Comparison of Kirby-coloured homologies through their values at halves of the Kirby colour.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorCocones

/-!
# Comparison of Kirby-coloured homologies

Two degreewise colimits of values at the Kirby colour agree when their values at tuples of halves
agree along a bijection of the parities.  With the comparison of values at halves by cable
cocones, this reduces invariance to isomorphisms of cable homologies that carry cocones to
cocones.

## Main results

* `FoamCat.KirbyColour.nonempty_iso_of_partsValue`: comparison through the halves.
* `FoamCat.KirbyColour.nonempty_iso_of_natIso`: isomorphic functors have isomorphic homologies.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {n n' : ℕ} {k : Type} [Field k] [CharZero k] {Φ : MultilinearFunctor k n}
  {Φ' : MultilinearFunctor k n'}
  {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
  {Ψ' : (Fin n' → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
  {H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- **Comparison through the halves**: values that agree at tuples of halves along a bijection of
parities give isomorphic homologies. -/
theorem nonempty_iso_of_partsValue (hΨ : IsColourExtension Φ.toFunctor Ψ)
    (hΨ' : IsColourExtension Φ'.toFunctor Ψ')
    (hH : ∀ p, Nonempty (H p ≅ Ψ.obj (fun _ => kirbyColour k) p))
    (hH' : ∀ p, Nonempty (H' p ≅ Ψ'.obj (fun _ => kirbyColour k) p)) (p : ℤ × ℤ)
    (σ : (Fin n → Fin 2) ≃ (Fin n' → Fin 2))
    (e : ∀ a, Nonempty ((Ψ ⋙ GradedObject.eval p).obj (fun l => kirbyColourPart k (a l)) ≅
      (Ψ' ⋙ GradedObject.eval p).obj (fun l => kirbyColourPart k (σ a l)))) :
    Nonempty (H p ≅ H' p) := by
  obtain ⟨i⟩ := hH p
  obtain ⟨i'⟩ := hH' p
  let j := biproduct.uniqueUpToIso _ (isBilimitOfTotal (halvesBicone hΨ p) (sum_halvesBicone hΨ p))
  let j' := biproduct.uniqueUpToIso _
    (isBilimitOfTotal (halvesBicone hΨ' p) (sum_halvesBicone hΨ' p))
  exact ⟨i ≪≫ j ≪≫ biproduct.whiskerEquiv σ (fun a => (e a).some.symm) ≪≫ j'.symm ≪≫ i'.symm⟩

/-- **Isomorphic functors have isomorphic homologies at the Kirby colour.** -/
theorem nonempty_iso_of_natIso {Φ' : MultilinearFunctor k n}
    {Ψ' : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) (hΨ' : IsColourExtension Φ'.toFunctor Ψ')
    (hH : ∀ p, Nonempty (H p ≅ Ψ.obj (fun _ => kirbyColour k) p))
    (hH' : ∀ p, Nonempty (H' p ≅ Ψ'.obj (fun _ => kirbyColour k) p))
    (α : Φ.toFunctor ≅ Φ'.toFunctor) (p : ℤ × ℤ) : Nonempty (H p ≅ H' p) := by
  refine nonempty_iso_of_partsValue hΨ hΨ' hH hH' p (Equiv.refl _) fun a => ?_
  let e : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k (fun l => (a l).val) r) p ≅
      Φ'.toFunctor.obj (cablePowers k (fun l => (a l).val) r) p :=
    fun r => (GradedObject.eval p).mapIso (α.app _)
  refine nonempty_partsValue_iso_of_cocones hΨ hΨ' p p _ _ (Equiv.refl _) e fun Z g => ?_
  have nat : ∀ {X Y} (f : X ⟶ Y), Φ.toFunctor.map f p ≫ α.hom.app Y p =
      α.hom.app X p ≫ Φ'.toFunctor.map f p := fun f => congrFun (α.hom.naturality f) p
  have key : ∀ {r r'} (f : cablePowers k (fun l => (a l).val) r ⟶
      cablePowers k (fun l => (a l).val) r'),
      Φ.toFunctor.map f p ≫ (e r').hom ≫ g r' = (e r).hom ≫ g r ↔
        Φ'.toFunctor.map f p ≫ g r' = g r := fun {r r'} f =>
    ⟨fun h => (cancel_epi (e r).hom).1 (((Category.assoc _ _ _).symm.trans
      (congrArg (CategoryStruct.comp · _) (nat f).symm)).trans ((Category.assoc _ _ _).trans h)),
    fun h => ((Category.assoc _ _ _).symm.trans (congrArg (CategoryStruct.comp · _) (nat f))).trans
      ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) h))⟩
  exact ⟨fun hg => ⟨fun r l a b h => (key _).1 (hg.crossing r l a b h),
      fun r r' l h => (key _).1 (hg.raise r r' l h)⟩,
    fun hg => ⟨fun r l a b h => (key _).2 (hg.crossing r l a b h),
      fun r r' l h => (key _).2 (hg.raise r r' l h)⟩⟩

end FoamCat.KirbyColour

end
