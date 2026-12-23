/-
Every Kirby tangle has a normal form.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Soundness

/-!
# Existence of normal forms

Every Kirby tangle is the Kirby tangle of a normal form: a dotted unknot around some strands is a
standing handle whose left foot is joined to these strands by maxima.

## Main results

* `FurtherNotions.KirbyHandles.NormalForm.exists_toHom`: every diagram has a normal form.
* `FurtherNotions.KirbyHandles.NormalForm.toHom_surjective`: every Kirby tangle has one.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles

open AdjoinedStates Undotted Kirby Kirby.KirbyTangleCat

namespace NormalForm

/-- A dotted unknot is a standing handle joined to the strands below it. -/
theorem ringAt_eq (A : KirbyTangleCat) : ringAt A =
    (𝟙 A ≫ (ρ_ A).inv ≫ A ◁ standing A) ≫ (α_ A A A).inv ≫ capAt A ▷ A ≫ (λ_ A).hom := by
  calc _ = (ρ_ A).inv ≫ (A ◁ cupAt A ≫ (α_ A A A).inv ≫ capAt A ▷ A) ≫ (λ_ A).hom ≫
        ringAt A := by
        rw [cupAt_capAt]
        simp
    _ = (ρ_ A).inv ≫ A ◁ cupAt A ≫ (α_ A A A).inv ≫
        (capAt A ▷ A ≫ 𝟙_ KirbyTangleCat ◁ ringAt A) ≫ (λ_ A).hom := by monoidal
    _ = _ := by
        rw [← whisker_exchange, standing]
        monoidal

/-- Every diagram of a Kirby tangle has a normal form. -/
theorem exists_toHom {a b : ℕ} (f : KirbyDiagram a b) :
    ∃ x : NormalForm a b, x.toHom = homMk f := by
  change ∃ x : NormalForm a b, formHom x = homMk f
  induction f with
  | id a => exact ⟨Form.ofHom (𝟙 _), formHom_ofHom _⟩
  | comp f g hf hg =>
    obtain ⟨x, hx⟩ := hf
    obtain ⟨y, hy⟩ := hg
    exact ⟨x.comp y, by rw [formHom_comp, hx, hy]; rfl⟩
  | @tensor a b c d f g hf hg =>
    obtain ⟨x, hx⟩ := hf
    obtain ⟨y, hy⟩ := hg
    refine ⟨(((Form.ofHom (β_ (Undotted.bundle a) (Undotted.bundle c)).hom).comp
      (x.whiskerLeft _)).post (β_ _ _).inv).comp (y.whiskerLeft _), ?_⟩
    rw [formHom_comp, formHom_post, formHom_comp, formHom_ofHom, formHom_whiskerLeft,
      formHom_whiskerLeft, hx, hy]
    change (_ ≫ (β_ (KirbyTangleCat.mk b) (KirbyTangleCat.mk c)).inv) ≫ _ = homMk f ⊗ₘ homMk g
    rw [tensorHom_def]
    refine congrArg (· ≫ KirbyTangleCat.mk b ◁ homMk g) ?_
    exact (Iso.comp_inv_eq _).mpr (BraidedCategory.braiding_naturality_left (homMk f) _).symm
  | crossing a b =>
    exact ⟨Form.ofHom (β_ (Undotted.bundle a) (Undotted.bundle b)).hom, formHom_ofHom _⟩
  | crossingInv a b =>
    exact ⟨Form.ofHom (β_ (Undotted.bundle a) (Undotted.bundle b)).inv, formHom_ofHom _⟩
  | cup => exact ⟨Form.ofHom Undotted.cupOne, formHom_ofHom _⟩
  | cap => exact ⟨Form.ofHom Undotted.capOne, formHom_ofHom _⟩
  | ring n =>
    refine ⟨((Form.ofHom (𝟙 (Undotted.bundle n))).attach (feet n)).post ((α_ _ _ _).inv ≫
      maxima n ▷ Undotted.bundle n ≫ (λ_ _).hom), ?_⟩
    rw [formHom_post, formHom_attach, formHom_feet, formHom_ofHom, Functor.map_comp,
      Functor.map_comp, toKirby_associator_inv, toKirby_whiskerRight, toKirby_maxima,
      toKirby_leftUnitor]
    exact (ringAt_eq (KirbyTangleCat.mk n)).symm

/-- **Every Kirby tangle has a normal form.** -/
theorem toHom_surjective {a b : ℕ} : Function.Surjective (toHom (a := a) (b := b)) := fun f => by
  obtain ⟨f, rfl⟩ := homMk_surjective f
  exact exists_toHom f

end NormalForm

end FurtherNotions.KirbyHandles
