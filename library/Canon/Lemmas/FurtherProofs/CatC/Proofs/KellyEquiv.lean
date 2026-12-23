/-
Kelly products and linear equivalences.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.RightExact
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Kelly products and linear equivalences

A Kelly product may be replaced along linear equivalences of its factors and of its target.

## Main results

* `FurtherProofs.CatC.IsKelly.of_isEquivalence`
-/

open CategoryTheory CategoryTheory.Limits

universe u u₁ u₂ u₃ w

namespace FurtherProofs.CatC

section Rex

variable {C : Type u₁} [Category.{0} C] [Preadditive C] [Linear ℂ C] {D : Type u₂} [Category.{0} D]
  [Preadditive D] [Linear ℂ D] {E : Type u₃} [Category.{0} E] [Preadditive E] [Linear ℂ E]

/-- Linear equivalences are right exact. -/
theorem IsRex.of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear ℂ] : IsRex F :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Inverses of linear equivalences are right exact. -/
theorem IsRex.inv (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear ℂ] : IsRex F.inv :=
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  have : F.asEquivalence.functor.Linear ℂ := inferInstanceAs (F.Linear ℂ)
  have := F.asEquivalence.inverse_additive
  ⟨this, inferInstanceAs (F.asEquivalence.inverse.Linear ℂ), inferInstance⟩

/-- A fully faithful functor to a linear category gives a linear structure. -/
theorem exists_linear {C : Type u₁} [Category.{0} C] (F : C ⥤ D) [F.Full] [F.Faithful] :
    ∃ (_ : Preadditive C) (_ : Linear ℂ C), F.Additive ∧ F.Linear ℂ := by
  let h := Functor.FullyFaithful.ofFullyFaithful F
  let : Preadditive C := .ofFullyFaithful h
  have hF : F.Additive := h.additive_ofFullyFaithful
  let (X Y : C) : SMul ℂ (X ⟶ Y) := ⟨fun z f => h.preimage (z • F.map f)⟩
  have hs {X Y : C} (z : ℂ) (f : X ⟶ Y) : F.map (z • f) = z • F.map f := h.map_preimage _
  let : Linear ℂ C :=
    { homModule := fun X Y => Function.Injective.module ℂ F.mapAddHom F.map_injective hs
      smul_comp := fun X Y Z z f g => F.map_injective (by
        rw [F.map_comp, hs, Linear.smul_comp, ← F.map_comp]
        exact (hs _ _).symm)
      comp_smul := fun X Y Z f z g => F.map_injective (by
        rw [F.map_comp, hs, Linear.comp_smul, ← F.map_comp]
        exact (hs _ _).symm) }
  exact ⟨_, this, hF, ⟨fun f z => hs z f⟩⟩

end Rex

variable {ι : Type w} {A : ι → Type u₁} [∀ i, Category.{0} (A i)] {B : ι → Type u₂}
  [∀ i, Category.{0} (B i)] {S : Set ι} (e : ∀ i, B i ⥤ A i) [∀ i, (e i).IsEquivalence]

/-- A slot passes along equivalences of the factors. -/
theorem IsSlot.pi {i : ι} {φ : B i ⥤ ∀ j, B j} (hφ : IsSlot i φ) :
    IsSlot i ((e i).inv ⋙ φ ⋙ Functor.pi e) where
  eval := hφ.eval.map fun a => NatIso.ofComponents
    (fun x => (e i).mapIso (a.app _) ≪≫ (e i).asEquivalence.counitIso.app x) fun {x y} f => by
      have h := congrArg (e i).map (a.hom.naturality ((e i).inv.map f))
      simp only [Functor.map_comp] at h
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((e i).asEquivalence.counitIso.hom.naturality f)).trans (Category.assoc _ _ _).symm)))
  const j hj := by
    obtain ⟨b, ⟨a⟩⟩ := hφ.const j hj
    exact ⟨(e j).obj b, ⟨NatIso.ofComponents (fun x => (e j).mapIso (a.app _)) fun {x y} f =>
      ((e j).map_comp _ _).symm.trans ((congrArg (e j).map (a.hom.naturality _)).trans
        ((congrArg (e j).map (Category.comp_id _)).trans (Category.comp_id _).symm))⟩⟩

variable [∀ i, Preadditive (A i)] [∀ i, Linear ℂ (A i)] [∀ i, Preadditive (B i)]
  [∀ i, Linear ℂ (B i)] [∀ i, (e i).Additive] [∀ i, (e i).Linear ℂ]

/-- Functors of several variables pass along linear equivalences of the factors. -/
theorem IsMultiRex.pi_comp_of_isEquivalence {E : Type u₃} [Category.{0} E] [Preadditive E]
    [Linear ℂ E] {T : (∀ i, A i) ⥤ E} (hT : IsMultiRex S T) :
    IsMultiRex S (Functor.pi e ⋙ T) where
  isRex i hi φ hφ := ((IsRex.of_isEquivalence (e i)).comp (hT.isRex i hi _ (hφ.pi e))).of_iso
    (Functor.isoWhiskerRight (e i).asEquivalence.unitIso.symm (φ ⋙ Functor.pi e ⋙ T))
  isIso_map f hf := hT.isIso_map _ fun i hi => by
    have := hf i hi
    exact inferInstanceAs (IsIso ((e i).map (f i)))

/-- Kelly products pass along linear equivalences of the factors and of the target. -/
theorem IsKelly.of_isEquivalence {K : Type u₃} [Category.{0} K] [Preadditive K] [Linear ℂ K]
    {L : Type u} [Category.{0} L] [Preadditive L] [Linear ℂ L] {q : (∀ i, A i) ⥤ K}
    (hq : IsKelly S q) (E : L ⥤ K) [E.IsEquivalence] [E.Additive] [E.Linear ℂ] :
    IsKelly S (Functor.pi e ⋙ q ⋙ E.inv) where
  isMultiRex := by
    refine IsMultiRex.pi_comp_of_isEquivalence e ⟨fun i hi φ hφ =>
      (hq.isMultiRex.isRex i hi φ hφ).comp (IsRex.inv E), fun f hf => ?_⟩
    have := hq.isMultiRex.isIso_map f hf
    exact inferInstanceAs (IsIso (E.inv.map (q.map f)))
  existsUnique {X _ _ _ G G'} hG hG' η := by
    have h₁ := (Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft K L X).obj E.inv)).map_bijective G G'
    have h₂ := (Function.bijective_iff_existsUnique _).2
      (hq.existsUnique ((IsRex.inv E).comp hG) ((IsRex.inv E).comp hG'))
    have h₃ := (Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ X).obj (Functor.pi e))).map_bijective (q ⋙ E.inv ⋙ G)
        (q ⋙ E.inv ⋙ G')
    exact (h₃.comp (h₂.comp h₁)).existsUnique η
  exists_extension {X _ _ _ _ T} hT := by
    have (i : ι) := (IsRex.inv (e i)).additive
    have (i : ι) := (IsRex.inv (e i)).linear
    obtain ⟨G, hG, ⟨a⟩⟩ := hq.exists_extension
      (IsMultiRex.pi_comp_of_isEquivalence (fun i => (e i).inv) hT)
    exact ⟨E ⋙ G, (IsRex.of_isEquivalence E).comp hG,
      ⟨Functor.isoWhiskerLeft (Functor.pi e ⋙ q)
          (Functor.isoWhiskerRight E.asEquivalence.counitIso G) ≪≫
        Functor.isoWhiskerLeft (Functor.pi e) a ≪≫ Functor.isoWhiskerRight
          (Equivalence.pi fun i => (e i).asEquivalence).unitIso.symm T⟩⟩

end FurtherProofs.CatC
