/-
Kelly products and functors with small targets.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyEquiv
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyFubini

/-!
# Functors of several variables with small targets

A small linear category is equivalent to one in the next universe. So the universal properties of
Kelly products hold for functors to small categories as well.

## Main results

* `FurtherProofs.CatC.existsUnique_whiskerLeft_pi_small`: restriction along Kelly products of
  disjoint groups of variables is fully faithful.
* `FurtherProofs.CatC.exists_extension_pi_small`: it is essentially surjective.
-/

open CategoryTheory CategoryTheory.Limits

namespace FurtherProofs.CatC

variable {E : Type} [SmallCategory E] [Preadditive E] [Linear ℂ E]

variable (E) in
/-- A small linear category is equivalent to one in the next universe. -/
theorem exists_isRex_lift :
    ∃ (E' : Type 1) (_ : Category.{0} E') (_ : Preadditive E') (_ : Linear ℂ E') (e : E ≌ E'),
      IsRex e.functor ∧ IsRex e.inverse := by
  let U : InducedCategory E (ULift.down : ULift.{1} E → E) ⥤ E := inducedFunctor _
  have : U.EssSurj := ⟨fun x => ⟨⟨x⟩, ⟨Iso.refl x⟩⟩⟩
  have : U.IsEquivalence := {}
  exact ⟨_, inferInstance, inferInstance, inferInstance, U.asEquivalence.symm, IsRex.inv U,
    IsRex.of_isEquivalence U⟩

variable {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)] [∀ i, Preadditive (A i)]
  [∀ i, Linear ℂ (A i)] [∀ i, HasFiniteColimits (A i)] {κ : Type} [Finite κ] {K : κ → Type}
  [∀ l, SmallCategory (K l)] [∀ l, Preadditive (K l)] [∀ l, Linear ℂ (K l)]
  [∀ l, HasFiniteColimits (K l)] {S : κ → Set ι} {q : ∀ l, (∀ i, A i) ⥤ K l}

/-- Restriction along Kelly products of disjoint groups of variables is fully faithful. -/
theorem existsUnique_whiskerLeft_pi_small (hS : Pairwise fun l l' => Disjoint (S l) (S l'))
    (hq : ∀ l, IsKelly (S l) (q l)) {R : Set κ} {T T' : (∀ l, K l) ⥤ E} (hT : IsMultiRex R T)
    (hT' : IsMultiRex R T') (η : Functor.pi' q ⋙ T ⟶ Functor.pi' q ⋙ T') :
    ∃! θ : T ⟶ T', Functor.whiskerLeft (Functor.pi' q) θ = η := by
  obtain ⟨E', _, _, _, e, he, -⟩ := exists_isRex_lift E
  have inj {C : Type} [SmallCategory C] {F F' : C ⥤ E} {θ θ' : F ⟶ F'}
      (h : Functor.whiskerRight θ e.functor = Functor.whiskerRight θ' e.functor) : θ = θ' :=
    ((Functor.whiskeringRight C E E').obj e.functor).map_injective h
  obtain ⟨θ, h, h'⟩ := existsUnique_whiskerLeft_pi hS hq (hT.comp he) (hT'.comp he)
    (Functor.whiskerRight η e.functor)
  obtain ⟨θ, rfl⟩ := ((Functor.whiskeringRight _ E E').obj e.functor).map_surjective θ
  exact ⟨θ, inj h, fun θ' hθ' => inj (h' _ (congrArg (Functor.whiskerRight · e.functor) hθ'))⟩

/-- Restriction along Kelly products of disjoint groups of variables is essentially
surjective. -/
theorem exists_extension_pi_small [HasFiniteColimits E]
    (hS : Pairwise fun l l' => Disjoint (S l) (S l')) (hq : ∀ l, IsKelly (S l) (q l)) {R : Set κ}
    {T : (∀ i, A i) ⥤ E} (hT : IsMultiRex (⋃ l ∈ R, S l) T) :
    ∃ G : (∀ l, K l) ⥤ E, IsMultiRex R G ∧ Nonempty (Functor.pi' q ⋙ G ≅ T) := by
  obtain ⟨E', _, _, _, e, he, he'⟩ := exists_isRex_lift E
  have : HasFiniteColimits E' :=
    ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩
  obtain ⟨G, hG, ⟨i⟩⟩ := exists_extension_pi hS hq (hT.comp he)
  exact ⟨G ⋙ e.inverse, hG.comp he',
    ⟨Functor.isoWhiskerRight i e.inverse ≪≫ Functor.isoWhiskerLeft T e.unitIso.symm⟩⟩

end FurtherProofs.CatC
