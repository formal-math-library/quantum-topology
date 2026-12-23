/-
Transformations extend along dense homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Equivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Extension

/-!
# Transformations along dense homomorphisms

Let `J` be a homomorphism of bicategories whose values cover all objects, and whose values at
1-morphisms have all 1-morphisms between values as retracts. A transformation along `J` that is
natural for all 2-morphisms between values comes from a transformation, which is an equivalence if
the given one is. Along a local equivalence this holds for all transformations.

## Main results

* `FurtherProofs.EmergentFermions.exists_trans_of_dense`: the extension.
* `FurtherProofs.EmergentFermions.exists_equivalence_of_dense`: equivalences.
* `FurtherProofs.EmergentFermions.exists_equivalence_of_localEquivalence`: local equivalences.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {A : Type u₃} [Bicategory.{w₃, v₃} A] {M : Type u₁} [Bicategory.{w₁, v₁} M]
  {N : Type u₂} [Bicategory.{w₂, v₂} N] [∀ a b : N, Preadditive (a ⟶ b)] (k : Type w) [Field k]
  [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N] {J : A ⥤ᵖ M} {F F' : M ⥤ᵖ N}
  (hR : ∀ X, ∃ c : ObjectCover J.obj X, c.Splits F ∧ c.Splits F')
  (hN : ∀ a b : N, IsIdempotentComplete (a ⟶ b)) [∀ a b : N, HasFiniteBiproducts (a ⟶ b)]

include k hR hN

/-- Transformations extend along dense homomorphisms. -/
theorem exists_trans_of_dense (t : J.comp F ⟶ J.comp F')
    (hJ : ∀ {a b : A} (x : J.obj a ⟶ J.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (J.map f)))
    (ht : ∀ {a b : A} {f g : a ⟶ b} (η : J.map f ⟶ J.map g),
      F.map₂ η ▷ t.app b ≫ (t.naturality g).hom = (t.naturality f).hom ≫ t.app a ◁ F'.map₂ η) :
    ∃ θ : F ⟶ F', Nonempty (Iso (C := J.comp F ⟶ J.comp F') (preWhisker J θ) t) := by
  obtain ⟨s, e, he⟩ := exists_squares_of_retract t hJ ht
  obtain ⟨θ, e', he'⟩ := s.exists_extension k hR hN
  let u (a : A) : F.obj (J.obj a) ⟶ F'.obj (J.obj a) := t.app a
  let n {a b : A} (f : a ⟶ b) : F.map (J.map f) ≫ u b ≅ u a ≫ F'.map (J.map f) := t.naturality f
  let e₀ (a : A) : s.app a ≅ u a := e a
  have he₀ {a b : A} (f : a ⟶ b) : F.map (J.map f) ◁ (e₀ b).hom ≫ (n f).hom =
      (s.naturality (J.map f)).hom ≫ (e₀ a).hom ▷ F'.map (J.map f) := he f
  have h {a b : A} (f : a ⟶ b) : F.map (J.map f) ◁ ((e' b).hom ≫ (e₀ b).hom) ≫ (n f).hom =
      (θ.naturality (J.map f)).hom ≫ ((e' a).hom ≫ (e₀ a).hom) ▷ F'.map (J.map f) := by
    rw [Bicategory.whiskerLeft_comp, Category.assoc, he₀, reassoc_of% (he' (J.map f)),
      comp_whiskerRight]
  exact ⟨θ, ⟨isoMk (θ := t) (η := preWhisker J θ) (fun a => e' a ≪≫ e a) h⟩⟩

/-- Equivalences of homomorphisms extend along dense homomorphisms. -/
theorem exists_equivalence_of_dense (t : J.comp F ⟶ J.comp F')
    (hJ : ∀ {a b : A} (x : J.obj a ⟶ J.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (J.map f)))
    (ht : ∀ {a b : A} {f g : a ⟶ b} (η : J.map f ⟶ J.map g),
      F.map₂ η ▷ t.app b ≫ (t.naturality g).hom = (t.naturality f).hom ≫ t.app a ◁ F'.map₂ η)
    (he : ∀ a, Bicategory.IsEquivalence (t.app a)) :
    ∃ θ : Bicategory.Equivalence F F',
      Nonempty (Iso (C := J.comp F ⟶ J.comp F') (preWhisker J θ.hom) t) := by
  obtain ⟨θ, ⟨m⟩⟩ := exists_trans_of_dense k hR hN t hJ ht
  have h (a : A) : Bicategory.IsEquivalence (θ.app (J.obj a)) :=
    IsEquivalence.of_iso (MonoidalBicategory.modIso m a).symm (he a)
  obtain ⟨κ, ⟨u⟩, ⟨c⟩⟩ := isEquivalence_of_app θ (isEquivalence_app_of_cover k hR hN θ h)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c, ⟨m⟩⟩

/-- Equivalences of homomorphisms extend along local equivalences whose values cover. -/
theorem exists_equivalence_of_localEquivalence [∀ a b : A, (J.mapFunctor a b).IsEquivalence]
    (t : J.comp F ⟶ J.comp F') (he : ∀ a, Bicategory.IsEquivalence (t.app a)) :
    ∃ θ : Bicategory.Equivalence F F',
      Nonempty (Iso (C := J.comp F ⟶ J.comp F') (preWhisker J θ.hom) t) := by
  refine exists_equivalence_of_dense k hR hN t (fun {a b} x => ?_) (fun {a b f g} η => ?_) he
  · let e : J.map ((J.mapFunctor a b).objPreimage x) ≅ x := (J.mapFunctor a b).objObjPreimageIso x
    exact ⟨_, ⟨Retract.ofIso e.symm⟩⟩
  · obtain ⟨κ, hκ⟩ := (J.mapFunctor a b).map_surjective η
    rw [← show J.map₂ κ = η from hκ]
    exact t.naturality_naturality κ

end FurtherProofs.EmergentFermions

end
