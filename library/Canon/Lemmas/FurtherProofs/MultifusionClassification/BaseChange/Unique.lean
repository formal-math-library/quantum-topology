/-
Base changes of linear Gray categories are unique up to weak equivalence.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Composite
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Generates
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Universal
import Canon.Lemmas.FieldTheoryResults.Spherical.Elbows.ImageAdjunctions

/-!
# Uniqueness of base changes

Let `Φ` be a base change along `t` and `Ψ` a strict functor such that `Φ` followed by `Ψ` is a base
change too. On the 2-morphisms between values of `Φ` into multiples by universal arrows, `Ψ` is
bijective. If the coefficients have duals, all 2-morphisms between multiples are of this form, so
`Ψ` is an equivalence on the 1-morphisms between values, and a weak equivalence.

* `FurtherProofs.MultifusionClassification.IsBaseChange.isEquivalence_map_of_comp`: equivalences
  on the 1-morphisms between values.
* `FurtherProofs.MultifusionClassification.IsBaseChange.isWeakEquivalence_of_comp`: two base
  changes differ by a weak equivalence.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion LinearTwoCat ShortProofs.HigherFusion.WittBimodule Limits TensorCat

namespace FurtherProofs.MultifusionClassification

/-- A functor is bijective on the morphisms between two retracts if it is on the morphisms between
the objects. -/
theorem map_bijective_of_retract {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (G : A ⥤ B) {x y x' y' : A} (r : Retract x x') (s : Retract y y')
    (h : Function.Bijective fun θ : x' ⟶ y' => G.map θ) :
    Function.Bijective fun θ : x ⟶ y => G.map θ := by
  refine ⟨fun θ θ' e => ?_, fun κ => ?_⟩
  · have h' := h.1 (a₁ := r.r ≫ θ ≫ s.i) (a₂ := r.r ≫ θ' ≫ s.i)
      (by simpa using congrArg (fun t => G.map r.r ≫ t ≫ G.map s.i) e)
    simpa using congrArg (fun t => r.i ≫ t ≫ s.r) h'
  · obtain ⟨μ, hμ⟩ := h.2 (G.map r.r ≫ κ ≫ G.map s.i)
    have hμ' : G.map μ = G.map r.r ≫ κ ≫ G.map s.i := hμ
    exact ⟨r.i ≫ μ ≫ s.r, by simp [hμ', ← G.map_comp, ← G.map_comp_assoc]⟩

variable {k : Type w} [Field k]

section

open Bicategory

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f) {x y z : B} {r : y ⟶ z}
  {r' : z ⟶ y} (adj : r ⊣ r') {h : x ⟶ y} {h' : x ⟶ z}

/-- A strict 2-functor is compatible with transposes along an adjunction. -/
theorem map_homEquiv₂ (θ : h ≫ r ⟶ h') :
    (F.map x y).map (adj.homEquiv₂ θ) ≫ eqToHom (F.map_comp h' r') =
      (mapAdjunction F adj).homEquiv₂ (eqToHom (F.map_comp h r).symm ≫ (F.map x z).map θ) := by
  rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_apply]
  apply eq_of_cell
  simp [Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToHom_map,
    LinearTwoFun.map_whiskerLeft, LinearTwoFun.map_whiskerRight, mapAdjunction]

include adj in
/-- A strict 2-functor is bijective on 2-morphisms if it is on their transposes. -/
theorem map_bijective_of_adjunction
    (H : Function.Bijective fun θ : h ⟶ h' ≫ r' => (F.map x y).map θ) :
    Function.Bijective fun θ : h ≫ r ⟶ h' => (F.map x z).map θ := by
  have e (θ : h ≫ r ⟶ h') : (eqToIso (F.map_comp h r)).hom ≫ (mapAdjunction F adj).homEquiv₂.symm
      ((F.map x y).map (adj.homEquiv₂ θ) ≫ (eqToIso (F.map_comp h' r')).hom) =
        (F.map x z).map θ := by
    simp [map_homEquiv₂]
  refine (funext e : _ = _) ▸ ?_
  exact (eqToIso (F.map_comp h r)).symm.homFromEquiv.bijective.comp
    ((mapAdjunction F adj).homEquiv₂.symm.bijective.comp
      ((eqToIso (F.map_comp h' r')).homToEquiv.bijective.comp
        (H.comp adj.homEquiv₂.bijective)))

end

open MonoidalCategory

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E'] [Preadditive E']
  [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'} [t.Braided] [t.Additive]
  [t.Linear k] {X : CentralCat.{w, u} k ι E} {Y Z : CentralCat.{w, u} k ι E'}
  {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ) {Ψ : Y ⟶ Z}
  (h : IsBaseChange (t := t) (Y := Z) (Φ ≫ restrictHom t Ψ)) {i j : ι} {x y : X.toGrayCat.hom i j}

include hΦ h

/-- A functor between base changes is bijective on the 2-morphisms between values into multiples by
universal arrows. -/
theorem IsBaseChange.map_bijective_multiple (f g : x ⟶ y) {a : E} {s : E'} {ε : t.obj a ⟶ s}
    (hε : IsUniversalArrow t ε) :
    Function.Bijective fun θ : ((Φ.functor.fn i j).map x y).obj f ⟶
        ((Φ.functor.fn i j).map x y).obj g ≫ (centralAct Y (Φ.functor.obj i j y)).obj s =>
      ((Ψ.functor.fn i j).map _ _).map θ := by
  let V := multipleIso Ψ (((Φ.functor.fn i j).map x y).obj g) s
  refine (Function.Bijective.of_comp_iff' V.homToEquiv.bijective _).1
    ((Function.Bijective.of_comp_iff _ (hΦ.bijective f g ε hε)).1 ?_)
  exact (congrArg Function.Bijective (funext (coefficientMap_comp Φ Ψ ε))).mp (h.bijective f g ε hε)

/-- A functor between base changes is an equivalence on the 1-morphisms between values. -/
theorem IsBaseChange.isEquivalence_map_of_comp
    (hE : ∀ s : E', ∃ (a : E) (ε : t.obj a ⟶ s), IsUniversalArrow t ε)
    (hE' : ∀ s : E', ∃ s' : E', Nonempty (ExactPairing s s'))
    (hY : IsIdempotentComplete (Φ.functor.obj i j x ⟶ Φ.functor.obj i j y)) :
    ((Ψ.functor.fn i j).map (Φ.functor.obj i j x) (Φ.functor.obj i j y)).IsEquivalence := by
  let J : E' ⥤ (Φ.functor.obj i j y ⟶ Φ.functor.obj i j y) :=
    Y.central.fn i ⋙ Y.toGrayCat.actRight (Φ.functor.obj i j y)
  have H (u v : Φ.functor.obj i j x ⟶ Φ.functor.obj i j y) :
      Function.Bijective fun θ : u ⟶ v => ((Ψ.functor.fn i j).map _ _).map θ := by
    obtain ⟨f, s, ⟨r⟩⟩ := hΦ.exists_retract u
    obtain ⟨g, s', ⟨r'⟩⟩ := hΦ.exists_retract v
    obtain ⟨s'', ⟨_⟩⟩ := hE' s
    obtain ⟨a, ε, hε⟩ := hE (s' ⊗ s'')
    refine map_bijective_of_retract _ r r' (map_bijective_of_adjunction (Ψ.functor.fn i j)
      (FieldTheoryResults.Spherical.imageAdjunction J s s'') ?_)
    exact map_bijective_of_retract _ (Retract.refl _) (Retract.ofIso
      (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (Functor.Monoidal.μIso J s' s'')))
      (hΦ.map_bijective_multiple h f g hε)
  have hF : ((Ψ.functor.fn i j).map (Φ.functor.obj i j x) (Φ.functor.obj i j y)).Full :=
    ⟨fun {u v} => (H u v).surjective⟩
  have hF' : ((Ψ.functor.fn i j).map (Φ.functor.obj i j x) (Φ.functor.obj i j y)).Faithful :=
    ⟨fun {u v} _ _ e => (H u v).injective e⟩
  have := isStableUnderRetracts_essImage
    ((Ψ.functor.fn i j).map (Φ.functor.obj i j x) (Φ.functor.obj i j y))
  refine { essSurj := ⟨fun w => ?_⟩ }
  obtain ⟨f, s, ⟨r⟩⟩ := h.exists_retract w
  exact ObjectProperty.prop_of_retract _ r
    ⟨((Φ.functor.fn i j).map x y).obj f ≫ (centralAct Y _).obj s, ⟨multipleIso Ψ _ s⟩⟩

omit h hΦ in
/-- **Two base changes differ by a weak equivalence.** -/
theorem IsBaseChange.isWeakEquivalence_of_comp
    (hE : ∀ s : E', ∃ (a : E) (ε : t.obj a ⟶ s), IsUniversalArrow t ε)
    (hE' : ∀ s : E', ∃ s' : E', Nonempty (ExactPairing s s'))
    (hY : ∀ (i j : ι) (x y : Y.toGrayCat.hom i j),
      HasFiniteBiproducts (x ⟶ y) ∧ IsIdempotentComplete (x ⟶ y))
    {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ) {Ψ : Y ⟶ Z}
    (h : IsBaseChange (t := t) (Y := Z) (Φ ≫ restrictHom t Ψ)) :
    LinearGrayCat.Functor.IsWeakEquivalence Ψ.functor where
  isEquivalence i j := isEquivalence_map_of_generates (Ψ.functor.fn i j) (hΦ.generates i j)
    (hY i j) fun x y => hΦ.isEquivalence_map_of_comp h hE hE' (hY i j _ _).2
  generates i j z := by
    obtain ⟨n, a, e⟩ := h.generates i j z
    exact ⟨n, fun m => Φ.functor.obj i j (a m), e⟩

end FurtherProofs.MultifusionClassification
