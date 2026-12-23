/-
The exchange in a Γ-space, as an invariant of weak equivalences.
-/
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.EdgeGroupoid
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.Lemmas.Links2.GammaCategory.Swap

/-!
# Γ-spaces with a trivial exchange

The edge groupoids of the values of a Γ-space form a Γ-category.  Whether the exchange of two equal
objects of this Γ-category is trivial does not change along levelwise weak equivalences.  It is
trivial for the Γ-space of a simplicial commutative monoid.

## Main definitions and results

* `Published3.GammaCategory.HasTrivialExchange P`: in a Γ-category the exchange of two equal objects
  is trivial.
* `Published2.GammaSpace.hasTrivialExchange_iff_of_eqvGen`: for Γ-spaces this is invariant under
  zigzags of levelwise weak equivalences.
* `Published2.GammaSpace.hasTrivialExchange_gammaSpace`: simplicial commutative monoids have it.
-/

universe v u v' u'

open CategoryTheory HigherCat HigherCat.SegalDiagram CobordismGeneral Simplicial

namespace Published3.GammaCategory

variable {P : SegalGamma ⥤ Cat.{v, u}} {Q : SegalGamma ⥤ Cat.{v', u'}}

/-- The image under a map `c` to `⟨1⟩` of a morphism from an object over `⟨2⟩` to the exchanged
object. -/
def swapImage {c d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (h : swap ≫ c = d)
    {W : gammaLevel P 2} (u : W ⟶ (gammaPr P swap).obj W) :
    (gammaPr P c).obj W ⟶ (gammaPr P d).obj W :=
  (gammaPr P c).map u ≫ eqToHom (Functor.congr_obj (pr_comp swap c h) W).symm

variable (P) in
/-- In a Γ-category the exchange of two equal objects is trivial: every object over `⟨1⟩` is twice
the image of an object over `⟨2⟩` with a morphism to the exchanged object that exchanges the two
images and whose fold is the identity. -/
def HasTrivialExchange : Prop :=
  ∀ x : gammaLevel P 1, ∃ (W : gammaLevel P 2) (u : W ⟶ (gammaPr P swap).obj W)
    (i : (gammaPr P (SegalGamma.segalMorphism 2 0)).obj W ≅ x)
    (j : (gammaPr P (SegalGamma.segalMorphism 2 1)).obj W ≅ x),
    swapImage swap_fst u = i.hom ≫ j.inv ∧ swapImage swap_snd u = j.hom ≫ i.inv ∧
      swapImage swap_fold u = 𝟙 _

/-- The exchange is trivial if every object over `⟨1⟩` is twice the image of an object over `⟨2⟩`
that the exchange fixes. -/
theorem HasTrivialExchange.of_fixed (h : ∀ x : gammaLevel P 1, ∃ W : gammaLevel P 2,
    (gammaPr P swap).obj W = W ∧ ∀ i, (gammaPr P (SegalGamma.segalMorphism 2 i)).obj W = x) :
    HasTrivialExchange P := fun x => by
  obtain ⟨W, h, hx⟩ := h x
  exact ⟨W, eqToHom h.symm, eqToIso (hx 0), eqToIso (hx 1), by simp [swapImage, eqToHom_map],
    by simp [swapImage, eqToHom_map], by simp [swapImage, eqToHom_map]⟩

/-- A map of Γ-categories respects the image of a morphism to the exchanged object. -/
theorem swapImage_map (φ : ∀ m : ℕ, gammaLevel P m ⥤ gammaLevel Q m)
    (hφ : ∀ {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k),
      gammaPr P f ⋙ φ k = φ m ⋙ gammaPr Q f)
    {c d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (h : swap ≫ c = d) {W : gammaLevel P 2}
    (u : W ⟶ (gammaPr P swap).obj W) :
    swapImage h ((φ 2).map u ≫ eqToHom (Functor.congr_obj (hφ swap) W)) =
      eqToHom (Functor.congr_obj (hφ c) W).symm ≫ (φ 1).map (swapImage h u) ≫
        eqToHom (Functor.congr_obj (hφ d) W) := by
  have e := Functor.congr_hom (hφ c) u
  simp only [Functor.comp_map] at e
  simp [swapImage, e, eqToHom_map]

/-- An isomorphism of objects over `⟨2⟩` respects the image of a morphism to the exchanged
object. -/
theorem swapImage_conj {c d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (h : swap ≫ c = d)
    {W W' : gammaLevel P 2} (u : W' ⟶ (gammaPr P swap).obj W') (k : W ≅ W') :
    swapImage h (k.hom ≫ u ≫ (gammaPr P swap).map k.inv) =
      (gammaPr P c).map k.hom ≫ swapImage h u ≫ (gammaPr P d).map k.inv := by
  have e := Functor.congr_hom (pr_comp swap c h) k.inv
  simp only [Functor.comp_map] at e
  simp [swapImage, e]

/-- A map of Γ-categories that is surjective on objects over `⟨1⟩`, up to isomorphism, preserves the
triviality of the exchange. -/
theorem HasTrivialExchange.map (φ : ∀ m : ℕ, gammaLevel P m ⥤ gammaLevel Q m)
    (hφ : ∀ {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k),
      gammaPr P f ⋙ φ k = φ m ⋙ gammaPr Q f)
    [(φ 1).EssSurj] (h : HasTrivialExchange P) : HasTrivialExchange Q := fun y => by
  obtain ⟨W, u, i, j, h₀, h₁, h₂⟩ := h ((φ 1).objPreimage y)
  let k : (φ 1).obj ((φ 1).objPreimage y) ≅ y := (φ 1).objObjPreimageIso y
  let e (c : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
      (gammaPr Q c).obj ((φ 2).obj W) ≅ (φ 1).obj ((gammaPr P c).obj W) :=
    eqToIso (Functor.congr_obj (hφ c) W).symm
  refine ⟨(φ 2).obj W, (φ 2).map u ≫ eqToHom (Functor.congr_obj (hφ swap) W),
    e _ ≪≫ (φ 1).mapIso i ≪≫ k, e _ ≪≫ (φ 1).mapIso j ≪≫ k, ?_, ?_, ?_⟩
  · rw [swapImage_map φ hφ, h₀]
    simp [e]
  · rw [swapImage_map φ hφ, h₁]
    simp [e]
  · rw [swapImage_map φ hφ, h₂]
    simp

/-- A map of Γ-categories that is an equivalence over `⟨1⟩` and `⟨2⟩` reflects the triviality of the
exchange. -/
theorem HasTrivialExchange.of_map (φ : ∀ m : ℕ, gammaLevel P m ⥤ gammaLevel Q m)
    (hφ : ∀ {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k),
      gammaPr P f ⋙ φ k = φ m ⋙ gammaPr Q f)
    [(φ 1).IsEquivalence] [(φ 2).IsEquivalence] (h : HasTrivialExchange Q) :
    HasTrivialExchange P := fun x => by
  obtain ⟨W', u', i, j, h₀, h₁, h₂⟩ := h ((φ 1).obj x)
  let W := (φ 2).objPreimage W'
  let k : (φ 2).obj W ≅ W' := (φ 2).objObjPreimageIso W'
  let e (c : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
      (φ 1).obj ((gammaPr P c).obj W) ≅ (gammaPr Q c).obj W' :=
    eqToIso (Functor.congr_obj (hφ c) W) ≪≫ (gammaPr Q c).mapIso k
  have hs := Functor.congr_obj (hφ swap) W
  let u : W ⟶ (gammaPr P swap).obj W :=
    (φ 2).preimage ((k.hom ≫ u' ≫ (gammaPr Q swap).map k.inv) ≫ eqToHom hs.symm)
  have key {c d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (h : swap ≫ c = d) :
      (φ 1).map (swapImage h u) = (e c).hom ≫ swapImage h u' ≫ (e d).inv := by
    have h' := swapImage_map φ hφ h u
    rw [(φ 2).map_preimage, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      swapImage_conj] at h'
    rw [eq_comm, eqToHom_comp_iff, comp_eqToHom_iff] at h'
    simp [e, h']
  refine ⟨W, u, (φ 1).preimageIso (e _ ≪≫ i), (φ 1).preimageIso (e _ ≪≫ j),
    (φ 1).map_injective ?_, (φ 1).map_injective ?_, (φ 1).map_injective ?_⟩
  · rw [key, h₀]
    simp
  · rw [key, h₁]
    simp
  · rw [key, h₂]
    simp

end Published3.GammaCategory

namespace Published2.GammaSpace

open Published3.GammaCategory

/-- The edge groupoids of the values of a Γ-space. -/
abbrev edges (X : SegalGamma ⥤ SSet.{u}) : SegalGamma ⥤ Cat.{u, u} :=
  X ⋙ SSet.hoFunctor ⋙ Grpd.free ⋙ Grpd.forgetToCat

/-- **The triviality of the exchange is invariant** under zigzags of levelwise weak equivalences of
Γ-spaces. -/
theorem hasTrivialExchange_iff_of_eqvGen {X Y : SegalGamma ⥤ SSet.{u}}
    (h : Relation.EqvGen (fun X Y : SegalGamma ⥤ SSet.{u} =>
      ∃ f : X ⟶ Y, ∀ m, IsWeakEquivalence (f.app m)) X Y) :
    HasTrivialExchange (edges X) ↔ HasTrivialExchange (edges Y) := by
  induction h with
  | rel X Y h =>
    obtain ⟨f, hf⟩ := h
    let φ : edges X ⟶ edges Y := Functor.whiskerRight f _
    have (m : ℕ) : (levelFunctor φ m).IsEquivalence := isEquivalence_edgeMap (hf m)
    exact ⟨.map _ (levelFunctor_comm φ), .of_map _ (levelFunctor_comm φ)⟩
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- The object of the edge groupoid at a vertex. -/
abbrev vertex {X : SSet.{u}} (v : X _⦋0⦌) : EdgeGroupoid X :=
  .mk (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj X) v)

/-- **The exchange in the Γ-space of a simplicial commutative monoid is trivial.** -/
theorem hasTrivialExchange_gammaSpace (A : SimplicialObject AddCommMonCat.{u}) :
    HasTrivialExchange (edges (GammaMonoid.gammaSpace.obj A)) := .of_fixed fun x => by
  obtain ⟨y, rfl⟩ := FreeGroupoid.of_obj_bijective.2 x
  obtain ⟨a, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective y
  obtain ⟨b, hb, ha⟩ := exists_fixed_vertex A a
  exact ⟨vertex b, congrArg vertex hb, fun i => congrArg vertex (ha i)⟩

end Published2.GammaSpace
