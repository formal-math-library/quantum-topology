import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Loops lifted through a pair of pseudofunctors

Let two pseudofunctors out of a bicategory `K` be jointly fully faithful on 2-morphisms.  A loop
lifted to an object of `K`, trivial in the first and `ℓ` in the second, commutes with every
1-morphism that is trivial in the second, by a 2-morphism that is natural and compatible with
composition: the interchange.

* `HigherFusion.Lift.Trivialised`, `Trivialised.comp`: 1-morphisms trivial in the second.
* `HigherFusion.Lift.Loop`: lifted loops.
* `HigherFusion.Lift.crossing`, `crossing_naturality`, `crossing_comp`: the interchange.
-/

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion.Lift

universe w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

variable {K : Type u₀} [Bicategory.{w₀, v₀} K] {K₁ : Type u₁} [Bicategory.{w₁, v₁} K₁]
  {K₂ : Type u₂} [Bicategory.{w₂, v₂} K₂] (F : Pseudofunctor K K₁) (G : Pseudofunctor K K₂)
  {r : K₂} (b : ∀ x, G.obj x ⟶ r)

/-- A 1-morphism with a trivialisation of its second image over `r`. -/
structure Trivialised (x y : K) where
  /-- The 1-morphism. -/
  hom : x ⟶ y
  /-- The trivialisation. -/
  triv : G.map hom ≫ b y ≅ b x

/-- Trivialised 1-morphisms compose. -/
@[simps]
def Trivialised.comp {x y z : K} (h : Trivialised G b x y) (h' : Trivialised G b y z) :
    Trivialised G b x z where
  hom := h.hom ≫ h'.hom
  triv := whiskerRightIso (G.mapComp h.hom h'.hom) (b z) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ h'.triv ≪≫ h.triv

/-- A loop at `x` whose first image is trivial and whose second image is `ℓ`. -/
structure Loop (ℓ : r ⟶ r) (x : K) where
  /-- The loop. -/
  hom : x ⟶ x
  /-- The first image is trivial. -/
  first : F.map hom ≅ 𝟙 (F.obj x)
  /-- The second image is `ℓ`. -/
  second : G.map hom ≫ b x ≅ b x ≫ ℓ

variable {F G b} {ℓ : r ⟶ r} {x y z : K}

/-- The first image of the interchange. -/
def crossFirst (l : Loop F G b ℓ x) (m : Loop F G b ℓ y) (h : x ⟶ y) :
    F.map (l.hom ≫ h) ≅ F.map (h ≫ m.hom) :=
  F.mapComp _ _ ≪≫ whiskerRightIso l.first _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ m.first.symm ≪≫ (F.mapComp _ _).symm

/-- The second image of a loop followed by a trivialised 1-morphism. -/
def loopThen (l : Loop F G b ℓ x) (h : Trivialised G b x y) :
    G.map (l.hom ≫ h.hom) ≫ b y ≅ b x ≫ ℓ :=
  whiskerRightIso (G.mapComp _ _) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ h.triv ≪≫ l.second

/-- The second image of a trivialised 1-morphism followed by a loop. -/
def thenLoop (h : Trivialised G b x y) (m : Loop F G b ℓ y) :
    G.map (h.hom ≫ m.hom) ≫ b y ≅ b x ≫ ℓ :=
  whiskerRightIso (G.mapComp _ _) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ m.second ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso h.triv _

/-- The hypothesis that 2-morphisms of `K` are pairs of their images. -/
structure IsJointlyFullyFaithful (F : Pseudofunctor K K₁) (G : Pseudofunctor K K₂)
    (b : ∀ x, G.obj x ⟶ r) : Prop where
  /-- The images of 2-morphisms form all the pairs, once each. -/
  bijective : ∀ {x y : K} (f g : x ⟶ y),
    Function.Bijective fun η : f ⟶ g => (F.map₂ η, G.map₂ η ▷ b y)

variable (hb : IsJointlyFullyFaithful F G b)

include hb in
/-- A 2-morphism is determined by its two images. -/
theorem eq_of_images {f g : x ⟶ y} {η θ : f ⟶ g} (h₁ : F.map₂ η = F.map₂ θ)
    (h₂ : G.map₂ η ▷ b y = G.map₂ θ ▷ b y) : η = θ :=
  (hb.bijective f g).1 (Prod.ext h₁ h₂)

/-- The 2-morphism with given images. -/
def liftHom {f g : x ⟶ y} (u₁ : F.map f ⟶ F.map g) (u₂ : G.map f ≫ b y ⟶ G.map g ≫ b y) :
    f ⟶ g :=
  ((hb.bijective f g).2 (u₁, u₂)).choose

/-- The first image of the 2-morphism with given images. -/
@[simp]
theorem map₂_liftHom_first {f g : x ⟶ y} (u₁ : F.map f ⟶ F.map g)
    (u₂ : G.map f ≫ b y ⟶ G.map g ≫ b y) : F.map₂ (liftHom hb u₁ u₂) = u₁ :=
  congrArg Prod.fst ((hb.bijective f g).2 (u₁, u₂)).choose_spec

/-- The second image of the 2-morphism with given images. -/
@[simp]
theorem map₂_liftHom_second {f g : x ⟶ y} (u₁ : F.map f ⟶ F.map g)
    (u₂ : G.map f ≫ b y ⟶ G.map g ≫ b y) : G.map₂ (liftHom hb u₁ u₂) ▷ b y = u₂ :=
  congrArg Prod.snd ((hb.bijective f g).2 (u₁, u₂)).choose_spec

/-- Isomorphisms of the two images come from an isomorphism. -/
def liftIso {f g : x ⟶ y} (e₁ : F.map f ≅ F.map g) (e₂ : G.map f ≫ b y ≅ G.map g ≫ b y) :
    f ≅ g where
  hom := liftHom hb e₁.hom e₂.hom
  inv := liftHom hb e₁.inv e₂.inv
  hom_inv_id := eq_of_images hb (by simp) (by simp)
  inv_hom_id := eq_of_images hb (by simp) (by simp)

/-- The first image of `liftIso`. -/
@[simp]
theorem map₂_liftIso_first {f g : x ⟶ y} (e₁ : F.map f ≅ F.map g)
    (e₂ : G.map f ≫ b y ≅ G.map g ≫ b y) : F.map₂ (liftIso hb e₁ e₂).hom = e₁.hom :=
  map₂_liftHom_first hb _ _

/-- The second image of `liftIso`. -/
@[simp]
theorem map₂_liftIso_second {f g : x ⟶ y} (e₁ : F.map f ≅ F.map g)
    (e₂ : G.map f ≫ b y ≅ G.map g ≫ b y) :
    G.map₂ (liftIso hb e₁ e₂).hom ▷ b y = e₂.hom :=
  map₂_liftHom_second hb _ _

/-- The interchange of lifted loops at a trivialised 1-morphism. -/
def crossing (l : Loop F G b ℓ x) (m : Loop F G b ℓ y) (h : Trivialised G b x y) :
    l.hom ≫ h.hom ≅ h.hom ≫ m.hom :=
  liftIso hb (crossFirst l m h.hom) (loopThen l h ≪≫ (thenLoop h m).symm)

/-- The interchange is natural in 2-morphisms that respect the trivialisations. -/
theorem crossing_naturality (l : Loop F G b ℓ x) (m : Loop F G b ℓ y)
    {h h' : Trivialised G b x y} (φ : h.hom ⟶ h'.hom)
    (hφ : G.map₂ φ ▷ b y ≫ h'.triv.hom = h.triv.hom) :
    l.hom ◁ φ ≫ (crossing hb l m h').hom = (crossing hb l m h).hom ≫ φ ▷ m.hom := by
  refine eq_of_images hb ?_ ?_
  · simp [crossing, crossFirst, whisker_exchange_assoc]
  · have e : h'.triv.inv ▷ ℓ = h.triv.inv ▷ ℓ ≫ (G.map₂ φ ▷ b y) ▷ ℓ := by
      rw [← comp_whiskerRight]
      congr 1
      rw [Iso.eq_inv_comp, ← hφ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [crossing, PrelaxFunctor.map₂_comp, comp_whiskerRight, map₂_liftIso_second]
    simp [loopThen, thenLoop, ← hφ, e]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]

/-- Crossing a trivial loop is independent of the presentation of what is crossed. -/
theorem cross_id_conj {L : Type*} [Bicategory L] {a c : L} {X Y : a ⟶ c} (μ : X ≅ Y)
    {s : a ⟶ a} {t : c ⟶ c} (f : s ⟶ 𝟙 a) (g : 𝟙 c ⟶ t) :
    s ◁ μ.hom ≫ f ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ g ≫ μ.inv ▷ t =
      f ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ g := by
  rw [whisker_exchange_assoc, whisker_exchange]
  simp

/-- The image of an inverse associator. -/
theorem map₂_associator_inv {L : Type*} [Bicategory L] (H : Pseudofunctor K L) {a c d e : K}
    (f : a ⟶ c) (g : c ⟶ d) (k : d ⟶ e) :
    H.map₂ (α_ f g k).inv = (H.mapComp f (g ≫ k)).hom ≫ H.map f ◁ (H.mapComp g k).hom ≫
      (α_ _ _ _).inv ≫ (H.mapComp f g).inv ▷ H.map k ≫ (H.mapComp (f ≫ g) k).inv := by
  rw [← cancel_epi (H.map₂ (α_ f g k).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id]
  simp

/-- The interchange at a composite is the composite of the interchanges. -/
theorem crossing_comp (l : Loop F G b ℓ x) (m : Loop F G b ℓ y) (p : Loop F G b ℓ z)
    (h : Trivialised G b x y) (h' : Trivialised G b y z) :
    (crossing hb l p (h.comp G b h')).hom = (α_ _ _ _).inv ≫ (crossing hb l m h).hom ▷ h'.hom ≫
      (α_ _ _ _).hom ≫ h.hom ◁ (crossing hb m p h').hom ≫ (α_ _ _ _).inv := by
  obtain ⟨h, t⟩ := h
  obtain ⟨h', t'⟩ := h'
  refine eq_of_images hb ?_ ?_
  · dsimp only [crossing, Trivialised.comp]
    have key := reassoc_of% cross_id_conj (F.mapComp h h') l.first.hom p.first.inv
    simp [crossFirst, map₂_associator_inv, ← key]
  · dsimp only [crossing, Trivialised.comp]
    have shift : ∀ {f f' : x ⟶ y} (η : f ⟶ f'), G.map₂ η ▷ G.map h' ▷ b z =
        (α_ _ _ _).hom ≫ G.map f ◁ t'.hom ≫ G.map₂ η ▷ b y ≫ G.map f' ◁ t'.inv ≫
          (α_ _ _ _).inv := fun η => by
      rw [whisker_exchange_assoc]
      simp
    simp [loopThen, thenLoop, map₂_associator_inv, shift]
    rw [whisker_exchange_assoc, ← whisker_exchange_assoc (θ := t'.inv)]
    simp
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    simp

end HigherFusion.Lift
