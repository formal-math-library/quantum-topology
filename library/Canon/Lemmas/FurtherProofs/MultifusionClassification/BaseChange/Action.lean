/-
Actions of algebras of 1-morphisms, and their sections, along strict 2-functors.
-/
import Canon.HigherFusion.FusionTwo.Classification.GrayCat

/-!
# Actions along strict 2-functors

Let `F` be a strict 2-functor and `Q` an algebra of endomorphisms of `y`.  An action of the algebra
`F Q` on a 1-morphism `N` is a natural transformation that acts on the functor `F f ≫ N` of
`f : x ⟶ y`.  A linear section of the one is a linear section of the other.

* `FurtherProofs.MultifusionClassification.exists_of_dual`: 2-morphisms between the multiples of
  two 1-morphisms by a 1-morphism with a dual.
* `FurtherProofs.MultifusionClassification.actionEv`,
  `FurtherProofs.MultifusionClassification.actionSection`: the natural transformations.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

section

variable {B : Type u} [Bicategory.{w, v} B] {b c d : B}

/-- The 2-morphisms between the multiples of two 1-morphisms by a 1-morphism with a dual. -/
theorem exists_of_dual {M : c ⟶ d} {M' : d ⟶ c} {W : c ⟶ c} (u : M ≫ M' ≅ W) {η : 𝟙 c ⟶ W}
    {ε : M' ≫ M ⟶ 𝟙 d} {v : W ≫ M ⟶ M} (h₁ : η ▷ M ≫ v = (λ_ M).hom)
    (h₂ : u.hom ▷ M ≫ v = (α_ M M' M).hom ≫ M ◁ ε ≫ (ρ_ M).hom) {f g : b ⟶ c}
    (θ : f ≫ M ⟶ g ≫ M) : ∃ ξ : f ⟶ g ≫ W, ξ ▷ M ≫ (α_ g W M).hom ≫ g ◁ v = θ := by
  refine ⟨(ρ_ f).inv ≫ f ◁ (η ≫ u.inv) ≫ (α_ f M M').inv ≫ θ ▷ M' ≫ (α_ g M M').hom ≫ g ◁ u.hom,
    ?_⟩
  have e₁ (h : b ⟶ c) : (α_ h M M').hom ▷ M ≫ (h ◁ u.hom) ▷ M ≫ (α_ h W M).hom ≫ h ◁ v =
      (α_ (h ≫ M) M' M).hom ≫ (h ≫ M) ◁ ε ≫ (ρ_ (h ≫ M)).hom := by
    have := congrArg (h ◁ ·) h₂
    simp only [Bicategory.whiskerLeft_comp] at this
    simp [this]
  have e₂ : θ ▷ M' ▷ M ≫ (α_ (g ≫ M) M' M).hom ≫ (g ≫ M) ◁ ε ≫ (ρ_ (g ≫ M)).hom =
      (α_ (f ≫ M) M' M).hom ≫ (f ≫ M) ◁ ε ≫ (ρ_ (f ≫ M)).hom ≫ θ := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  have e₃ := congrArg (f ◁ ·) h₁
  simp only [Bicategory.whiskerLeft_comp] at e₃
  simp only [comp_whiskerRight, Category.assoc, e₁, e₂]
  rw [← reassoc_of% (e₁ f)]
  simp [reassoc_of% e₃]

variable {P P' : c ⟶ c} {N : c ⟶ d} (u : P ≅ P')
  {q : P ≫ P ⟶ P} {q' : P' ≫ P' ⟶ P'} {e : P' ≫ N ⟶ N} {s : N ⟶ P' ≫ N}
  (hu : q ≫ u.hom = u.hom ▷ P ≫ P' ◁ u.hom ≫ q')

include hu

/-- An action of an algebra is one of an isomorphic algebra. -/
theorem action_of_iso (he : q' ▷ N ≫ e = (α_ P' P' N).hom ≫ P' ◁ e ≫ e) :
    q ▷ N ≫ u.hom ▷ N ≫ e = (α_ P P N).hom ≫ P ◁ (u.hom ▷ N ≫ e) ≫ u.hom ▷ N ≫ e := by
  rw [← comp_whiskerRight_assoc, hu]
  simp only [comp_whiskerRight, Category.assoc, he, Bicategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc, whisker_exchange_assoc]
  simp

/-- A linear section of an action. -/
theorem section_of_iso (hs : e ≫ s = P' ◁ s ≫ (α_ P' P' N).inv ≫ q' ▷ N) :
    (u.hom ▷ N ≫ e) ≫ s ≫ u.inv ▷ N =
      P ◁ (s ≫ u.inv ▷ N) ≫ (α_ P P N).inv ≫ q ▷ N := by
  have h : q = u.hom ▷ P ≫ P' ◁ u.hom ≫ q' ≫ u.inv := by
    rw [← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc, hu]
  have h₁ : (u.hom ▷ N ≫ e) ≫ s ≫ u.inv ▷ N = u.hom ▷ N ≫ (e ≫ s) ≫ u.inv ▷ N := by
    simp only [Category.assoc]
  rw [h₁, hs, h]
  simp only [comp_whiskerRight, Category.assoc, Bicategory.whiskerLeft_comp]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc u.hom (u.inv ▷ N),
    ← whisker_exchange_assoc u.hom s, ← associator_inv_naturality_middle_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, ← comp_whiskerRight]
  simp

end

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {o : B → C} (F : LinearTwoFun B C o)
  {y : B} {z : C} (Q : y ⟶ y) (N : o y ⟶ z)

/-- A strict 2-functor on the multiples of a 1-morphism. -/
theorem map_comp_comp {x : B} (f : x ⟶ y) : (F.map x y).obj (f ≫ Q) ≫ N =
    (F.map x y).obj f ≫ (F.map y y).obj Q ≫ N := by
  rw [F.map_comp, Strict.assoc]

/-- An action on `N`, as a natural transformation. -/
def actionEv (e : (F.map y y).obj Q ≫ N ⟶ N) (x : B) :
    postcomp x Q ⋙ F.map x y ⋙ postcomp (o x) N ⟶ F.map x y ⋙ postcomp (o x) N where
  app f := eqToHom (map_comp_comp F Q N f) ≫ (F.map x y).obj f ◁ e
  naturality f g η := by
    change (F.map x y).map (η ▷ Q) ▷ N ≫ eqToHom (map_comp_comp F Q N g) ≫ (F.map x y).obj g ◁ e =
      (eqToHom (map_comp_comp F Q N f) ≫ (F.map x y).obj f ◁ e) ≫ (F.map x y).map η ▷ N
    rw [F.map_whiskerRight]
    simp [Strict.associator_eqToIso, whisker_exchange]

/-- A section of an action on `N`, as a natural transformation. -/
def actionSection (s : N ⟶ (F.map y y).obj Q ≫ N) (x : B) :
    F.map x y ⋙ postcomp (o x) N ⟶ postcomp x Q ⋙ F.map x y ⋙ postcomp (o x) N where
  app f := (F.map x y).obj f ◁ s ≫ eqToHom (map_comp_comp F Q N f).symm
  naturality f g η := by
    change (F.map x y).map η ▷ N ≫ (F.map x y).obj g ◁ s ≫ eqToHom (map_comp_comp F Q N g).symm =
      ((F.map x y).obj f ◁ s ≫ eqToHom (map_comp_comp F Q N f).symm) ≫ (F.map x y).map (η ▷ Q) ▷ N
    rw [F.map_whiskerRight, ← whisker_exchange_assoc, whiskerRight_comp]
    simp [Strict.associator_eqToIso]

variable {Q N}

/-- Whiskering with equal 1-morphisms. -/
theorem whiskerLeft_of_eq {a b c : C} {f f' : a ⟶ b} (h : f = f') {g g' : b ⟶ c} (θ : g ⟶ g') :
    f ◁ θ = eqToHom (congrArg (· ≫ g) h) ≫ f' ◁ θ ≫ eqToHom (congrArg (· ≫ g') h.symm) := by
  subst h; simp

/-- The natural transformation of an action is one. -/
theorem actionEv_mul {q : Q ≫ Q ⟶ Q} {e : (F.map y y).obj Q ≫ N ⟶ N}
    (hq : (F.map y y).map q ▷ N ≫ e =
      eqToHom (map_comp_comp F Q N Q) ≫ (F.map y y).obj Q ◁ e ≫ e) {x : B} (f : x ⟶ y) :
    (F.map x y).map ((α_ f Q Q).hom ≫ f ◁ q) ▷ N ≫ (actionEv F Q N e x).app f =
      (actionEv F Q N e x).app (f ≫ Q) ≫ (actionEv F Q N e x).app f := by
  have h := congrArg ((F.map x y).obj f ◁ ·) hq
  simp only [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom] at h
  change _ ≫ eqToHom _ ≫ (F.map x y).obj f ◁ e = (eqToHom _ ≫ (F.map x y).obj (f ≫ Q) ◁ e) ≫
    eqToHom _ ≫ (F.map x y).obj f ◁ e
  rw [whiskerLeft_of_eq (F.map_comp f Q) e]
  simp [F.map_whiskerLeft, Strict.associator_eqToIso, eqToHom_map, h]

/-- The natural transformation of a linear section is linear. -/
theorem actionEv_section {q : Q ≫ Q ⟶ Q} {e : (F.map y y).obj Q ≫ N ⟶ N}
    {s : N ⟶ (F.map y y).obj Q ≫ N} (hs : e ≫ s = (F.map y y).obj Q ◁ s ≫
      eqToHom (map_comp_comp F Q N Q).symm ≫ (F.map y y).map q ▷ N) {x : B} (f : x ⟶ y) :
    (actionEv F Q N e x).app f ≫ (actionSection F Q N s x).app f =
      (actionSection F Q N s x).app (f ≫ Q) ≫
        (F.map x y).map ((α_ f Q Q).hom ≫ f ◁ q) ▷ N := by
  have h := congrArg ((F.map x y).obj f ◁ ·) hs
  simp only [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom] at h
  change (eqToHom (map_comp_comp F Q N f) ≫ (F.map x y).obj f ◁ e) ≫ (F.map x y).obj f ◁ s ≫
      eqToHom (map_comp_comp F Q N f).symm = ((F.map x y).obj (f ≫ Q) ◁ s ≫
        eqToHom (map_comp_comp F Q N (f ≫ Q)).symm) ≫ (F.map x y).map ((α_ f Q Q).hom ≫ f ◁ q) ▷ N
  rw [whiskerLeft_of_eq (F.map_comp f Q) s, Category.assoc, reassoc_of% h]
  simp [F.map_whiskerLeft, Strict.associator_eqToIso, eqToHom_map]

/-- The evaluation on a 2-morphism with coefficients. -/
theorem map_comp_actionEv {P W : o y ⟶ o y} {u : (F.map y y).obj Q ⟶ P} {w : P ⟶ W}
    {v : W ≫ N ⟶ N} {e : P ≫ N ⟶ N} (h : w ▷ N ≫ v = e) {x : B} {f g : x ⟶ y} (η : f ⟶ g ≫ Q) :
    (F.map x y).map η ▷ N ≫ eqToHom (map_comp_comp F Q N g) ≫
        (F.map x y).obj g ◁ (u ▷ N ≫ e) =
      ((F.map x y).map η ≫ eqToHom (F.map_comp g Q) ≫ (F.map x y).obj g ◁ (u ≫ w)) ▷ N ≫
        (α_ _ _ _).hom ≫ (F.map x y).obj g ◁ v := by
  subst h
  simp [Strict.associator_eqToIso]

end FurtherProofs.MultifusionClassification
