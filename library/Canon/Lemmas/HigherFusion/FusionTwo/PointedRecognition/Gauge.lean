/-
Lifting pseudonatural squares to charts.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Chart

/-!
# Lifting pseudonatural squares to charts

Let two homomorphisms land in charts, and let natural families of squares be given between the
objects and between the shapes, with components that have some lifts. If the images of a family of
1-morphisms out of special objects detect 2-morphisms and sum to all such 1-morphisms, then the
lifts can be chosen so that each pair of squares is a cell.

## Main definitions and results

* `HigherFusion.Chart.LiftOver`: lifts of a given pair.
* `HigherFusion.Chart.exists_liftOver_natural`: the choice of lifts.
-/

universe z w v u w₁ v₁ u₁

open CategoryTheory CategoryTheory.Limits Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {k : Type z} [Field k] {G : Type} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {X : G → D}

namespace Chart

variable {A B : Chart k X}

/-- The agreement of actions that makes a given pair of 1-morphisms a lift. -/
structure LiftOver (f : A.obj ⟶ B.obj) (φ : A.shape ⟶ B.shape) where
  /-- The two actions agree at a functor out of a point. -/
  sq : ∀ {g : G} (u : point g ⟶ A.shape), (A.eval g).obj u ≫ f ≅ (B.eval g).obj (u ≫ φ)
  /-- The agreement is natural. -/
  sq_natural : ∀ {g : G} {u u' : point g ⟶ A.shape} (ζ : u ⟶ u'),
    (A.eval g).map ζ ▷ f ≫ (sq u').hom = (sq u).hom ≫ (B.eval g).map (ζ ▷ φ)

/-- The lift of a pair with agreeing actions. -/
@[implicit_reducible]
def LiftOver.lift {f : A.obj ⟶ B.obj} {φ : A.shape ⟶ B.shape} (r : LiftOver f φ) : A ⟶ B :=
  ⟨f, φ, r.sq, r.sq_natural⟩

/-- A lift makes its pair a pair with agreeing actions. -/
@[implicit_reducible]
def liftOver (p : A ⟶ B) : LiftOver p.hom p.shape :=
  ⟨p.sq, p.sq_natural⟩

/-- Two parts of 2-morphisms between lifts that together form a cell. -/
def IsOver (p q : A ⟶ B) (η : p.hom ⟶ q.hom) (ξ : p.shape ⟶ q.shape) : Prop :=
  ∀ g (u : point g ⟶ A.shape),
    (A.eval g).obj u ◁ η ≫ (q.sq u).hom = (p.sq u).hom ≫ (B.eval g).map (u ◁ ξ)

theorem Cell.isOver {p q : A ⟶ B} (θ : p ⟶ q) : IsOver p q θ.hom θ.shape :=
  θ.over

variable {f : A.obj ⟶ B.obj} {φ : A.shape ⟶ B.shape}

/-- A pair with agreeing actions changed by an isomorphism of its functor of shapes. -/
@[implicit_reducible]
def LiftOver.twist (r : LiftOver f φ) {φ' : A.shape ⟶ B.shape} (ζ : φ ≅ φ') :
    LiftOver f φ' where
  sq {g} u := r.sq u ≪≫ (B.eval g).mapIso (whiskerLeftIso u ζ)
  sq_natural {g u u'} ξ := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom, Category.assoc,
      reassoc_of% (r.sq_natural ξ), ← Functor.map_comp, ← whisker_exchange]

/-- A lift and its twist are isomorphic by the twisting isomorphism. -/
def LiftOver.twistIso (r : LiftOver f φ) {φ' : A.shape ⟶ B.shape} (ζ : φ ≅ φ') :
    r.lift ≅ (r.twist ζ).lift :=
  Chart.isoMk (Iso.refl f) ζ fun g u => by
    change _ ◁ 𝟙 f ≫ ((r.sq u).hom ≫ (B.eval g).map (u ◁ ζ.hom)) = _
    rw [whiskerLeft_id, Category.id_comp]
    rfl

variable [LocallyLinear k D]

/-- Every invertible 2-morphism between lifts is part of an isomorphism of lifts. -/
theorem exists_iso_of_hom (hX : IsSimpleFamily k X) {p q : A ⟶ B} (η : p.hom ≅ q.hom) :
    ∃ e : p ≅ q, Cell.hom e.hom = η.hom := by
  obtain ⟨θ, hθ⟩ := Cell.exists_of_hom hX p q η.hom
  obtain ⟨θ', hθ'⟩ := Cell.exists_of_hom hX q p η.inv
  exact ⟨⟨θ, θ', Cell.ext_hom hX (by simp [hθ, hθ']), Cell.ext_hom hX (by simp [hθ, hθ'])⟩, hθ⟩

end Chart

variable [LocallyLinear k D] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  (hX : IsSimpleFamily k X) (F H : C ⥤ᵖ Chart k X)
  (appD : ∀ a, (F.obj a).obj ⟶ (H.obj a).obj)
  (natD : ∀ {a b : C} (f : a ⟶ b), (F.map f).hom ≫ appD b ≅ appD a ≫ (H.map f).hom)
  (app₀ : ∀ a, (F.obj a).shape ⟶ (H.obj a).shape)
  (nat₀ : ∀ {a b : C} (f : a ⟶ b), (F.map f).shape ≫ app₀ b ≅ app₀ a ≫ (H.map f).shape)

include hX in
/-- Lifts of the components of two natural families can be chosen so that the squares are
cells. -/
theorem Chart.exists_liftOver_natural
    (nnD : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), Cell.hom (F.map₂ η) ▷ appD b ≫ (natD g).hom =
      (natD f).hom ≫ appD a ◁ Cell.hom (H.map₂ η))
    (nn₀ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), Cell.shape (F.map₂ η) ▷ app₀ b ≫ (nat₀ g).hom =
      (nat₀ f).hom ≫ app₀ a ◁ Cell.shape (H.map₂ η))
    (ncompD : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      (natD (f ≫ g)).hom ≫ appD a ◁ Cell.hom (H.mapComp f g).hom =
        Cell.hom (F.mapComp f g).hom ▷ appD c ≫ (α_ _ _ _).hom ≫ (F.map f).hom ◁ (natD g).hom ≫
          (α_ _ _ _).inv ≫ (natD f).hom ▷ (H.map g).hom ≫ (α_ _ _ _).hom)
    (ncomp₀ : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      (nat₀ (f ≫ g)).hom ≫ app₀ a ◁ Cell.shape (H.mapComp f g).hom =
        Cell.shape (F.mapComp f g).hom ▷ app₀ c ≫ (α_ _ _ _).hom ≫
          (F.map f).shape ◁ (nat₀ g).hom ≫
          (α_ _ _ _).inv ≫ (nat₀ f).hom ▷ (H.map g).shape ≫ (α_ _ _ _).hom)
    {P : Type*} {pt : P → C} {I : P → C → Type*} (e : ∀ {p a}, I p a → (pt p ⟶ a))
    (hinj : ∀ a {Y : GradedTwoVect k G} {φ ψ : (F.obj a).shape ⟶ Y} (η θ : φ ⟶ ψ),
      (∀ p (i : I p a), (F.map (e i)).shape ◁ η = (F.map (e i)).shape ◁ θ) → η = θ)
    (hsurj : ∀ a {Y : GradedTwoVect k G} {φ ψ : (F.obj a).shape ⟶ Y}
      (m : ∀ p (i : I p a), (F.map (e i)).shape ≫ φ ⟶ (F.map (e i)).shape ≫ ψ),
      ∃ η : φ ⟶ ψ, ∀ p i, (F.map (e i)).shape ◁ η = m p i)
    (hdec : ∀ p a (f : pt p ⟶ a), ∃ (n : ℕ) (j : Fin n → I p a) (ι : ∀ l, e (j l) ⟶ f)
      (π : ∀ l, (F.map f).shape ⟶ (F.map (e (j l))).shape),
      ∑ l, π l ≫ Cell.shape (F.map₂ (ι l)) = 𝟙 _)
    (raw : ∀ a, Nonempty (LiftOver (appD a) (app₀ a))) :
    ∃ r : ∀ a, LiftOver (appD a) (app₀ a), ∀ {a b : C} (f : a ⟶ b),
      IsOver (F.map f ≫ (r b).lift) ((r a).lift ≫ H.map f) (natD f).hom (nat₀ f).hom := by
  let r₀ := fun a => (raw a).some
  -- the squares at the generators
  choose θ hθ using fun a p (i : I p a) => exists_iso_of_hom hX
    (p := F.map (e i) ≫ (r₀ a).lift) (q := (r₀ (pt p)).lift ≫ H.map (e i)) (natD (e i))
  -- the automorphisms that make them the given ones
  have hζ : ∀ a, ∃ ζ : app₀ a ≅ app₀ a, ∀ p (i : I p a),
      (F.map (e i)).shape ◁ ζ.inv = (nat₀ (e i)).hom ≫ Cell.shape (θ a p i).inv := fun a => by
    obtain ⟨η, hη⟩ := hsurj a fun p i => (nat₀ (e i)).hom ≫ Cell.shape (θ a p i).inv
    obtain ⟨η', hη'⟩ := hsurj a fun p i => Cell.shape (θ a p i).hom ≫ (nat₀ (e i)).inv
    refine ⟨⟨η', η, hinj a _ _ fun p i => ?_, hinj a _ _ fun p i => ?_⟩, hη⟩
    · rw [whiskerLeft_comp, hη', hη, whiskerLeft_id, Category.assoc, Iso.inv_hom_id_assoc,
        ← comp₂_shape, Iso.hom_inv_id, id₂_shape]
      rfl
    · rw [whiskerLeft_comp, hη, hη', whiskerLeft_id, Category.assoc, ← Category.assoc
        (Cell.shape (θ a p i).inv), ← comp₂_shape, Iso.inv_hom_id, id₂_shape]
      simp
  choose ζ hζ using hζ
  let r := fun a => (r₀ a).twist (ζ a)
  -- the squares out of the special objects
  choose σ hσ using fun p a (f : pt p ⟶ a) => Cell.exists_of_hom hX
    (F.map f ≫ (r a).lift) ((r₀ (pt p)).lift ≫ H.map f) (natD f).hom
  have hgen : ∀ p a (i : I p a), Cell.shape (σ p a (e i)) = (nat₀ (e i)).hom := fun p a i => by
    have h : σ p a (e i) = F.map (e i) ◁ ((r₀ a).twistIso (ζ a)).inv ≫ (θ a p i).hom :=
      Cell.ext_hom hX (by
        rw [hσ, comp₂_hom, hθ]
        change _ = (F.map (e i)).hom ◁ 𝟙 _ ≫ _
        rw [whiskerLeft_id, Category.id_comp])
    rw [h, comp₂_shape]
    change (F.map (e i)).shape ◁ (ζ a).inv ≫ _ = _
    rw [hζ, Category.assoc, ← comp₂_shape, Iso.inv_hom_id, id₂_shape]
    exact Category.comp_id _
  have hpt : ∀ p a (f : pt p ⟶ a), Cell.shape (σ p a f) = (nat₀ f).hom := fun p a f => by
    obtain ⟨n, j, ι, π, hπ⟩ := hdec p a f
    have hs : ∀ l, Cell.shape (F.map₂ (ι l)) ▷ app₀ a ≫ Cell.shape (σ p a f) =
        Cell.shape (F.map₂ (ι l)) ▷ app₀ a ≫ (nat₀ f).hom := fun l => by
      have h : F.map₂ (ι l) ▷ (r a).lift ≫ σ p a f =
          σ p a (e (j l)) ≫ (r₀ (pt p)).lift ◁ H.map₂ (ι l) := Cell.ext_hom hX (by
        change _ ▷ appD a ≫ _ = _ ≫ appD (pt p) ◁ _
        rw [hσ, hσ]
        exact nnD (ι l))
      have h' := congrArg Cell.shape h
      change _ ▷ app₀ a ≫ _ = _ ≫ app₀ (pt p) ◁ _ at h'
      rw [h', hgen, nn₀]
    have hid : ∑ l, π l ▷ app₀ a ≫ Cell.shape (F.map₂ (ι l)) ▷ app₀ a = 𝟙 _ := by
      have := postcomp_additive k (F.obj (pt p)).shape (app₀ a)
      simp only [← comp_whiskerRight]
      exact ((postcomp _ (app₀ a)).map_sum _ _).symm.trans
        ((congrArg (postcomp _ (app₀ a)).map hπ).trans (CategoryTheory.Functor.map_id _ _))
    refine (Category.id_comp _).symm.trans (((congrArg (· ≫ Cell.shape (σ p a f)) hid.symm).trans
      ?_).trans ((congrArg (· ≫ (nat₀ f).hom) hid).trans (Category.id_comp _)))
    erw [Preadditive.sum_comp, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun l _ => (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hs l)).trans (Category.assoc _ _ _).symm)
  -- all squares
  refine ⟨r, fun {a b} f => ?_⟩
  obtain ⟨τ, hτ⟩ := Cell.exists_of_hom hX (F.map f ≫ (r b).lift) ((r a).lift ≫ H.map f)
    (natD f).hom
  suffices hs : Cell.shape τ = (nat₀ f).hom by
    rw [← hτ, ← hs]
    exact τ.over
  refine hinj a _ _ fun p i => ?_
  have h : σ p b (e i ≫ f) ≫ (r₀ (pt p)).lift ◁ (H.mapComp (e i) f).hom =
      (F.mapComp (e i) f).hom ▷ (r b).lift ≫ (α_ _ _ _).hom ≫ F.map (e i) ◁ τ ≫
        (α_ _ _ _).inv ≫ σ p a (e i) ▷ H.map f ≫ (α_ _ _ _).hom := Cell.ext_hom hX (by
    change _ ≫ appD (pt p) ◁ _ = _ ▷ appD b ≫ (α_ _ _ _).hom ≫ _ ◁ _ ≫ (α_ _ _ _).inv ≫
      _ ▷ _ ≫ (α_ _ _ _).hom
    rw [hσ, hσ, hτ]
    exact ncompD (e i) f)
  have h' := congrArg Cell.shape h
  change _ ≫ app₀ (pt p) ◁ _ = _ ▷ app₀ b ≫ (α_ _ _ _).hom ≫ _ ◁ _ ≫ (α_ _ _ _).inv ≫
    _ ▷ _ ≫ (α_ _ _ _).hom at h'
  rw [hpt, hgen, ncomp₀] at h'
  have : IsIso (Cell.shape (F.mapComp (e i) f).hom) := ⟨Cell.shape (F.mapComp (e i) f).inv,
    by rw [← comp₂_shape, Iso.hom_inv_id, id₂_shape], by rw [← comp₂_shape, Iso.inv_hom_id,
      id₂_shape]⟩
  refine ((cancel_mono ((α_ _ _ _).inv ≫ (nat₀ (e i)).hom ▷ (H.map f).shape ≫ (α_ _ _ _).hom)).1
    ((cancel_epi (Cell.shape (F.mapComp (e i) f).hom ▷ app₀ b ≫ (α_ _ _ _).hom)).1 ?_))
  change _ = _ ▷ app₀ b ≫ (α_ _ _ _).hom ≫ _ ◁ _ ≫ (α_ _ (app₀ a) _).inv ≫ _ at h'
  simpa using h'.symm

end HigherFusion

end
