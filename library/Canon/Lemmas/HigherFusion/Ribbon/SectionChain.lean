import Canon.Lemmas.HigherFusion.Ribbon.PseudoSection
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Functor.Category

/-!
# Pseudosections along diagrams of arrows with a common end

A pseudosection gives, along a diagram of objects with elements over them and with compatible
arrows to one object, a functor to the category over that object.  It is functorial in the
pseudosection.

## Main definitions

* `HigherFusion.PseudoSection.step`: the isomorphism along an arrow between named elements.
* `HigherFusion.PseudoSection.along`: the functor along a diagram.

## Main results

* `HigherFusion.PseudoSection.eq_of_obj_heq`, `HigherFusion.PseudoSection.hom_heq`: extensionality.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace HigherFusion.PseudoSection

variable {D : Type} [SmallCategory D] {P : D ⥤ Type w} {K : D ⥤ Cat.{v, u}}

/-- Pseudosections with the same objects and the same isomorphisms are equal. -/
theorem eq_of_obj_heq {φ ψ : PseudoSection P K} (hobj : ∀ {d : D} (x : P.obj d), φ.obj x = ψ.obj x)
    (hiso : ∀ {d d' : D} (f : d ⟶ d') (x : P.obj d), HEq (φ.iso f x).hom (ψ.iso f x).hom) :
    φ = ψ := by
  obtain ⟨o, i, _, _⟩ := φ
  obtain ⟨o', i', _, _⟩ := ψ
  obtain rfl : @o = @o' := funext fun d => funext fun x => hobj x
  obtain rfl : @i = @i' := funext fun d => funext fun d' => funext fun f => funext fun x =>
    Iso.ext (_root_.eq_of_heq (hiso f x))
  rfl

/-- Morphisms between equal pseudosections with the same components are equal. -/
theorem hom_heq {φ φ' ψ ψ' : PseudoSection P K} (h : φ = φ') (h' : ψ = ψ') {a : φ ⟶ ψ}
    {b : φ' ⟶ ψ'} (hab : ∀ {d : D} (x : P.obj d), HEq (a.app x) (b.app x)) : HEq a b := by
  subst h h'
  exact heq_of_eq (hom_ext fun x => _root_.eq_of_heq (hab x))

/-- The isomorphism of a pseudosection along an arrow between named elements. -/
def step (φ : PseudoSection P K) {d d' : D} (f : d ⟶ d') {x : P.obj d} {y : P.obj d'}
    (h : P.map f x = y) : (K.map f).toFunctor.obj (φ.obj x) ⟶ φ.obj y :=
  (φ.iso f x).hom ≫ eqToHom (congrArg φ.obj h)

/-- Along an identity it is the identity. -/
theorem step_id (φ : PseudoSection P K) {d : D} {x : P.obj d} (h : P.map (𝟙 d) x = x) :
    φ.step (𝟙 d) h = eqToHom (by simp) := by
  simp [step, φ.iso_id]

/-- Along a composite it is the composite. -/
theorem step_comp (φ : PseudoSection P K) {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'')
    {x : P.obj d} {y : P.obj d'} {z : P.obj d''} (h : P.map f x = y) (h' : P.map g y = z)
    (h'' : P.map (f ≫ g) x = z) :
    φ.step (f ≫ g) h'' =
      eqToHom (by simp) ≫ (K.map g).toFunctor.map (φ.step f h) ≫ φ.step g h' := by
  subst h h'
  simp [step, φ.iso_comp]

/-- It depends only on the arrow. -/
theorem step_heq (φ : PseudoSection P K) {d d' : D} {f f' : d ⟶ d'} (e : f = f') {x : P.obj d}
    {y : P.obj d'} (h : P.map f x = y) (h' : P.map f' x = y) :
    HEq (φ.step f h) (φ.step f' h') := by
  subst e
  rfl

/-- A morphism of pseudosections commutes with it. -/
theorem step_naturality {φ ψ : PseudoSection P K} (a : φ ⟶ ψ) {d d' : D} (f : d ⟶ d')
    {x : P.obj d} {y : P.obj d'} (h : P.map f x = y) :
    φ.step f h ≫ a.app y = (K.map f).toFunctor.map (a.app x) ≫ ψ.step f h := by
  subst h
  simpa [step] using a.naturality f x

/-- A functor does not see an equality in front, up to endpoints. -/
theorem map_eqToHom_comp_heq {C C' : Type*} [Category C] [Category C'] (F : C ⥤ C') {a b c : C}
    (h : a = b) (f : b ⟶ c) : HEq (F.map (eqToHom h ≫ f)) (F.map f) := by
  subst h
  simp

/-- Natural transformations between equal functors with the same components are equal. -/
theorem natTrans_heq {C C' : Type*} [Category C] [Category C'] {F F' G G' : C ⥤ C'} (hF : F = F')
    (hG : G = G') {a : F ⟶ G} {b : F' ⟶ G'} (h : ∀ j, HEq (a.app j) (b.app j)) : HEq a b := by
  subst hF hG
  exact heq_of_eq (NatTrans.ext (funext fun j => _root_.eq_of_heq (h j)))

section Along

variable {J : Type} [Category J] {σ : J ⥤ D} {e : D} (c : ∀ j, σ.obj j ⟶ e)
  (hc : ∀ {i j : J} (f : i ⟶ j), σ.map f ≫ c j = c i) (x : ∀ j, P.obj (σ.obj j))
  (hx : ∀ {i j : J} (f : i ⟶ j), P.map (σ.map f) (x i) = x j)

include hc hx

/-- The functor of a pseudosection along a diagram. -/
def alongObj (φ : PseudoSection P K) : J ⥤ K.obj e where
  obj j := (K.map (c j)).toFunctor.obj (φ.obj (x j))
  map {i j} f := eqToHom (by rw [← hc f]; simp) ≫
    (K.map (c j)).toFunctor.map (φ.step (σ.map f) (hx f))
  map_id j := by
    have e₁ : φ.step (σ.map (𝟙 j)) (hx (𝟙 j)) = eqToHom (by simp) := _root_.eq_of_heq
      ((φ.step_heq (σ.map_id j) (hx _) (by simp)).trans
        ((heq_of_eq (φ.step_id (by simp))).trans ((eqToHom_heq_id_cod _ _ _).trans
          (eqToHom_heq_id_cod _ _ _).symm)))
    simp [e₁, eqToHom_map]
  map_comp {i j l} f g := by
    have e₁ : φ.step (σ.map (f ≫ g)) (hx (f ≫ g)) =
        eqToHom (by simp) ≫ φ.step (x := x i) (y := x l) (σ.map f ≫ σ.map g)
          (by simp [hx]) := _root_.eq_of_heq
      ((φ.step_heq (σ.map_comp f g) _ _).trans (eqToHom_comp_heq _ _).symm)
    have e₂ : ∀ {a b : K.obj (σ.obj j)} (u : a ⟶ b), (K.map (c j)).toFunctor.map u =
        eqToHom (by rw [← hc g]; simp) ≫
          (K.map (c l)).toFunctor.map ((K.map (σ.map g)).toFunctor.map u) ≫
            eqToHom (by rw [← hc g]; simp) := fun {a b} u => by
      have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor
        ((congrArg K.map (hc g)).symm.trans (K.map_comp _ _))) u
      simpa using h
    rw [e₁, φ.step_comp (σ.map f) (σ.map g) (hx f) (hx g), e₂]
    simp [eqToHom_map]

/-- **The functor along a diagram, functorially in the pseudosection.** -/
def along : PseudoSection P K ⥤ (J ⥤ K.obj e) where
  obj := alongObj c hc x hx
  map {φ ψ} a :=
    { app := fun j => (K.map (c j)).toFunctor.map (a.app (x j))
      naturality := fun i j f => by
        have e₂ : (K.map (c i)).toFunctor.map (a.app (x i)) = eqToHom (by rw [← hc f]; simp) ≫
            (K.map (c j)).toFunctor.map ((K.map (σ.map f)).toFunctor.map (a.app (x i))) ≫
              eqToHom (by rw [← hc f]; simp) := by
          have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor
            ((congrArg K.map (hc f)).symm.trans (K.map_comp _ _))) (a.app (x i))
          simpa using h
        dsimp [alongObj]
        rw [Category.assoc, ← Functor.map_comp, step_naturality a, Functor.map_comp, e₂]
        simp }
  map_id φ := NatTrans.ext (funext fun j => (K.map (c j)).toFunctor.map_id _)
  map_comp a b := NatTrans.ext (funext fun j => (K.map (c j)).toFunctor.map_comp _ _)

end Along

/-- Along a part of a diagram, pushed to a further object, it is the part of the functor. -/
theorem along_restrict {J J' : Type} [Category J] [Category J'] {σ : J ⥤ D} (F : J' ⥤ J)
    {e e' : D} (w : e' ⟶ e) (c : ∀ j, σ.obj j ⟶ e)
    (hc : ∀ {i j : J} (f : i ⟶ j), σ.map f ≫ c j = c i) (c' : ∀ j, σ.obj (F.obj j) ⟶ e')
    (hc' : ∀ {i j : J'} (f : i ⟶ j), σ.map (F.map f) ≫ c' j = c' i)
    (hw : ∀ j, c' j ≫ w = c (F.obj j)) (x : ∀ j, P.obj (σ.obj j))
    (hx : ∀ {i j : J} (f : i ⟶ j), P.map (σ.map f) (x i) = x j)
    (x' : ∀ j, P.obj (σ.obj (F.obj j))) (hxx : ∀ j, x' j = x (F.obj j))
    (hx' : ∀ {i j : J'} (f : i ⟶ j), P.map (σ.map (F.map f)) (x' i) = x' j) :
    along (σ := F ⋙ σ) c' hc' x' hx' ⋙ (Functor.whiskeringRight _ _ _).obj (K.map w).toFunctor =
      along c hc x hx (K := K) ⋙ (Functor.whiskeringLeft _ _ _).obj F := by
  obtain rfl : x' = fun j => x (F.obj j) := funext hxx
  have e₁ : ∀ (j : J') {a b : K.obj (σ.obj (F.obj j))} (u : a ⟶ b),
      HEq ((K.map w).toFunctor.map ((K.map (c' j)).toFunctor.map u))
        ((K.map (c (F.obj j))).toFunctor.map u) := fun j {a b} u => by
    rw [← hw j, Functor.congr_hom (congrArg Cat.Hom.toFunctor (K.map_comp (c' j) w)) u]
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  have hobj : ∀ φ : PseudoSection P K,
      (along (σ := F ⋙ σ) c' hc' _ hx' ⋙
        (Functor.whiskeringRight _ _ _).obj (K.map w).toFunctor).obj φ =
      (along c hc x hx (K := K) ⋙ (Functor.whiskeringLeft _ _ _).obj F).obj φ := fun φ => by
    refine CategoryTheory.Functor.hext (fun j => ?_) fun i j f => ?_
    · change (K.map w).toFunctor.obj ((K.map (c' j)).toFunctor.obj _) = _
      simp [along, alongObj, ← hw]
    · exact (map_eqToHom_comp_heq _ _ _).trans ((e₁ j _).trans (eqToHom_comp_heq _ _).symm)
  exact CategoryTheory.Functor.hext hobj fun φ ψ a => natTrans_heq (hobj φ) (hobj ψ) fun j => e₁ j _

end HigherFusion.PseudoSection

end
