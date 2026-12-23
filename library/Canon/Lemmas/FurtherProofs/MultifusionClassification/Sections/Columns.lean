import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Involutive

/-!
# Columns of the spaces of equivariant functors

Let `D` be a diagram of categories with an involution over the simplex category, in which the
objects of `D n` have a place among the vertices of the `n`-simplex. The strings
`F₀ ⟶ ⋯ ⟶ Fₘ` of equivariant functors on `D` form a simplicial set, which is equivalent to that of
the equivariant functors: a homotopy replaces `Fⱼ` by `Fₘ` one place after the other.

## Main definitions

* `mixFunctor F`: the values of a diagram of functors at places that depend on the object.

## Main results

* `isWeakEquivalence_column`
-/

universe v w p

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

section

variable {P : Type p} [Category.{p} P] {σ : IdInvolution P} {V : Type w} [Category.{v} V]
  {θ : IdInvolution V} {K : Type} [PartialOrder K]

/-- The morphisms of a diagram of equivariant functors compose in each component. -/
theorem EquivariantFunctor.app_comp_app (F : K ⥤ EquivariantFunctor σ θ) {i j k : K} (f : i ⟶ j)
    (g : j ⟶ k) (x : P) :
    (F.map f).hom.app x ≫ (F.map g).hom.app x = (F.map (f ≫ g)).hom.app x :=
  congrArg (fun f => f.hom.app x) (F.map_comp f g).symm

/-- Morphisms of equivariant functors with the same components are equal. -/
theorem EquivariantFunctor.hom_heq {A A' B B' : EquivariantFunctor σ θ} (hA : A = A') (hB : B = B')
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : ∀ x, f.hom.app x ≍ f'.hom.app x) : f ≍ f' := by
  subst hA hB
  exact heq_of_eq (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => eq_of_heq (h x))))

/-- The values of a diagram of equivariant functors at places that depend on the object. -/
def mixFunctor (F : K ⥤ EquivariantFunctor σ θ) : (P ⥤ K) ⥤ EquivariantFunctor σ θ where
  obj a := ⟨Functor.prod' (𝟭 P) (a ⋙ F ⋙ ObjectProperty.ι _) ⋙ evaluationUncurried P V, fun x =>
    (congrArg₂ (· ≫ ·) ((F.obj (a.obj x)).property x)
      (congrArg (fun f => f.hom.app _) (F.map_id _))).trans (Category.comp_id _)⟩
  map {a b} t := ObjectProperty.homMk
    { app := fun x => (F.map (t.app x)).hom.app x
      naturality := fun x y g => by
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
        exact (congrArg (_ ≫ ·) ((EquivariantFunctor.app_comp_app F (a.map g) (t.app y) y).trans
          (EquivariantFunctor.app_comp_app F (t.app x) (b.map g) y).symm)).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
              ((F.map (t.app x)).hom.naturality g))) }
  map_id a := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
    congrArg (fun f => f.hom.app x) (F.map_id (a.obj x))))
  map_comp s t := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
    (EquivariantFunctor.app_comp_app F (s.app x) (t.app x) x).symm))

/-- The values at the same place for all objects. -/
theorem const_mixFunctor {J : Type} [PartialOrder J] (F : K ⥤ EquivariantFunctor σ θ)
    (r : J ⥤ K) : (r ⋙ Functor.const P) ⋙ mixFunctor F = r ⋙ F := by
  have h (j : J) : ((r ⋙ Functor.const P) ⋙ mixFunctor F).obj j = (r ⋙ F).obj j :=
    ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun x y g =>
      ((congrArg (_ ≫ ·) (congrArg (fun f => f.hom.app y) (F.map_id (r.obj j)))).trans
        (Category.comp_id _)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact CategoryTheory.Functor.hext h fun i j f =>
    EquivariantFunctor.hom_heq (h i) (h j) fun _ => HEq.rfl

/-- The place `j` at the start, and the last place at the end. -/
def slidePlace {m : ℕ} (i : Fin 2) (j : Fin (m + 1)) : Fin (m + 1) :=
  if i = 0 then j else Fin.last m

theorem slidePlace_le {m : ℕ} {i i' : Fin 2} (hi : i ≤ i') {j j' : Fin (m + 1)} (hj : j ≤ j') :
    slidePlace i j ≤ slidePlace i' j' := by
  unfold slidePlace
  split <;> split
  · exact hj
  · exact Fin.le_last j
  · rename_i h h'
    exact absurd (Fin.le_zero_iff.1 (hi.trans_eq h')) h
  · exact le_rfl

/-- The places at the start for some objects and at the end for the others. -/
def slidePlaces (m : ℕ) (a : P ⥤ Fin 2) : Fin (m + 1) ⥤ P ⥤ Fin (m + 1) where
  obj j :=
    { obj := fun x => slidePlace (a.obj x) j
      map := fun g => homOfLE (slidePlace_le (leOfHom (a.map g)) le_rfl) }
  map f := { app := fun x => homOfLE (slidePlace_le le_rfl (leOfHom f)) }

theorem slidePlaces_eq {m : ℕ} {a : P ⥤ Fin 2} {r : Fin (m + 1) ⥤ Fin (m + 1)}
    (h : ∀ j x, slidePlace (a.obj x) j = r.obj j) : slidePlaces m a = r ⋙ Functor.const P :=
  CategoryTheory.Functor.ext (fun j => CategoryTheory.Functor.ext (h j) fun _ _ _ =>
    Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _

end

variable {V : Type w} [Category.{v} V] (θ : IdInvolution V)
  (D : SimplexCategory ⥤ InvolutiveCat.{p}) (l : ∀ n, (D.obj n).carrier ⥤ Fin (n.len + 1))
  (hl : ∀ {m n : SimplexCategory} (f : m ⟶ n) (x : (D.obj m).carrier),
    (l n).obj ((D.map f).1.obj x) = f.toOrderHom ((l m).obj x)) (m : SimplexCategory)

/-- The homotopy that replaces the functors of a string by the last one. -/
noncomputable def columnHomotopy :
    (D.op ⋙ functorSpace θ).flip.obj (op m) ⊗ (Δ[1] : SSet.{max p w v}) ⟶
      (D.op ⋙ functorSpace θ).flip.obj (op m) where
  app n := ↾fun p => slidePlaces m.len (l n.unop ⋙
    (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone.functor) ⋙
      mixFunctor (p.1 : ComposableArrows (EquivariantFunctor (D.obj n.unop).involution θ) m.len)
  naturality n n' f := by
    ext p
    have h (ω : n.unop ⟶ ⦋1⦌) : l n'.unop ⋙ (f.unop ≫ ω).toOrderHom.monotone.functor =
        (D.map f.unop).1 ⋙ l n.unop ⋙ ω.toOrderHom.monotone.functor :=
      CategoryTheory.Functor.ext (fun x => congrArg ω.toOrderHom (hl f.unop x).symm)
        fun _ _ _ => Subsingleton.elim _ _
    exact congrArg (fun a => slidePlaces m.len a ⋙ mixFunctor
      ((p.1 : ComposableArrows (EquivariantFunctor (D.obj n.unop).involution θ) m.len) ⋙
        EquivariantFunctor.restrict (D.map f.unop).1 θ (D.map f.unop).2))
      (h (SSet.stdSimplex.objEquiv p.2))

include hl in
/-- Strings of functors on categories over the standard simplices are equivalent to the
functors. -/
theorem isWeakEquivalence_column :
    IsWeakEquivalence (X := (D.op ⋙ functorSpace θ).flip.obj (op ⦋0⦌))
      (Y := (D.op ⋙ functorSpace θ).flip.obj (op m))
      ((D.op ⋙ functorSpace θ).flip.map (m.const ⦋0⦌ 0).op) := by
  refine isWeakEquivalence_of_homotopyInverse _
    ((D.op ⋙ functorSpace θ).flip.map (SimplexCategory.const ⦋0⦌ m (Fin.last m.len)).op) ?_
    (HomotopyClass.mk_eq_of_homotopy
      { h := columnHomotopy θ D l hl m
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
  · exact congrArg HomotopyClass.mk (((D.op ⋙ functorSpace θ).flip.map_comp _ _).symm.trans
      ((congrArg (D.op ⋙ functorSpace θ).flip.map (congrArg Quiver.Hom.op
        (Subsingleton.elim _ (𝟙 ⦋0⦌)))).trans ((D.op ⋙ functorSpace θ).flip.map_id _)))
  · ext n F
    exact (congrArg (· ⋙ mixFunctor _) (slidePlaces_eq (r := 𝟭 _) fun _ _ => rfl)).trans
      (const_mixFunctor F (𝟭 _))
  · ext n F
    exact (congrArg (· ⋙ mixFunctor _) (slidePlaces_eq
      (r := (m.const m (Fin.last m.len)).toOrderHom.monotone.functor) fun _ _ => rfl)).trans
        (const_mixFunctor F _)
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end FurtherProofs.MultifusionClassification
