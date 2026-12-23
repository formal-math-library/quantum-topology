import Canon.Lemmas.SharedLemmasB.Proofs.TemperleyLiebCategory
import Canon.Lemmas.TemperleyLieb.Monoidal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Monoidal

/-!
# The Temperley–Lieb category of diagrams and that of planar matchings

The Temperley–Lieb category is defined twice in the library. The morphisms of
`TemperleyLiebB.TLCat` are the combinations of diagrams, those of `Canon.TLCat` the combinations of
planar matchings. Reading a diagram as the matching of its endpoints is an isomorphism of linear
monoidal categories.

## Main definitions

* `Published.Links.TemperleyLiebCategory.equivalence`: the isomorphism, as an equivalence.
* `Published.Links.TemperleyLiebCategory.monoidal`: its monoidal structure, by identities.

## Main results

* `Published.Links.TemperleyLiebCategory.tlCat`: the equivalence is bijective on objects and on
  morphisms, is linear, takes each diagram to its matching and respects juxtaposition.
-/

open CategoryTheory MonoidalCategory TemperleyLiebB

universe u

noncomputable section

namespace Published.Links.TemperleyLiebCategory

section

variable (k : Type u) [CommRing k] (δ : k)

/-- The equivalence from the category of diagrams `TemperleyLiebB.TLCat` to the category of planar
matchings `Canon.TLCat`: it keeps the number of points of an object and reads a diagram as the
matching of its endpoints. -/
def equivalence : TLCat k δ ≌ Canon.TLCat δ where
  functor := SharedLemmasB.tlFunctor k δ
  inverse :=
    { obj X := TLCat.obj k δ X.n
      map {X Y} f := (SharedLemmasB.toMatchings k δ X.n Y.n).symm f
      map_id X := (LinearEquiv.symm_apply_eq _).2 ((SharedLemmasB.tlFunctor k δ).map_id X.n).symm
      map_comp {X Y Z} f g := by
        refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (SharedLemmasB.toMatchings_compose
          ((SharedLemmasB.toMatchings k δ X.n Y.n).symm f)
          ((SharedLemmasB.toMatchings k δ Y.n Z.n).symm g)).symm)
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] }
  unitIso := NatIso.ofComponents (fun n => Iso.refl n) fun {m n} f => by
    refine (Category.comp_id f).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact ((SharedLemmasB.toMatchings k δ m n).symm_apply_apply f).symm
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) fun {X Y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp f).symm)
    exact (SharedLemmasB.toMatchings k δ X.n Y.n).apply_symm_apply f
  functor_unitIso_comp n := (Category.comp_id _).trans ((SharedLemmasB.tlFunctor k δ).map_id n)

end

variable {k : Type u} [CommRing k] {δ : k} {m n m' n' : ℕ}

/-- The matching of two diagrams side by side is that of the first beside that of the second. -/
theorem toMatching_tensor (a : Diagram m n) (b : Diagram m' n') :
    Diagram.toMatching (a.tensor b) = (Diagram.toMatching a).tensor (Diagram.toMatching b) :=
  Canon.PlanarMatching.ext rfl

/-- The equivalence takes a diagram, as a morphism, to its planar matching. -/
theorem equivalence_map_single (a : Diagram m n) :
    (equivalence k δ).functor.map
        (show TLCat.obj k δ m ⟶ TLCat.obj k δ n from Finsupp.single a 1) =
      Canon.TL.diagram δ (Diagram.toMatching a) :=
  SharedLemmasB.toMatchings_single a 1

/-- Reading diagrams as planar matchings respects the juxtaposition of combinations of diagrams. -/
theorem toMatchings_tensorLin (f : Diagram m n →₀ k) (g : Diagram m' n' →₀ k) :
    SharedLemmasB.toMatchings k δ (m + m') (n + n') (tensorLin f g) =
      Canon.TL.tensorHom δ (SharedLemmasB.toMatchings k δ m n f)
        (SharedLemmasB.toMatchings k δ m' n' g) := by
  induction f using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero₂, map_zero, map_zero, Canon.TL.zero_tensorHom]
  | add f f' hf hf' =>
    rw [LinearMap.map_add₂, map_add, map_add, Canon.TL.add_tensorHom, hf, hf']
  | single a r =>
    induction g using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, Canon.TL.tensorHom_zero]
    | add g g' hg hg' => rw [map_add, map_add, map_add, Canon.TL.tensorHom_add, hg, hg']
    | single b s =>
      rw [tensorLin_single_single, SharedLemmasB.toMatchings_single, SharedLemmasB.toMatchings_single,
        SharedLemmasB.toMatchings_single, toMatching_tensor]
      exact (Canon.TL.tensorHom_single ..).symm

/-- The equivalence takes the juxtaposition of two morphisms to the juxtaposition of their
images. -/
theorem equivalence_map_tensorHom (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (g : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    (equivalence k δ).functor.map (f ⊗ₘ g) =
      (equivalence k δ).functor.map f ⊗ₘ (equivalence k δ).functor.map g :=
  toMatchings_tensorLin f g

/-- The equivalence takes an identification of equal objects to the same identification. -/
theorem equivalence_map_eqToHom (h : m = n) :
    (equivalence k δ).functor.map (eqToHom (congrArg (TLCat.obj k δ) h)) =
      eqToHom (congrArg (Canon.TLCat.of δ) h) := by
  subst h
  exact (equivalence k δ).functor.map_id _

variable (k δ) in
/-- The equivalence is monoidal: the tensor products of objects and the unit objects are the same,
and the comparison isomorphisms are identities. -/
@[instance_reducible]
def monoidal : (equivalence k δ).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (Canon.TLCat.of δ 0)
      μIso a b := Iso.refl (Canon.TLCat.of δ (Nat.add a b))
      μIso_hom_natural_left {a b} f c := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Eq.trans ?_ (equivalence_map_tensorHom f (𝟙 (TLCat.obj k δ c))).symm
        exact congrArg ((equivalence k δ).functor.map f ⊗ₘ ·)
          ((equivalence k δ).functor.map_id c).symm
      μIso_hom_natural_right {a b} c f := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Eq.trans ?_ (equivalence_map_tensorHom (𝟙 (TLCat.obj k δ c)) f).symm
        exact congrArg (· ⊗ₘ (equivalence k δ).functor.map f)
          ((equivalence k δ).functor.map_id c).symm
      associativity a b c := by
        refine ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).trans
          (Category.id_comp _)).trans (Eq.trans (equivalence_map_eqToHom (Nat.add_assoc a b c)) ?_)
        exact ((congrArg₂ (· ≫ ·) rfl ((congrArg₂ (· ≫ ·) (whiskerLeft_id _ _) rfl).trans
          (Category.comp_id _))).trans (Category.comp_id _)).symm
      left_unitality a :=
        ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).trans
          ((Category.id_comp _).trans (equivalence_map_eqToHom (Nat.zero_add a)))).symm
      right_unitality a :=
        ((congrArg₂ (· ≫ ·) (whiskerLeft_id _ _) (Category.id_comp _)).trans
          ((Category.id_comp _).trans (equivalence_map_eqToHom (Nat.add_zero a)))).symm }

variable (k δ) in
/-- **The two Temperley–Lieb categories agree.** The equivalence from `TemperleyLiebB.TLCat` to
`Canon.TLCat` is linear, it is bijective on objects, where it keeps the number of points, and on
the morphisms between two objects, it takes each diagram to the matching of its endpoints, and the
juxtaposition of two morphisms to the juxtaposition of their images. -/
theorem tlCat :
    (equivalence k δ).functor.Linear k ∧
      Function.Bijective (equivalence k δ).functor.obj ∧
      (∀ n : ℕ, (equivalence k δ).functor.obj (TLCat.obj k δ n) = Canon.TLCat.of δ n) ∧
      (∀ a b : TLCat k δ,
        Function.Bijective ((equivalence k δ).functor.map : (a ⟶ b) → _)) ∧
      (∀ (m n : ℕ) (a : Diagram m n), (equivalence k δ).functor.map
          (show TLCat.obj k δ m ⟶ TLCat.obj k δ n from Finsupp.single a 1) =
        Canon.TL.diagram δ (Diagram.toMatching a)) ∧
      ∀ (m n m' n' : ℕ) (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
        (g : TLCat.obj k δ m' ⟶ TLCat.obj k δ n'),
        (equivalence k δ).functor.map (tensorHom f g) =
          Canon.TL.tensorHom δ ((equivalence k δ).functor.map f)
            ((equivalence k δ).functor.map g) :=
  ⟨inferInstanceAs ((SharedLemmasB.tlFunctor k δ).Linear k),
    SharedLemmasB.tlFunctor_obj_bijective k δ, fun _ => rfl,
    SharedLemmasB.tlFunctor_map_bijective k δ, fun _ _ => equivalence_map_single,
    fun _ _ _ _ => equivalence_map_tensorHom⟩

end Published.Links.TemperleyLiebCategory
