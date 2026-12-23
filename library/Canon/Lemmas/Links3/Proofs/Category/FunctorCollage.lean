import Canon.Other.Proofs.Lemmas.Category.Collage
import Canon.Published3.CategoryTheory.FunctorCollageCocone

/-!
# The collage of a functor

Some proofs use the collage `Canon.FunctorCollage q` of a functor `q : C ⥤ B`. For categories `C`
and `B` of the same size it is isomorphic to the official collage, by an isomorphism of categories
that leaves the objects and arrows of `C` and `B` and the arrows `q c ⟶ b` as they are. Under this
isomorphism the inclusions of `C` and `B`, the arrows from `c` to `q c`, the functors out of the
collage and the functors between collages are the official ones.

## Main definitions

* `Published3.Links.Collage.toOfficial q`, `Published3.Links.Collage.ofOfficial q`: the isomorphism
  and its inverse.

## Main results

* `Published3.Links.Collage.category_agreement`: the arrows, identities and composites.
* `Published3.Links.Collage.cocone_agreement`: the inclusions and the arrows from `c` to `q c`.
* `Published3.Links.Collage.toOfficial_desc`: the functors out of the collage.
* `Published3.Links.Collage.map_toOfficial`: the functors between collages.
-/

universe v v₃ u u₃

open CategoryTheory

namespace Published3.Links.Collage

variable {C : Type u} [Category.{v} C] {B : Type u} [Category.{v} B] (q : C ⥤ B)

/-- The functor from the collage `Canon.FunctorCollage q` to the official one: the identity on `C`,
on `B` and on the arrows `q c ⟶ b`. -/
def toOfficial : Canon.FunctorCollage q ⥤ FunctorCollage q where
  obj
    | .left c => (FunctorCollage.inclLeft q).obj c
    | .right b => (FunctorCollage.inclRight q).obj b
  map {X Y} f := match X, Y, f with
    | .left _, .left _, f => (FunctorCollage.inclLeft q).map f
    | .right _, .right _, g => (FunctorCollage.inclRight q).map g
    | .left c, .right b, m => (m : q.obj c ⟶ b)
  map_id := by rintro (_ | _) <;> rfl
  map_comp := by
    rintro (_ | _) (_ | _) (_ | _) f g <;> first | rfl | exact PEmpty.elim f | exact PEmpty.elim g

/-- The functor from the official collage of `q` to the collage `Canon.FunctorCollage q`. -/
def ofOfficial : FunctorCollage q ⥤ Canon.FunctorCollage q where
  obj
    | .inl c => .left c
    | .inr b => .right b
  map {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => f
    | .inr _, .inr _, g => g
    | .inl _, .inr _, m => m
  map_id := by rintro (_ | _) <;> rfl
  map_comp := by
    rintro (_ | _) (_ | _) (_ | _) f g <;> first | rfl | exact PEmpty.elim f | exact PEmpty.elim g

/-- **The collage is the official one.** For categories of the same size `toOfficial q` is an
isomorphism of categories, with inverse `ofOfficial q`. So the arrows `Canon.FunctorCollage.Hom` of
the collage correspond one to one to the official arrows, and their identities and composites are
the official ones. -/
theorem category_agreement :
    (toOfficial q ⋙ ofOfficial q = 𝟭 _ ∧ ofOfficial q ⋙ toOfficial q = 𝟭 _) ∧
      (∀ X Y : Canon.FunctorCollage q,
        Function.Bijective fun f : Canon.FunctorCollage.Hom X Y => (toOfficial q).map f) ∧
      (∀ X : Canon.FunctorCollage q, (toOfficial q).map (Canon.FunctorCollage.id X) = 𝟙 _) ∧
      ∀ {X Y Z : Canon.FunctorCollage q} (f : Canon.FunctorCollage.Hom X Y)
        (g : Canon.FunctorCollage.Hom Y Z), (toOfficial q).map (Canon.FunctorCollage.comp f g) =
          (toOfficial q).map f ≫ (toOfficial q).map g := by
  refine ⟨⟨?_, ?_⟩, fun X Y => ?_, (toOfficial q).map_id, (toOfficial q).map_comp⟩
  · exact Canon.FunctorCollage.hext rfl rfl fun _ => HEq.rfl
  · refine Functor.hext (by rintro (_ | _) <;> rfl) ?_
    rintro (_ | _) (_ | _) f <;> first | rfl | exact PEmpty.elim f
  · refine Function.bijective_iff_has_inverse.2 ?_
    cases X <;> cases Y
    · exact ⟨fun f => f, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun f => f, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun f => f, fun f => PEmpty.elim f, fun f => PEmpty.elim f⟩
    · exact ⟨fun f => f, fun _ => rfl, fun _ => rfl⟩

/-- **The inclusions.** The isomorphism carries the inclusions of `C` and `B` into the collage and
the arrows from `c` to `q c` to the official ones. -/
theorem cocone_agreement :
    Canon.FunctorCollage.inclLeft q ⋙ toOfficial q = (FunctorCollage.cocone q).left ∧
      Canon.FunctorCollage.inclRight q ⋙ toOfficial q = (FunctorCollage.cocone q).right ∧
      ∀ c, (toOfficial q).map ((Canon.FunctorCollage.unit q).app c) =
        (FunctorCollage.cocone q).hom.app c :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- **Functors out of the collage.** Functors `F` on `C` and `G` on `B` and a natural transformation
from `F` to `q ⋙ G` give the same functor on both collages. -/
theorem toOfficial_desc {E : Type u₃} [Category.{v₃} E] (F : C ⥤ E) (G : B ⥤ E) (τ : F ⟶ q ⋙ G) :
    toOfficial q ⋙ FunctorCollage.desc { left := F, right := G, hom := τ } =
      Canon.FunctorCollage.desc F G τ :=
  Canon.FunctorCollage.hext rfl rfl fun _ => HEq.rfl

/-- **Functors between collages.** A commuting square of functors gives the same functor between the
collages. -/
theorem map_toOfficial {q} {C' : Type u} [Category.{v} C'] {B' : Type u} [Category.{v} B']
    (q' : C' ⥤ B') (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g) :
    Canon.FunctorCollage.map q' f g h ⋙ toOfficial q' =
      toOfficial q ⋙ FunctorCollage.map f g (eqToHom h) := by
  refine Canon.FunctorCollage.hext rfl rfl fun c => heq_of_eq ?_
  change eqToHom (Functor.congr_obj h c) ≫ g.map (𝟙 (q.obj c)) =
    (𝟙 (q'.obj (f.obj c)) ≫ (eqToHom h).app c) ≫ g.map (𝟙 (q.obj c))
  rw [Category.id_comp, eqToHom_app]

end Published3.Links.Collage
