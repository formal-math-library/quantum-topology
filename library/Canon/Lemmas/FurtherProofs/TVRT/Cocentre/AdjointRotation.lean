/-
The functor to the cocentre of a functor with a rotation.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.TwistedRotation

/-!
# The functor to the cocentre given by a rotation

Let `h : C ⥤ L` be a functor on a rigid monoidal category with a rotation `h (u ⊗ y) ≅ h (y ⊗ u)`,
and let `F` be a left adjoint of `h`. The rotation becomes a rotation of the morphisms out of the
objects `F q`, so that these carry twisted half-braidings.

* `FurtherProofs.TVRT.Rotation.cocentreFunctor`: the functor from `L` to the cocentre of `C`.
* `FurtherProofs.TVRT.HomRotation.isHom_of_comm`: morphisms that commute with the twisted
  half-braidings of two rotations commute with the rotations.
-/

namespace FurtherProofs.TVRT

open CategoryTheory MonoidalCategory TensorCat Pivotal
open DrinfeldCocenter (ofRigid forget halfBraiding)

universe v u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type u'} [Category.{v} L]

section Adjoint

variable {h : C ⥤ L} {F : L ⥤ C} (adj : F ⊣ h) (ρ : Rotation h)

/-- The rotation of the morphisms out of the values of a left adjoint of a functor with a
rotation. -/
def Rotation.homRotation (q : L) : HomRotation (F.obj q) where
  equiv u y := (adj.homEquiv q (u ⊗ y)).trans ((ρ.iso u y).homToEquiv.trans
    (adj.homEquiv q (y ⊗ u)).symm)
  natural_left f y a := by
    change (adj.homEquiv _ _).symm (adj.homEquiv _ _ _ ≫ _) =
      (adj.homEquiv _ _).symm (adj.homEquiv _ _ _ ≫ _) ≫ _
    rw [adj.homEquiv_naturality_right, Category.assoc, ρ.natural_left,
      ← adj.homEquiv_naturality_right_symm, Category.assoc]
  natural_right u _ _ g a := by
    change (adj.homEquiv _ _).symm (adj.homEquiv _ _ _ ≫ _) =
      (adj.homEquiv _ _).symm (adj.homEquiv _ _ _ ≫ _) ≫ _
    rw [adj.homEquiv_naturality_right, Category.assoc, ρ.natural_right,
      ← adj.homEquiv_naturality_right_symm, Category.assoc]
  tensor u v y a := by
    change (adj.homEquiv _ _).symm (adj.homEquiv _ _ _ ≫ _) =
      (adj.homEquiv _ _).symm (adj.homEquiv _ _
        ((adj.homEquiv _ _).symm (adj.homEquiv _ _ _ ≫ _) ≫ _) ≫ _) ≫ _
    rw [← adj.homEquiv_naturality_right_symm, ρ.tensor]
    simp only [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc]

/-- The rotation of the morphisms out of a value of the left adjoint, through the adjunction. -/
theorem Rotation.homEquiv_homRotation (q : L) (u y : C) (a : F.obj q ⟶ u ⊗ y) :
    adj.homEquiv q (y ⊗ u) ((ρ.homRotation adj q).equiv u y a) =
      adj.homEquiv q (u ⊗ y) a ≫ (ρ.iso u y).hom :=
  (adj.homEquiv q (y ⊗ u)).apply_symm_apply _

/-- The left adjoint of a functor with a rotation sends morphisms to morphisms that commute with the
rotations. -/
theorem Rotation.isHom_map {q q' : L} (f : q ⟶ q') :
    HomRotation.IsHom (ρ.homRotation adj q) (ρ.homRotation adj q') (F.map f) := by
  intro u y a
  apply (adj.homEquiv q (y ⊗ u)).injective
  rw [ρ.homEquiv_homRotation, adj.homEquiv_naturality_left, adj.homEquiv_naturality_left,
    ρ.homEquiv_homRotation, Category.assoc]

variable [RightRigidCategory C]

/-- The functor to the cocentre given by the left adjoint of a functor with a rotation. -/
def Rotation.cocentreFunctor : L ⥤ ofRigid C where
  obj q := (ρ.homRotation adj q).toCocentre
  map f := FieldTheoryResults.TVRT.cocentreHomMk (F.map f) fun U =>
    (ρ.isHom_map adj f).twist U (Uᘁ : C) ((Uᘁ : C)ᘁ : C)
  map_id q := FieldTheoryResults.TVRT.cocentre_hom_ext (F.map_id q)
  map_comp f g := FieldTheoryResults.TVRT.cocentre_hom_ext (F.map_comp f g)

end Adjoint

section IsHom

variable {x x' : C} {r : HomRotation x} {r' : HomRotation x'} {f : x ⟶ x'}

/-- A morphism that commutes with the twisted half-braidings of two rotations for one choice of
duals commutes with them for every choice. -/
theorem HomRotation.comm_of_comm {d u w u' w' : C} [ExactPairing d u] [ExactPairing u w]
    [ExactPairing d u'] [ExactPairing u' w']
    (h : f ▷ d ≫ (r'.twist d u w).hom = (r.twist d u w).hom ≫ w ◁ f) :
    f ▷ d ≫ (r'.twist d u' w').hom = (r.twist d u' w').hom ≫ w' ◁ f := by
  have n := r.twist_natural (d := d) (u := u) (w := w) (d' := d) (u' := u') (w' := w') (𝟙 d)
  have n' := r'.twist_natural (d := d) (u := u) (w := w) (d' := d) (u' := u') (w' := w') (𝟙 d)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at n n'
  rw [n, n', reassoc_of% h, whisker_exchange, Category.assoc]

/-- A morphism commutes with two rotations when it commutes with their twisted half-braidings for
the chosen duals. -/
theorem HomRotation.isHom_of_comm [RightRigidCategory C] [LeftRigidCategory C]
    (h : ∀ U : C, f ▷ U ≫ (r'.twist U (Uᘁ : C) ((Uᘁ : C)ᘁ : C)).hom =
      (r.twist U (Uᘁ : C) ((Uᘁ : C)ᘁ : C)).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ f) :
    HomRotation.IsHom r r' f :=
  HomRotation.isHom_of_twist fun u =>
    ⟨(ᘁu : C), (uᘁ : C), inferInstance, inferInstance, HomRotation.comm_of_comm (h (ᘁu : C))⟩

end IsHom

end FurtherProofs.TVRT
