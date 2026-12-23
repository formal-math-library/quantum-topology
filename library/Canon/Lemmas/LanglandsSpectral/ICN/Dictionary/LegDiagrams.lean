import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Displacements

/-!
# Diagrams of torsors from legs

Over a diagram of algebras, torsors with a map of algebras to each vertex and, for every arrow, a
leg to the pushed torsor of its target make a diagram of pushed torsors once the legs compose.
A transformation out of it is given by maps out of the torsors that commute with the legs.

## Main definitions

* `LanglandsSpectral.LocallyTrivialTorsor.LegSystem`: the legs.
* `LanglandsSpectral.LocallyTrivialTorsor.LegSystem.diagram`: the diagram.

## Main results

* `LanglandsSpectral.LocallyTrivialTorsor.LegSystem.exists_natTrans`, `exists_natIso`
-/

noncomputable section

universe u v w

open CategoryTheory
open HopfAlgebra

open DerivedGeometry DerivedGeometry.LocallyTrivialTorsor

namespace LanglandsSpectral.LocallyTrivialTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {K : Type w} [Category.{v} K]

/-- Torsors with maps to the algebras of a diagram and legs along its arrows. -/
structure LegSystem (D : K ⥤ CommAlgCat.{u} k) where
  /-- The torsors. -/
  obj : K → LocallyTrivialTorsor k H
  /-- The maps of algebras. -/
  value : ∀ z, (obj z).base ⟶ D.obj z
  /-- The legs. -/
  leg : ∀ {z z' : K} (_ : z ⟶ z'), obj z ⟶ pushObj (obj z') (value z')
  /-- They lie over the arrows. -/
  base_leg : ∀ {z z' : K} (f : z ⟶ z'), (leg f).base = value z ≫ D.map f

namespace LegSystem

variable {D : K ⥤ CommAlgCat.{u} k} (L : LegSystem (H := H) D)

/-- The map of pushed torsors of an arrow. -/
def map {z z' : K} (f : z ⟶ z') :
    pushObj (L.obj z) (L.value z) ⟶ pushObj (L.obj z') (L.value z') :=
  pushLift (L.leg f) (D.map f) (L.base_leg f).symm

/-- Its composite with the map to the pushed torsor. -/
@[reassoc]
theorem pushHom_map {z z' : K} (f : z ⟶ z') : pushHom (L.obj z) (L.value z) ≫ L.map f = L.leg f :=
  pushHom_pushLift _ _ _

variable (hid : ∀ z, L.leg (𝟙 z) = pushHom (L.obj z) (L.value z))
  (hcomp : ∀ {x y z : K} (f : x ⟶ y) (g : y ⟶ z), L.leg (f ≫ g) = L.leg f ≫ L.map g)

/-- **The diagram of torsors of composable legs**, strictly over the algebras. -/
def diagram : K ⥤ LocallyTrivialTorsor k H where
  obj z := pushObj (L.obj z) (L.value z)
  map f := L.map f
  map_id z := hom_ext_of_comp (pushHom (L.obj z) (L.value z)) (D.map_id z)
    ((L.pushHom_map _).trans ((hid z).trans (Category.comp_id _).symm))
  map_comp {x _ _} f g := hom_ext_of_comp (pushHom (L.obj x) (L.value x)) (D.map_comp f g)
    ((L.pushHom_map _).trans ((hcomp f g).trans
      ((congrArg (· ≫ L.map g) (L.pushHom_map f).symm).trans (Category.assoc _ _ _))))

variable {L hid hcomp} {S : K ⥤ LocallyTrivialTorsor k H}

/-- **Maps out of the torsors that commute with the legs give a transformation.** -/
theorem exists_natTrans (b : D ⟶ S ⋙ forget k H) (u : ∀ z, L.obj z ⟶ S.obj z)
    (hu : ∀ z, L.value z ≫ b.app z = (u z).base)
    (h : ∀ {z z' : K} (f : z ⟶ z'),
      u z ≫ S.map f = L.leg f ≫ pushLift (u z') (b.app z') (hu z')) :
    ∃ θ : L.diagram hid hcomp ⟶ S, (∀ z, (θ.app z).base = b.app z) ∧
      ∀ z, pushHom (L.obj z) (L.value z) ≫ θ.app z = u z := by
  refine ⟨{ app := fun z ↦ pushLift (u z) (b.app z) (hu z), naturality := fun z z' f ↦ ?_ },
    fun _ ↦ rfl, fun z ↦ pushHom_pushLift (u z) (b.app z) (hu z)⟩
  refine hom_ext_of_comp (pushHom (L.obj z) (L.value z)) (b.naturality f) ?_
  change pushHom (L.obj z) (L.value z) ≫ L.map f ≫ _ =
    pushHom (L.obj z) (L.value z) ≫ pushLift (u z) (b.app z) (hu z) ≫ S.map f
  rw [L.pushHom_map_assoc, pushHom_pushLift_assoc (u z) (b.app z) (hu z)]
  exact (h f).symm

/-- Over isomorphisms of algebras it is an isomorphism. -/
theorem exists_natIso (b : D ≅ S ⋙ forget k H) (u : ∀ z, L.obj z ⟶ S.obj z)
    (hu : ∀ z, L.value z ≫ b.hom.app z = (u z).base)
    (h : ∀ {z z' : K} (f : z ⟶ z'),
      u z ≫ S.map f = L.leg f ≫ pushLift (u z') (b.hom.app z') (hu z')) :
    ∃ θ : L.diagram hid hcomp ≅ S, (∀ z, (θ.hom.app z).base = b.hom.app z) ∧
      ∀ z, pushHom (L.obj z) (L.value z) ≫ θ.hom.app z = u z := by
  obtain ⟨θ, hθ, hθu⟩ := exists_natTrans (hid := hid) (hcomp := hcomp) b.hom u hu h
  have : ∀ z, IsIso (θ.app z) := fun z ↦ by
    have : IsIso (θ.app z).base := by
      rw [hθ z]
      exact ((b.app z)).isIso_hom
    exact isIso_of_isIso_base _
  have := NatIso.isIso_of_isIso_app θ
  exact ⟨asIso θ, hθ, hθu⟩

end LegSystem

end LanglandsSpectral.LocallyTrivialTorsor

end
