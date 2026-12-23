/-
Lifts of monoidal isomorphisms along pairs of functors.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Lifts of monoidal isomorphisms

Let `S` and `T` be braided functors with one source and one target. When isomorphisms from the two
values at an object lift to isomorphisms from the object, monoidal isomorphisms from the composites
of a braided functor with `S` and `T` lift to a monoidal isomorphism from this functor.

## Main results

* `FurtherNotions.exists_braided_lift`: the lift.
-/

open CategoryTheory

namespace FurtherNotions

variable {C X Y : Type*} [Category* C] [Category* X] [Category* Y]

/-- A functor with its values replaced along lifts of an isomorphism has the given composite. -/
theorem exists_copyObj_comp_eq {S : X ⥤ Y} {F : C ⥤ X} {G : C ⥤ Y} (φ : F ⋙ S ≅ G) {x : C → X}
    {e : ∀ c, F.obj c ≅ x c} (hs : ∀ c, S.obj (x c) = G.obj c)
    (h : ∀ c, S.map (e c).hom ≫ eqToHom (hs c) = φ.hom.app c) :
    ∃ hs : F.copyObj x e ⋙ S = G,
      Functor.whiskerRight (F.isoCopyObj x e).hom S ≫ eqToHom hs = φ.hom := by
  have hn (c d) (f : c ⟶ d) : S.map ((e c).inv ≫ F.map f ≫ (e d).hom) =
      eqToHom (hs c) ≫ G.map f ≫ eqToHom (hs d).symm := by
    have h' : S.map (F.map f) ≫ S.map (e d).hom ≫ eqToHom (hs d) =
        (S.map (e c).hom ≫ eqToHom (hs c)) ≫ G.map f := by
      rw [h, h]
      exact φ.hom.naturality f
    calc
      _ = S.map (e c).inv ≫ (S.map (F.map f) ≫ S.map (e d).hom ≫ eqToHom (hs d)) ≫
          eqToHom (hs d).symm := by simp
      _ = _ := by
        rw [h', Category.assoc, Category.assoc, ← S.map_comp_assoc, Iso.inv_hom_id, S.map_id,
          Category.id_comp]
  have hF : F.copyObj x e ⋙ S = G := Functor.ext hs hn
  refine ⟨hF, NatTrans.ext (funext fun c => ?_)⟩
  rw [← h c, NatTrans.comp_app, eqToHom_app]
  rfl

variable [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory X] [BraidedCategory X]
  [MonoidalCategory Y] [BraidedCategory Y]

/-- **Lifts at each object give a lift of braided functors.** -/
theorem exists_braided_lift {S T : X ⥤ Y} [S.Braided] [T.Braided] (F : C ⥤ X) [F.Braided]
    {G G' : C ⥤ Y} [G.Braided] [G'.Braided] (φ : F ⋙ S ≅ G) (ψ : F ⋙ T ≅ G')
    [NatTrans.IsMonoidal φ.hom] [NatTrans.IsMonoidal ψ.hom]
    (h : ∀ c, ∃ (x : X) (e : F.obj c ≅ x) (hs : S.obj x = G.obj c) (ht : T.obj x = G'.obj c),
      S.map e.hom ≫ eqToHom hs = φ.hom.app c ∧ T.map e.hom ≫ eqToHom ht = ψ.hom.app c) :
    ∃ (F' : C ⥤ X) (_ : F'.Braided) (e : F ≅ F') (hs : F' ⋙ S = G) (ht : F' ⋙ T = G'),
      NatTrans.IsMonoidal e.hom ∧ NatTrans.IsMonoidal (eqToHom hs) ∧
        NatTrans.IsMonoidal (eqToHom ht) ∧ Functor.whiskerRight e.hom S ≫ eqToHom hs = φ.hom ∧
          Functor.whiskerRight e.hom T ≫ eqToHom ht = ψ.hom := by
  choose x e hs ht h using h
  obtain ⟨hS, hφ⟩ := exists_copyObj_comp_eq φ hs fun c => (h c).1
  obtain ⟨hT, hψ⟩ := exists_copyObj_comp_eq ψ ht fun c => (h c).2
  let i : F ≅ F.copyObj x e := F.isoCopyObj x e
  let : (F.copyObj x e).Monoidal := .transport i
  have hi : NatTrans.IsMonoidal i.hom := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let : (F.copyObj x e).Braided := { __ := Functor.LaxBraided.ofNatIso i }
  have hi' : NatTrans.IsMonoidal i.inv := inferInstance
  refine ⟨F.copyObj x e, this, i, hS, hT, hi, ?_, ?_, hφ, hψ⟩
  · have hS' : eqToHom hS = Functor.whiskerRight i.inv S ≫ φ.hom := by
      rw [← hφ, ← Category.assoc, ← Functor.whiskerRight_comp, i.inv_hom_id]
      simp
    rw [hS']
    infer_instance
  · have hT' : eqToHom hT = Functor.whiskerRight i.inv T ≫ ψ.hom := by
      rw [← hψ, ← Category.assoc, ← Functor.whiskerRight_comp, i.inv_hom_id]
      simp
    rw [hT']
    infer_instance

end FurtherNotions
