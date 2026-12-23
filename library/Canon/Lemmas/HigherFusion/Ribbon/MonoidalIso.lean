import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal isomorphisms of functors

A braided functor that preserves twists is moved along an isomorphism of its value at an object,
and uniqueness of monoidal isomorphisms is moved along with it.  A natural transformation is
monoidal when its restriction along an essentially surjective monoidal functor is.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe w₁ w₂ w₃ w₄ v u

namespace HigherFusion

variable {C : Type w₂} [Category.{w₁} C] [MonoidalCategory C] [BraidedCategory C]
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- A braided functor that preserves twists is isomorphic, by a monoidal isomorphism with the
given component at `P`, to one whose value at `P` is a prescribed isomorphic object. -/
theorem exists_braided_iso_with_value {θ : 𝟭 C ≅ 𝟭 C} {θE : 𝟭 E ≅ 𝟭 E} (G : C ⥤ E) [G.Braided]
    (hG : TensorCat.PreservesTwist G θ θE) (P : C) {X : E} (e : G.obj P ≅ X) :
    ∃ (G' : C ⥤ E) (_ : G'.Braided) (j : G ≅ G') (h : G'.obj P = X),
      NatTrans.IsMonoidal j.hom ∧ j.hom.app P = e.hom ≫ eqToHom h.symm ∧
        TensorCat.PreservesTwist G' θ θE := by
  classical
  let obj' : C → E := fun Y => if Y = P then X else G.obj Y
  let e' : ∀ Y, G.obj Y ≅ obj' Y := fun Y =>
    if hY : Y = P then eqToIso (congrArg G.obj hY) ≪≫ e ≪≫ eqToIso (if_pos hY).symm
    else eqToIso (if_neg hY).symm
  let i : G ≅ G.copyObj obj' e' := G.isoCopyObj obj' e'
  let : (G.copyObj obj' e').Monoidal := Functor.Monoidal.transport i
  have hi : NatTrans.IsMonoidal i.hom := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let : (G.copyObj obj' e').Braided :=
    { braided := (Functor.LaxBraided.ofNatIso i).braided }
  refine ⟨G.copyObj obj' e', inferInstance, i, if_pos rfl, hi, ?_, fun Y => ?_⟩
  · simp [i, e']
    rfl
  · have hn : (e' Y).hom ≫ θE.hom.app (obj' Y) = θE.hom.app (G.obj Y) ≫ (e' Y).hom :=
      θE.hom.naturality (e' Y).hom
    change (e' Y).inv ≫ G.map (θ.hom.app Y) ≫ (e' Y).hom = θE.hom.app (obj' Y)
    rw [hG Y, ← hn, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] [BraidedCategory E] in
/-- Uniqueness at equal values gives uniqueness at isomorphic values: composition with a monoidal
isomorphism is a bijection of monoidal isomorphisms. -/
theorem existsUnique_iso_of_iso {F G G' : C ⥤ E} [F.Monoidal] [G.Monoidal] [G'.Monoidal]
    (j : G ≅ G') [NatTrans.IsMonoidal j.hom] {P : C} (e : F.obj P ≅ G.obj P)
    (h : ∃! α : F ≅ G', NatTrans.IsMonoidal α.hom ∧ α.hom.app P = e.hom ≫ j.hom.app P) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ α.hom.app P = e.hom := by
  obtain ⟨α, ⟨hα, hP⟩, huniq⟩ := h
  have hjinv : NatTrans.IsMonoidal j.inv := inferInstance
  refine ⟨α ≪≫ j.symm, ⟨?_, ?_⟩, fun β hβ => ?_⟩
  · exact inferInstanceAs (NatTrans.IsMonoidal (α.hom ≫ j.inv))
  · simp [hP]
  · obtain ⟨hβm, hβP⟩ := hβ
    have := huniq (β ≪≫ j) ⟨inferInstanceAs (NatTrans.IsMonoidal (β.hom ≫ j.hom)),
      by simp [hβP]⟩
    rw [← this]
    ext Y
    simp

/-- A natural transformation is monoidal when its restriction along an essentially surjective
monoidal functor is. -/
theorem isMonoidal_of_whiskerLeft {C : Type w₂} [Category.{w₁} C] [MonoidalCategory C]
    {D : Type w₄} [Category.{w₃} D] [MonoidalCategory D]
    {E : Type u} [Category.{v} E] [MonoidalCategory E]
    (F : C ⥤ D) [F.Monoidal] [F.EssSurj] {A B : D ⥤ E} [A.LaxMonoidal] [B.LaxMonoidal]
    (α : A ⟶ B) [h : NatTrans.IsMonoidal (Functor.whiskerLeft F α)] :
    NatTrans.IsMonoidal α := by
  refine ⟨?_, fun X Y => ?_⟩
  · have h₀ := h.unit
    simp only [Functor.LaxMonoidal.comp_ε, Functor.whiskerLeft_app, Category.assoc] at h₀
    rw [α.naturality, ← Category.assoc] at h₀
    exact (cancel_mono (B.map (ε F))).1 h₀
  · let eX := F.objObjPreimageIso X
    let eY := F.objObjPreimageIso Y
    have h₁ := h.tensor (F.objPreimage X) (F.objPreimage Y)
    simp only [Functor.LaxMonoidal.comp_μ, Functor.whiskerLeft_app, Category.assoc] at h₁
    rw [α.naturality, ← Category.assoc, ← Category.assoc, cancel_mono] at h₁
    rw [← cancel_epi (A.map eX.hom ⊗ₘ A.map eY.hom)]
    rw [Functor.LaxMonoidal.μ_natural_assoc, α.naturality, reassoc_of% h₁,
      ← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, α.naturality, α.naturality]

end HigherFusion
