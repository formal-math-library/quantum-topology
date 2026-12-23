import Canon.Other.Proofs.Lemmas.Category.Center.DualCoend
import Canon.TensorCat.DualCoend

/-!
# The coend of `X ⊗ X∨`: two versions that agree

In a linear rigid category in which every object is a direct summand of a sum of copies of an object
`G`, a proof in the library builds a quotient `Canon.DualCoend.obj` of `G ⊗ G∨` and morphisms
`Canon.DualCoend.ι` into it, one for each object with a dual.  For the chosen duals of the objects
they are the official coend `∫^X X ⊗ X∨` (`TensorCat.IsDualCoend`), and every right exact additive
functor preserves it.
-/

universe w v v' u u'

open CategoryTheory Limits MonoidalCategory

namespace Published3.Links.DualCoend

section Dinatural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The transpose of a morphism is its mate for the chosen duals. -/
theorem areMates_leftAdjointMate {X Y : C} (f : X ⟶ Y) :
    Canon.AreMates (P := (ᘁX : C)) (Q := (ᘁY : C)) f (ᘁf) :=
  leftAdjointMate_comp_evaluation f

/-- Mates `f`, `h` for any two pairings, compared with the transpose of `f` for the chosen duals. -/
theorem comp_mate_id {P X Q Y : C} [ExactPairing P X] [ExactPairing Q Y] {f : X ⟶ Y} {h : Q ⟶ P}
    (hfh : Canon.AreMates f h) :
    h ≫ (Canon.mate (𝟙 X) : P ⟶ (ᘁX : C)) = (Canon.mate (𝟙 Y) : Q ⟶ (ᘁY : C)) ≫ (ᘁf) := by
  have h₁ := ((Canon.areMates_mate (P := (ᘁX : C)) (Q := P) (𝟙 X)).comp hfh).eq_mate
  have h₂ := ((areMates_leftAdjointMate f).comp
    (Canon.areMates_mate (P := (ᘁY : C)) (Q := Q) (𝟙 Y))).eq_mate
  rw [h₁, h₂, Category.id_comp, Category.comp_id]

variable {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {Z : D}

/-- A family of morphisms out of the objects `F (L ⊗ L∨)` that is dinatural for the chosen duals,
extended to all pairings. -/
def dinaturalOfFamily (g : ∀ L : C, F.obj (L ⊗ (ᘁL : C)) ⟶ Z)
    (hg : TensorCat.IsDinaturalDual F g) : Canon.Dinatural F Z where
  app P X _ := F.map (X ◁ (Canon.mate (𝟙 X) : P ⟶ (ᘁX : C))) ≫ g X
  dinatural {P X Q Y} _ _ {f h} hfh := by
    rw [← F.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, comp_mate_id hfh,
      MonoidalCategory.whiskerLeft_comp, F.map_comp_assoc, ← hg f, ← F.map_comp_assoc,
      whisker_exchange, F.map_comp_assoc]

/-- At the chosen duals the extended family is the given one. -/
theorem dinaturalOfFamily_app (g : ∀ L : C, F.obj (L ⊗ (ᘁL : C)) ⟶ Z)
    (hg : TensorCat.IsDinaturalDual F g) (L : C) :
    (dinaturalOfFamily g hg).app (ᘁL : C) L = g L := by
  have h : (𝟙 (ᘁL : C)) = Canon.mate (𝟙 L) :=
    Canon.AreMates.eq_mate (P := (ᘁL : C)) (Q := (ᘁL : C)) (by simp [Canon.AreMates])
  change F.map (L ◁ Canon.mate (𝟙 L)) ≫ g L = g L
  rw [← h, MonoidalCategory.whiskerLeft_id, F.map_id, Category.id_comp]

end Dinatural

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
  [∀ X Y : C, Module.Finite k (X ⟶ Y)] [HasFiniteBiproducts C]

/-- The proof's coend and its morphisms, carried by a right exact additive functor `F`, are the
official coend `∫^X X ⊗ X∨` along `F`. -/
theorem isDualCoend_map (G : C)
    (hG : ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ G)) (s : Fin n → (G ⟶ X)), ∑ a, p a ≫ s a = 𝟙 X)
    {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] :
    TensorCat.IsDualCoend F (F.obj (Canon.DualCoend.obj k G)) fun L =>
      F.map (Canon.DualCoend.ι k G hG (ᘁL) L) := by
  refine ⟨fun A B f => ?_, fun Z g hg => ⟨Canon.DualCoend.desc k G (dinaturalOfFamily g hg),
    fun L => ?_, fun h hh => ?_⟩⟩
  · rw [← F.map_comp, ← F.map_comp,
      Canon.DualCoend.ι_dinatural k G hG (areMates_leftAdjointMate f)]
  · exact (Canon.DualCoend.ι_desc k G hG _ _ _).trans (dinaturalOfFamily_app g hg L)
  · refine Canon.DualCoend.hom_ext k G hG fun P X _ => ?_
    have hX : Canon.DualCoend.ι k G hG P X =
        X ◁ Canon.mate (𝟙 X) ≫ Canon.DualCoend.ι k G hG (ᘁX) X := by
      rw [Canon.DualCoend.ι_dinatural k G hG (Canon.areMates_mate (𝟙 X)), id_whiskerRight,
        Category.id_comp]
    rw [Canon.DualCoend.ι_desc k G hG, hX, F.map_comp, Category.assoc, hh X]
    rfl

/-- The proof's coend and its morphisms are the official coend `∫^X X ⊗ X∨` in the category
itself. -/
theorem isDualCoend (G : C)
    (hG : ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ G)) (s : Fin n → (G ⟶ X)), ∑ a, p a ≫ s a = 𝟙 X) :
    TensorCat.IsDualCoend (𝟭 C) (Canon.DualCoend.obj k G) fun L =>
      Canon.DualCoend.ι k G hG (ᘁL) L :=
  isDualCoend_map k G hG (𝟭 C)

end Published3.Links.DualCoend
