import Canon.Other.Proofs.Lemmas.Category.Center.DualCoend
import Canon.TensorCat.ThreeModular

/-!
# The coend of the pairings and its counit

In a linear category with left duals in which every object is a direct summand of a sum of copies
of an object `G`, the quotient `Canon.DualCoend.obj k G` of `G ⊗ ᘁG`, with its maps from the objects
`X ⊗ ᘁX`, is the coend in the sense of `TensorCat.IsDualCoend`, and every additive functor that
preserves finite colimits carries it to a coend. The morphism `Canon.DualCoend.counit k G` is the
counit of this coend in the sense of `TensorCat.IsCoendCounit`, and no other morphism is.

## Main results

* `Published2.Links.DualCoend.isDualCoend_map`: the object is the coend.
* `Published2.Links.DualCoend.isCoendCounit_map_iff`: its counit, read through a monoidal functor.
* `Published2.Links.DualCoend.isCoendCounit_iff`: its counit in the category itself.
-/

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open Canon (AreMates areMates_mate mate)

namespace Published2.Links.DualCoend

section Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism and its transpose between the left duals agree under the evaluations. -/
theorem areMates_leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    AreMates f (ᘁf) :=
  leftAdjointMate_comp_evaluation f

/-- The comparison of a left member of a pairing with the left dual is the identity for the left
dual itself. -/
theorem mate_id (X : C) [HasLeftDual X] : (mate (𝟙 X) : (ᘁX : C) ⟶ (ᘁX : C)) = 𝟙 _ :=
  (AreMates.eq_mate (by simp [AreMates])).symm

variable [LeftRigidCategory C] {D : Type u'} [Category.{v'} D]

/-- A family that is dinatural on the objects `X ⊗ ᘁX` extends to all pairings. -/
def dinatural (F : C ⥤ D) {Z : D} {g : ∀ L : C, F.obj (L ⊗ (ᘁL : C)) ⟶ Z}
    (hg : IsDinaturalDual F g) : Canon.Dinatural F Z where
  app P X _ := F.map (X ◁ (mate (𝟙 X) : P ⟶ (ᘁX : C))) ≫ g X
  dinatural {P X Q Y} _ _ {f h} hfh := by
    have h₁ : h ≫ (mate (𝟙 X) : P ⟶ (ᘁX : C)) = (mate (𝟙 Y) : Q ⟶ (ᘁY : C)) ≫ (ᘁf) := by
      rw [((areMates_mate (𝟙 X)).comp hfh).eq_mate,
        ((areMates_leftAdjointMate f).comp (areMates_mate (𝟙 Y))).eq_mate, Category.id_comp,
        Category.comp_id]
    rw [← F.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, h₁,
      MonoidalCategory.whiskerLeft_comp, F.map_comp_assoc, ← hg f, ← F.map_comp_assoc,
      whisker_exchange, F.map_comp_assoc]

end Mates

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
  [∀ X Y : C, Module.Finite k (X ⟶ Y)] [HasFiniteBiproducts C] {G : C}
  (hG : ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ G)) (s : Fin n → (G ⟶ X)), ∑ a, p a ≫ s a = 𝟙 X)

section Coend

variable {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteColimits F]

/-- An additive functor that preserves finite colimits carries the quotient `Canon.DualCoend.obj`,
with its maps from the objects `X ⊗ ᘁX`, to a coend in the sense of `TensorCat.IsDualCoend`. -/
theorem isDualCoend_map :
    IsDualCoend F (F.obj (Canon.DualCoend.obj k G)) fun L =>
      F.map (Canon.DualCoend.ι k G hG (ᘁL : C) L) := by
  refine ⟨fun A B f => ?_, fun Z g hg => ⟨Canon.DualCoend.desc k G (dinatural F hg), fun L => ?_,
    fun h hh => ?_⟩⟩
  · rw [← F.map_comp, ← F.map_comp,
      Canon.DualCoend.ι_dinatural k G hG (areMates_leftAdjointMate f)]
  · rw [Canon.DualCoend.ι_desc k G hG]
    change F.map (L ◁ (mate (𝟙 L) : (ᘁL : C) ⟶ (ᘁL : C))) ≫ g L = g L
    rw [mate_id, MonoidalCategory.whiskerLeft_id, F.map_id, Category.id_comp]
  · refine Canon.DualCoend.hom_ext k G hG fun P X _ => ?_
    rw [Canon.DualCoend.ι_desc k G hG]
    change _ = F.map (X ◁ (mate (𝟙 X) : P ⟶ (ᘁX : C))) ≫ g X
    have h₁ := Canon.DualCoend.ι_dinatural k G hG
      (areMates_mate (𝟙 X) : AreMates (𝟙 X) (mate (𝟙 X) : P ⟶ (ᘁX : C)))
    rw [id_whiskerRight, Category.id_comp] at h₁
    rw [← hh X, ← h₁, F.map_comp_assoc]

variable [MonoidalCategory D] [F.Monoidal]

/-- A monoidal additive functor that preserves finite colimits carries `Canon.DualCoend.counit` to
the counit of the coend in the sense of `TensorCat.IsCoendCounit`, and no other morphism is a
counit. -/
theorem isCoendCounit_map_iff (ε : F.obj (Canon.DualCoend.obj k G) ⟶ 𝟙_ D) :
    IsCoendCounit F (F.obj (Canon.DualCoend.obj k G))
        (fun L => F.map (Canon.DualCoend.ι k G hG (ᘁL : C) L)) ε ↔
      ε = F.map (Canon.DualCoend.counit k G) ≫ Functor.OplaxMonoidal.η F := by
  have key : ∀ (P X : C) [ExactPairing P X], F.map (Canon.DualCoend.ι k G hG P X) ≫
      F.map (Canon.DualCoend.counit k G) ≫ Functor.OplaxMonoidal.η F =
        F.map (ε_ P X) ≫ Functor.OplaxMonoidal.η F := fun P X _ => by
    rw [← F.map_comp_assoc, Canon.DualCoend.ι_counit k G hG]
  refine ⟨fun h => ?_, fun h => ⟨isDualCoend_map hG F, fun X => h ▸ key _ X⟩⟩
  obtain ⟨_, -, hu⟩ := h.1.2 (fun X => F.map (ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η F)
    fun A B f => by
      rw [← F.map_comp_assoc, ← F.map_comp_assoc, leftAdjointMate_comp_evaluation]
  exact (hu _ h.2).trans (hu _ fun X => key _ X).symm

end Coend

/-- The morphism `Canon.DualCoend.counit` is the counit of the coend of the objects `X ⊗ ᘁX` in the
sense of `TensorCat.IsCoendCounit`, and no other morphism is. -/
theorem isCoendCounit_iff (ε : Canon.DualCoend.obj k G ⟶ 𝟙_ C) :
    IsCoendCounit (𝟭 C) (Canon.DualCoend.obj k G)
        (fun L => Canon.DualCoend.ι k G hG (ᘁL : C) L) ε ↔ ε = Canon.DualCoend.counit k G := by
  refine (isCoendCounit_map_iff hG (𝟭 C) ε).trans ?_
  simp

end Published2.Links.DualCoend
