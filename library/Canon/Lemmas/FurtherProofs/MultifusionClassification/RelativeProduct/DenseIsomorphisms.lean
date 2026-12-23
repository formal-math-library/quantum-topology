import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.DenseProducts

/-!
# Isomorphisms are dense embeddings

* `isDenseEmbedding_hom`: isomorphisms of linear Gray categories are dense embeddings.
* `isDenseEmbedding_centralHom`: so are those of linear Gray categories with central functors.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion Bicategory

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type}

/-- Isomorphisms of linear Gray categories are dense embeddings. -/
theorem isDenseEmbedding_hom {D D' : LinearGrayCat.{w, u} k ι} (e : D ≅ D') :
    IsDenseEmbedding e.hom := by
  have h₁ : IsDenseEmbedding (e.hom ≫ e.inv) := by
    rw [e.hom_inv_id]
    exact isDenseEmbedding_id D
  have h₂ : IsDenseEmbedding (e.inv ≫ e.hom) := by
    rw [e.inv_hom_id]
    exact isDenseEmbedding_id D'
  have h₃ {i j : ι} (x y : D'.hom i j) : ((e.inv.fn i j).map x y).Faithful := by
    have h : ((e.inv.fn i j).map x y ⋙ (e.hom.fn i j).map _ _).Faithful := h₂.faithful x y
    exact Functor.Faithful.of_comp _ ((e.hom.fn i j).map _ _)
  have h₄ {i j : ι} (x y : D.hom i j) : ((e.hom.fn i j).map x y).Faithful := by
    have h : ((e.hom.fn i j).map x y ⋙ (e.inv.fn i j).map _ _).Faithful := h₁.faithful x y
    exact Functor.Faithful.of_comp _ ((e.inv.fn i j).map _ _)
  have h₅ {i j : ι} (x y : D.hom i j) : ((e.hom.fn i j).map x y).Full := by
    have h : ((e.hom.fn i j).map x y ⋙ (e.inv.fn i j).map _ _).Full := h₁.full x y
    exact Functor.Full.of_comp_faithful _ ((e.inv.fn i j).map _ _)
  have h₆ {i j : ι} (x y : D'.hom i j) : ((e.inv.fn i j).map x y).Full := by
    have h : ((e.inv.fn i j).map x y ⋙ (e.hom.fn i j).map _ _).Full := h₂.full x y
    exact Functor.Full.of_comp_faithful _ ((e.hom.fn i j).map _ _)
  refine ⟨h₄, h₅, fun {i j x y} h => ?_, fun {i j} y => ?_⟩
  · obtain ⟨f, ⟨t⟩⟩ := h₁.exists_retract (((e.inv.fn i j).map _ _).obj h)
    let I := (e.inv.fn i j).map (e.hom.obj i j x) (e.hom.obj i j y)
    exact ⟨f, ⟨⟨I.preimage t.i, I.preimage t.r, I.map_injective ((I.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (I.map_preimage _) (I.map_preimage _)).trans
        (t.retract.trans (I.map_id _).symm)))⟩⟩⟩
  · obtain ⟨x, l, r, h⟩ := h₂.exists_retract_id y
    exact ⟨_, l, r, h⟩

/-- Isomorphisms of linear Gray categories with central functors are dense embeddings. -/
theorem isDenseEmbedding_centralHom {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E} (e : X ≅ Y) :
    IsDenseEmbedding e.hom.functor :=
  isDenseEmbedding_hom (D := X.toGrayCat) (D' := Y.toGrayCat)
    ⟨e.hom.functor, e.inv.functor, congrArg CentralCat.Hom.functor e.hom_inv_id,
      congrArg CentralCat.Hom.functor e.inv_hom_id⟩

end FurtherProofs.MultifusionClassification
