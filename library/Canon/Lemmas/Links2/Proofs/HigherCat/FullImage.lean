/-
Maps with full image: the condition of the proofs and the official full simplicial subsets.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullPartImages
import Canon.InfinityCat.FullSubcomplex

/-!
# Maps with full image

The condition `HigherCat.Bridge.IsFullImage` on a map of simplicial sets says that its image
contains every simplex all of whose vertices it contains.  It holds exactly when the image is the
official full simplicial subset spanned by the image of the vertices.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.HigherCat

/-- **Maps with full image**: for every map of simplicial sets the image is full in the sense of the
proofs exactly when it is the official full simplicial subset spanned by the images of the
vertices. -/
theorem isFullImage_iff {A X : SSet.{u}} (i : A ⟶ X) :
    _root_.HigherCat.Bridge.IsFullImage i ↔
      SSet.Subcomplex.range i = InfinityCat.fullSubcomplex X (Set.range (i.app (op ⦋0⦌))) := by
  have hle : SSet.Subcomplex.range i ≤
      InfinityCat.fullSubcomplex X (Set.range (i.app (op ⦋0⦌))) := by
    rintro d _ ⟨τ, rfl⟩ v
    exact ⟨_, NatTrans.naturality_apply i v.op τ⟩
  have hv {d : SimplexCategoryᵒᵖ} (σ : X.obj d) :
      σ ∈ (InfinityCat.fullSubcomplex X (Set.range (i.app (op ⦋0⦌)))).obj d ↔
        ∀ v : Fin (d.unop.len + 1),
          ∃ a : A _⦋0⦌, i.app _ a = X.map (SimplexCategory.const ⦋0⦌ d.unop v).op σ := by
    refine ⟨fun h v => h _, fun h v => ?_⟩
    rw [SimplexCategory.eq_const_of_zero v]
    exact h _
  refine ⟨fun h => hle.antisymm fun d σ hσ => h σ ((hv σ).1 hσ), fun h d σ hσ => ?_⟩
  exact h.ge d ((hv σ).2 hσ)

end Published2.Links.HigherCat
