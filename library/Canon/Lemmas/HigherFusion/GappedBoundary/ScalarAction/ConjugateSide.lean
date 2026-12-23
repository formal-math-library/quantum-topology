/-
The composite side of a witness whose second side is trivial.
-/
import Mathlib.CategoryTheory.Products.Basic

/-!
# Composites with a trivial second side

Let a category of witnesses `K` have three functors to a category of cells `S`, the first side
`D₂`, the second side `D₀` and the composite `D₁`, of which the first two are jointly faithful,
and a degeneracy `s` splitting `D₂` and `D₁` whose second side passes through a category `V` with
only trivial endomorphisms. Then the composite of a morphism of witnesses with trivial second
side is its first side, up to conjugation.

* `HigherFusion.exists_conjugate_composite`
-/

open CategoryTheory

namespace HigherFusion

/-- If the second side of a morphism `T` of witnesses is that of an isomorphism `R` and its first
side is that of `R` after a conjugate of `φ`, so is its composite. -/
theorem exists_conjugate_composite {K S V : Type*} [Category K] [Category S] [Category V]
    (D₂ D₀ D₁ : K ⥤ S) (s : S ⥤ K) (e₂ : s ⋙ D₂ ≅ 𝟭 S) (e₁ : s ⋙ D₁ ≅ 𝟭 S) (E : S ⥤ V)
    (E' : V ⥤ S) (e₀ : s ⋙ D₀ ≅ E ⋙ E') (hV : ∀ v : V, Subsingleton (v ⟶ v))
    [(D₂.prod' D₀).Faithful] {P Q : K} (T : P ⟶ Q) (R : P ≅ Q) {X : S} (w : P ≅ s.obj X) {A : S}
    (φ : A ⟶ A) (i : D₂.obj P ≅ A) (h₂ : D₂.map T = (i.hom ≫ φ ≫ i.inv) ≫ D₂.map R.hom)
    (h₀ : D₀.map T = D₀.map R.hom) :
    ∃ i' : D₁.obj P ≅ A, D₁.map T = (i'.hom ≫ φ ≫ i'.inv) ≫ D₁.map R.hom := by
  let c : X ≅ A := (e₂.app X).symm ≪≫ D₂.mapIso w.symm ≪≫ i
  have key : T ≫ R.inv = w.hom ≫ s.map (c.hom ≫ φ ≫ c.inv) ≫ w.inv := by
    apply (D₂.prod' D₀).map_injective
    refine Prod.ext ?_ ?_
    · change D₂.map (T ≫ R.inv) = D₂.map _
      have n := e₂.hom.naturality (c.hom ≫ φ ≫ c.inv)
      dsimp at n
      have n' : D₂.map (s.map (c.hom ≫ φ ≫ c.inv)) =
          e₂.hom.app X ≫ (c.hom ≫ φ ≫ c.inv) ≫ e₂.inv.app X := by
        simp [← reassoc_of% n]
      rw [D₂.map_comp, h₂, D₂.map_comp, D₂.map_comp, n']
      simp [c, ← D₂.map_comp]
    · change D₀.map (T ≫ R.inv) = D₀.map _
      have n := e₀.hom.naturality (c.hom ≫ φ ≫ c.inv)
      have h₁ : D₀.map (s.map (c.hom ≫ φ ≫ c.inv)) = 𝟙 _ := by
        dsimp at n
        rw [(hV _).elim (E.map _) (𝟙 _), Functor.map_id, Category.comp_id] at n
        exact (cancel_mono (e₀.hom.app X)).1 (n.trans (Category.id_comp _).symm)
      rw [D₀.map_comp, h₀, ← D₀.map_comp, Iso.hom_inv_id, D₀.map_comp, D₀.map_comp, h₁,
        Category.id_comp, ← D₀.map_comp, Iso.hom_inv_id]
  refine ⟨D₁.mapIso w ≪≫ e₁.app X ≪≫ c, ?_⟩
  have n := e₁.hom.naturality (c.hom ≫ φ ≫ c.inv)
  dsimp at n
  have hT : T = (w.hom ≫ s.map (c.hom ≫ φ ≫ c.inv) ≫ w.inv) ≫ R.hom := by
    rw [← key, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  conv_lhs => rw [hT]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom,
    Iso.app_inv, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (D₁.map (s.map c.hom))]
  simp only [Functor.map_comp, Category.assoc] at n
  simp [← reassoc_of% n]

end HigherFusion
