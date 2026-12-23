import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionOfSquare
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Right adjoints of monoidal functors and universal arrows

Let a square `p ⋙ q' ≅ q ⋙ p'` of strong monoidal functors commute up to a monoidal isomorphism,
let `q` and `q'` have right adjoints `R` and `R'` with base change `p R ≅ R' p'`, and let both
satisfy the projection formula.  If the left projection formula holds for an arrow `H ⟶ p N`,
then `R'` keeps universal the arrow out of `q' H ⊗ p' P` that it gives.  In geometry a left
adjoint of pullback thus commutes with pushforward on these tensor products, without the two
being adjoint to functors in one square.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isUniversalArrowTo_rightAdjoint_tensor`: the swap on tensor products.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsSpectral

variable {C₀ C₁ D₀ D₁ : Type*} [Category* C₀] [Category* C₁] [Category* D₀] [Category* D₁]
  [MonoidalCategory C₀] [MonoidalCategory C₁] [MonoidalCategory D₀] [MonoidalCategory D₁]
  {q : C₀ ⥤ C₁} {p : C₀ ⥤ D₀} {q' : D₀ ⥤ D₁} {p' : C₁ ⥤ D₁}
  [q.Monoidal] [p.Monoidal] [q'.Monoidal] [p'.Monoidal]
  (α : p ⋙ q' ≅ q ⋙ p') [NatTrans.IsMonoidal α.hom]
  {R : C₁ ⥤ C₀} (adj : q ⊣ R) {R' : D₁ ⥤ D₀} (adj' : q' ⊣ R')
  (β : ∀ X, p.obj (R.obj X) ⟶ R'.obj (p'.obj X))

/-- **The right adjoint keeps universal arrows out of tensor products**: if the arrow
`H ⊗ p (R P) ⟶ p (N₀ ⊗ R P)` of `η₀` is universal, so is the image under `R'` of the arrow
`q' H ⊗ p' P ⟶ p' (q N₀ ⊗ P)` of `η₀`, read through base change. -/
theorem isUniversalArrowTo_rightAdjoint_tensor
    (hβ : ∀ X, q'.map (β X) ≫ adj'.counit.app (p'.obj X) =
      α.hom.app (R.obj X) ≫ p'.map (adj.counit.app X))
    {H : D₀} {N₀ : C₀} {P : C₁} [IsIso (β P)] [IsIso (β (q.obj N₀ ⊗ P))]
    (π : N₀ ⊗ R.obj P ⟶ R.obj (q.obj N₀ ⊗ P)) [IsIso π]
    (hπ : q.map π ≫ adj.counit.app _ = δ q N₀ (R.obj P) ≫ q.obj N₀ ◁ adj.counit.app P)
    (π' : H ⊗ R'.obj (p'.obj P) ⟶ R'.obj (q'.obj H ⊗ p'.obj P)) [IsIso π']
    (hπ' : q'.map π' ≫ adj'.counit.app _ =
      δ q' H (R'.obj (p'.obj P)) ≫ q'.obj H ◁ adj'.counit.app (p'.obj P))
    (η₀ : H ⟶ p.obj N₀)
    (hη : p.IsUniversalArrowTo (η₀ ▷ p.obj (R.obj P) ≫ μ p N₀ (R.obj P))) :
    p.IsUniversalArrowTo
      (R'.map ((q'.map η₀ ≫ α.hom.app N₀) ▷ p'.obj P ≫ μ p' (q.obj N₀) P) ≫
        inv (β (q.obj N₀ ⊗ P))) := by
  have key : H ◁ β P ≫ π' ≫
        R'.map ((q'.map η₀ ≫ α.hom.app N₀) ▷ p'.obj P ≫ μ p' (q.obj N₀) P) =
      (η₀ ▷ p.obj (R.obj P) ≫ μ p N₀ (R.obj P)) ≫ p.map π ≫ β (q.obj N₀ ⊗ P) := by
    apply (adj'.homEquiv _ _).symm.injective
    have hl : q'.map (H ◁ β P) ≫ q'.map π' ≫ adj'.counit.app _ =
        δ q' H (p.obj (R.obj P)) ≫
          q'.obj H ◁ (α.hom.app (R.obj P) ≫ p'.map (adj.counit.app P)) := by
      rw [hπ', ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hβ]
    have hr : q'.map (p.map π) ≫ q'.map (β (q.obj N₀ ⊗ P)) ≫ adj'.counit.app _ =
        α.hom.app (N₀ ⊗ R.obj P) ≫ p'.map (δ q N₀ (R.obj P)) ≫
          p'.map (q.obj N₀ ◁ adj.counit.app P) := by
      have hn := α.hom.naturality π
      dsimp at hn
      rw [hβ, reassoc_of% hn, ← p'.map_comp, hπ, p'.map_comp]
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
      Adjunction.counit_naturality, Adjunction.counit_naturality_assoc]
    rw [reassoc_of% hl, hr, reassoc_of% (map_μ_comp_square α N₀ (R.obj P)),
      Functor.Monoidal.map_μ_δ_assoc, ← μ_natural_right]
    simp only [Functor.comp_obj, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, tensorHom_def, Category.assoc]
    rw [← δ_natural_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      whisker_exchange_assoc, whisker_exchange_assoc]
    rfl
  have : R'.map ((q'.map η₀ ≫ α.hom.app N₀) ▷ p'.obj P ≫ μ p' (q.obj N₀) P) ≫
        inv (β (q.obj N₀ ⊗ P)) =
      inv π' ≫ inv (H ◁ β P) ≫ (η₀ ▷ p.obj (R.obj P) ≫ μ p N₀ (R.obj P)) ≫ p.map π := by
    rw [IsIso.eq_inv_comp, IsIso.eq_inv_comp, reassoc_of% key, IsIso.hom_inv_id, Category.comp_id,
      Category.assoc]
  rw [this, Functor.IsUniversalArrowTo.precomp_iff, Functor.IsUniversalArrowTo.precomp_iff,
    Functor.IsUniversalArrowTo.postcomp_iff]
  exact hη

end LanglandsSpectral
