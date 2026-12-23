import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.FurtherTheorems.RelativeProduct.Condensation
import Canon.Lemmas.FurtherTheorems.RelativeProduct.Glue
import Canon.Lemmas.FurtherTheorems.RelativeProduct.Legs
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Comparison
import Canon.FurtherTheorems.RelativeProduct

/-!
# Relative products in a given Deligne product

A relative product of `M` and `N` over a symmetric fusion category `E` is obtained by condensing the
gluing algebra of `E` in some braided Deligne product of `M` and `N`:

* `FurtherTheorems.RelativeProduct.exists_isCondensation`: it is obtained in the same way from every
  braided Deligne product of `M` and `N`.
-/

universe v u₀ u u' u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.CanonicalAlgebra

namespace FurtherTheorems.RelativeProduct

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {W : Type u₄} [Category.{v} W] [Preadditive W] [Linear ℂ W] [MonoidalCategory W]
  [BraidedCategory W] [MonoidalPreadditive W] [MonoidalLinear ℂ W] [HasFiniteBiproducts W]
  [HasCoequalizers W] [∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open scoped Obj in
/-- Let `(Z, j)` be a relative product over `E` of the extensions `(M, ι)` and `(N, κ)`, and let
`(x, y) ↦ a x ⊗ b y` exhibit `W` as a braided Deligne product of `M` and `N`.  Then `(Z, j)` is
obtained from `W` by condensing the gluing algebra of `E`. -/
theorem exists_isCondensation {η : E ⥤ C} [η.Braided] {θ : E ⥤ D} [θ.Braided] {ι : C ⥤ M}
    [ι.Braided] {κ : D ⥤ N} [κ.Braided] {j : C ⥤ Z} [j.Braided] {l : D ⥤ Z} [l.Braided]
    (h : IsRelativeProduct η θ ι κ j l) (a : M ⥤ W) [a.Braided] (b : N ⥤ W) [b.Braided]
    (hT : IsDeligneProduct ℂ (a.prod b ⋙ tensor W)) (hb : IsProdBraided (a.prod b ⋙ tensor W)) :
    ∃ (A : W) (_ : MonObj A) (_ : IsCommMonObj A),
      IsGlue ((η ⋙ ι ⋙ a).prod (θ ⋙ κ ⋙ b) ⋙ tensor W) A ∧ IsCondensation (ι ⋙ a) A j := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _⟩, P, _, _, _, _, _, _, _, _, _, _, T, _, hT', hb', A, _, _, hA, hgl,
    H, _, _, _, _, ⟨u, _, hu⟩, -⟩ := h
  have : IsFusion ℂ P := hT'.isFusion
  have := hT'.hasFiniteBiproducts
  obtain ⟨G, _, e, _, _, _, _⟩ := hT'.exists_monoidal_equivalence hb' hT hb
  refine ⟨G.obj A, inferInstance, inferInstance, ?_, ?_⟩
  · have h1 := isGlue_of_isGluingAlgebra (η ⋙ ι) (θ ⋙ κ) T hT' hgl
    let e₁ : (η ⋙ ι ⋙ a).prod (θ ⋙ κ ⋙ b) ⋙ tensor W ≅
        (η ⋙ ι).prod (θ ⋙ κ) ⋙ a.prod b ⋙ tensor W := Iso.refl _
    have : NatTrans.IsMonoidal e₁.hom := by constructor <;> simp [e₁]
    let e₂ := e₁ ≪≫ Functor.isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ T G).symm
    have : NatTrans.IsMonoidal e₂.hom :=
      inferInstanceAs (NatTrans.IsMonoidal (e₁.hom ≫ Functor.whiskerLeft _ e.inv ≫
        (Functor.associator _ T G).inv))
    exact h1.map G e₂ (isBilinear_pairFunctor (η ⋙ ι) (θ ⋙ κ) hT')
      (isBilinear_pairFunctor (η ⋙ ι) (θ ⋙ κ) hT)
  · let _ := Functor.constUnitMonoidalB C (D := N)
    have h1 : IsCondensation (Functor.prod' ι ((Functor.const C).obj (𝟙_ N)) ⋙ T) A j :=
      ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
        u ≫ (Functor.associator j H (LocalMod.forget A)).inv, inferInstance,
        fun d => isIso_comp_id_act (hu d)⟩
    obtain ⟨e₁, _⟩ := exists_fstFunctor_prod_tensor_iso a b
    obtain ⟨e₂, _⟩ := exists_prod'_const_iso ι (a.prod b ⋙ tensor W)
    let e₃ := Functor.isoWhiskerLeft ι e₁ ≪≫ e₂ ≪≫ Functor.isoWhiskerLeft _ e.symm ≪≫
      (Functor.associator _ T G).symm
    have : NatTrans.IsMonoidal e₃.hom :=
      inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft ι e₁.hom ≫ e₂.hom ≫
        Functor.whiskerLeft _ e.inv ≫ (Functor.associator _ T G).inv))
    exact (h1.map hA.2.1 G).of_iso e₃

end FurtherTheorems.RelativeProduct
