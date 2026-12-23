import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Along
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.AssociativityDense
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.AssociativityReindex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.RestrictIdentity

/-!
# Associativity of the product over super vector spaces

The product over `sVect` of linear Gray categories with central functors from `sVect` is
associative, naturally in the three factors and compatibly with restrictions of the sets of objects.

## Main definitions

* `overAssoc X V V'`: the associativity.

## Main results

* `isDenseEmbedding_overAssoc`: it is bijective on objects and on 1- and 2-morphisms.
* `overAssoc_naturality`, `overAssoc_reindex`: it is natural and compatible with restrictions.
-/

universe w u v

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells
open HigherFusion.CentralCat (reindexHom)
open MultifusionClassification (restricted)

section

variable {k : Type w} [Field k] [IsAlgClosed k] {ι κ : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X Y D C : CentralCat.{w, u} k ι E}

theorem secondProduct_eq (X : CentralCat.{w, u} k ι E) {G : LinearGrayCat.{w, u} k ι}
    {J J₀ : G.CentralFunctor E} (h : J₀ = J) :
    (⟨relativeProduct X ⟨G, J₀⟩, productCentral X (D := ⟨G, J₀⟩) J⟩ : CentralCat.{w, u} k ι E) =
      secondProduct X ⟨G, J⟩ := by
  subst h
  rfl

theorem productHom_heq {G H : LinearGrayCat.{w, u} k ι} {J J₀ : G.CentralFunctor E}
    {K K₀ : H.CentralFunctor E} (hJ : J₀ = J) (hK : K₀ = K) (Φ : X ⟶ Y)
    (Γ : (⟨G, J₀⟩ : CentralCat.{w, u} k ι E) ⟶ restricted (𝟭 E) ⟨H, K₀⟩)
    (Ψ : (⟨G, J⟩ : CentralCat.{w, u} k ι E) ⟶ ⟨H, K⟩) (h : under Γ = Ψ.functor)
    (hΓ : ∀ i e, compat Γ i e = cell (compatIso Ψ i e).hom) :
    productHom (D := ⟨G, J₀⟩) (D' := ⟨H, K₀⟩) (J := J) (J' := K) (overIdentity Φ) Γ Ψ h ≍
      mapSecond (D := ⟨G, J⟩) (C := ⟨H, K⟩) Φ Ψ := by
  subst hJ hK
  obtain rfl : Γ = overIdentity Ψ := centralHom_ext h hΓ
  rfl

theorem carries_heq (c : κ → ι) (X : CentralCat.{w, u} k ι E) {G : LinearGrayCat.{w, u} k ι}
    {J J₀ : G.CentralFunctor E} (h : J₀ = J) :
    (carries_ofReindex c (X := X) (D := ⟨G, J₀⟩) J).toHom ≍ reindexSecond c X ⟨G, J⟩ := by
  subst h
  rfl

theorem mapSecond_heq {X X' Y Y' D D' C C' : CentralCat.{w, u} k ι E} (hX : X = X') (hY : Y = Y')
    (hD : D = D') (hC : C = C') {Φ : X ⟶ Y} {Φ' : X' ⟶ Y'} (hΦ : Φ ≍ Φ') {Ψ : D ⟶ C} {Ψ' : D' ⟶ C'}
    (hΨ : Ψ ≍ Ψ') : mapSecond Φ Ψ ≍ mapSecond Φ' Ψ' := by
  subst hX hY hD hC hΦ hΨ
  rfl

end

end FurtherProofs.RelativeProduct

namespace FurtherProofs.MultifusionClassification

open RelativeProduct Cells
open HigherFusion.CentralCat (reindexHom)

variable {k : Type u} [Field k] [IsAlgClosed k] {ι κ : Type}
  {X Y V W V' W' : CentralCat.{u, u} k ι (SuperVec k).1}

omit [IsAlgClosed k] in
theorem isDenseEmbedding_of_heq {X X' Y Y' : CentralCat.{u, u} k ι (SuperVec k).1} (hX : X = X')
    (hY : Y = Y') {Φ : X ⟶ Y} {Φ' : X' ⟶ Y'} (h : Φ ≍ Φ') (hΦ : IsDenseEmbedding Φ'.functor) :
    IsDenseEmbedding Φ.functor := by
  subst hX hY h
  exact hΦ

theorem over_eq (X V : CentralCat.{u, u} k ι (SuperVec k).1) : over X V = secondProduct X V :=
  secondProduct_eq X (restrictCentral_identity V.central)

theorem overMap_heq (Φ : X ⟶ Y) (Ψ : V ⟶ W) : overMap Φ Ψ ≍ mapSecond Φ Ψ :=
  productHom_heq (restrictCentral_identity V.central) (restrictCentral_identity W.central) Φ _ Ψ rfl
    fun i e => (compat_spread _ Ψ i e).trans
      ((congrArg (_ * ·) (cell_fn_id W.central i e)).trans (mul_one _))

theorem productOverReindex_heq (c : κ → ι) (X V : CentralCat.{u, u} k ι (SuperVec k).1) :
    (productOverReindex c X (𝟭 _) V).hom ≍ reindexSecond c X V :=
  carries_heq c X (restrictCentral_identity V.central)

theorem over_over_eq (X V V' : CentralCat.{u, u} k ι (SuperVec k).1) :
    over (over X V) V' = secondProduct (secondProduct X V) V' :=
  (over_eq (over X V) V').trans (congrArg (secondProduct · V') (over_eq X V))

theorem over_over_eq' (X V V' : CentralCat.{u, u} k ι (SuperVec k).1) :
    over X (over V V') = secondProduct X (secondProduct V V') :=
  (over_eq X (over V V')).trans (congrArg (secondProduct X) (over_eq V V'))

/-- The associativity of the product over `sVect`. -/
noncomputable def overAssoc (X V V' : CentralCat.{u, u} k ι (SuperVec k).1) :
    over (over X V) V' ⟶ over X (over V V') :=
  eqToHom (over_over_eq X V V') ≫ secondAssoc X V V' ≫ eqToHom (over_over_eq' X V V').symm

theorem overAssoc_heq (X V V' : CentralCat.{u, u} k ι (SuperVec k).1) :
    overAssoc X V V' ≍ secondAssoc X V V' :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The associativity is bijective on objects and on 1- and 2-morphisms. -/
theorem isDenseEmbedding_overAssoc (X V V' : CentralCat.{u, u} k ι (SuperVec k).1) :
    IsDenseEmbedding (overAssoc X V V').functor :=
  isDenseEmbedding_of_heq (over_over_eq X V V') (over_over_eq' X V V') (overAssoc_heq X V V')
    (isDenseEmbedding_secondAssoc X V V')

/-- The associativity is natural. -/
theorem overAssoc_naturality (Φ : X ⟶ Y) (Ψ : V ⟶ W) (Ψ' : V' ⟶ W') :
    overMap (overMap Φ Ψ) Ψ' ≫ overAssoc Y W W' = overAssoc X V V' ≫ overMap Φ (overMap Ψ Ψ') := by
  have h₁ : overMap (overMap Φ Ψ) Ψ' ≍ mapSecond (mapSecond Φ Ψ) Ψ' := (overMap_heq _ Ψ').trans
    (mapSecond_heq (over_eq X V) (over_eq Y W) rfl rfl (overMap_heq Φ Ψ) .rfl)
  have h₂ : overMap Φ (overMap Ψ Ψ') ≍ mapSecond Φ (mapSecond Ψ Ψ') := (overMap_heq Φ _).trans
    (mapSecond_heq rfl rfl (over_eq V V') (over_eq W W') .rfl (overMap_heq Ψ Ψ'))
  exact eq_of_heq ((heq_comp (over_over_eq X V V') (over_over_eq Y W W') (over_over_eq' Y W W') h₁
    (overAssoc_heq Y W W')).trans ((heq_of_eq (mapSecond_comp_secondAssoc Φ Ψ Ψ')).trans
      (heq_comp (over_over_eq X V V') (over_over_eq' X V V') (over_over_eq' Y W W')
        (overAssoc_heq X V V') h₂).symm))

omit [IsAlgClosed k] in
theorem reindexHom_heq (c : κ → ι) {X X' Y Y' : CentralCat.{u, u} k ι (SuperVec k).1} (hX : X = X')
    (hY : Y = Y') {Φ : X ⟶ Y} {Φ' : X' ⟶ Y'} (h : Φ ≍ Φ') : reindexHom c Φ ≍ reindexHom c Φ' := by
  subst hX hY h
  rfl

/-- The associativity is compatible with restrictions. -/
theorem overAssoc_reindex (c : κ → ι) (X V V' : CentralCat.{u, u} k ι (SuperVec k).1) :
    overMap (productOverReindex c X (𝟭 _) V).hom (𝟙 (V'.reindex c)) ≫
        (productOverReindex c (over X V) (𝟭 _) V').hom ≫ reindexHom c (overAssoc X V V') =
      overAssoc (X.reindex c) (V.reindex c) (V'.reindex c) ≫
        overMap (𝟙 (X.reindex c)) (productOverReindex c V (𝟭 _) V').hom ≫
          (productOverReindex c X (𝟭 _) (over V V')).hom := by
  have e₁ := congrArg (fun Z => Z.reindex c) (over_eq X V)
  have e₂ := congrArg (fun Z => Z.reindex c) (over_eq V V')
  have h₁ : overMap (productOverReindex c X (𝟭 _) V).hom (𝟙 (V'.reindex c)) ≍
      mapSecond (reindexSecond c X V) (𝟙 (V'.reindex c)) := (overMap_heq _ _).trans
    (mapSecond_heq (over_eq _ _) e₁ rfl rfl (productOverReindex_heq c X V) .rfl)
  have h₂ : overMap (𝟙 (X.reindex c)) (productOverReindex c V (𝟭 _) V').hom ≍
      mapSecond (𝟙 (X.reindex c)) (reindexSecond c V V') := (overMap_heq _ _).trans
    (mapSecond_heq rfl rfl (over_eq _ _) e₂ .rfl (productOverReindex_heq c V V'))
  have h₃ : (productOverReindex c (over X V) (𝟭 _) V').hom ≍
      reindexSecond c (secondProduct X V) V' := (productOverReindex_heq c _ V').trans
    (congr_arg_heq (fun Z => reindexSecond c Z V') (over_eq X V))
  have h₄ : (productOverReindex c X (𝟭 _) (over V V')).hom ≍
      reindexSecond c X (secondProduct V V') := (productOverReindex_heq c X _).trans
    (congr_arg_heq (fun Z => reindexSecond c X Z) (over_eq V V'))
  have h₅ := reindexHom_heq c (over_over_eq X V V') (over_over_eq' X V V') (overAssoc_heq X V V')
  have e₃ := (over_eq ((over X V).reindex c) (V'.reindex c)).trans
    (congrArg (secondProduct · (V'.reindex c)) e₁)
  have e₄ := (over_eq (X.reindex c) ((over V V').reindex c)).trans
    (congrArg (secondProduct (X.reindex c)) e₂)
  have e₅ := congrArg (fun Z => Z.reindex c) (over_over_eq X V V')
  have e₆ := congrArg (fun Z => Z.reindex c) (over_over_eq' X V V')
  exact eq_of_heq ((heq_comp (over_over_eq _ _ _) e₃ e₆ h₁ (heq_comp e₃ e₅ e₆ h₃ h₅)).trans
    ((heq_of_eq (secondAssoc_reindex c X V V')).trans (heq_comp (over_over_eq _ _ _)
      (over_over_eq' _ _ _) e₆ (overAssoc_heq _ _ _)
        (heq_comp (over_over_eq' _ _ _) e₄ e₆ h₂ h₄)).symm))

end FurtherProofs.MultifusionClassification
