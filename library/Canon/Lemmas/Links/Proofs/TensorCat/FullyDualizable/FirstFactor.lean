import Canon.Lemmas.TensorCat.TCSep.ActCenterComposite

/-!
# The centre acts on a composite through the first factor

Let `P` be a composite of bimodule categories `M` and `N`, and let `A` act on `M` from the left. An
object of the Drinfeld centre of `A` acts on `P` by the functor induced by its action on `M`. So if
the action of a morphism of the centre on `M` is von Neumann regular, so is its action on `P`.

## Main results

* `Published.Links.IsFullyDualizable.exists_comp_comp_eq_actCenter_first`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)

/-- The isomorphism `X ⊙ₗ (m ⊠ n) ≅ (X ⊙ₗ m) ⊠ n` on a composite of bimodule categories, for an
object `X` of the centre. -/
noncomputable def actCenterFirstIso (X : DrinfeldCenter A.carrier) (m : M.carrier) (n : N.carrier) :
    (P.actCenter.obj X).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c.functor.functor.obj ((M.actCenter.obj X).toFunctor.obj m)).obj
        ((𝟙 N : N ⟶ N).toFunctor.obj n) where
  hom := c.lμ ((DrinfeldCenter.forget A.carrier).obj X) m n
  inv := c.lδ ((DrinfeldCenter.forget A.carrier).obj X) m n
  hom_inv_id := c.lμ_lδ _ m n
  inv_hom_id := c.lδ_lμ _ m n

/-- An object of the centre acts on a composite of bimodule categories through the first factor. -/
theorem isInducedIso_actCenter_first (X : DrinfeldCenter A.carrier) :
    c.IsInducedIso c (M.actCenter.obj X) (𝟙 N) (P.actCenter.obj X) (actCenterFirstIso c X) := by
  let x := (DrinfeldCenter.forget A.carrier).obj X
  have hmap : ∀ {m₁ m₂ : M.carrier} (e : m₁ ≅ m₂) (n : N.carrier),
      (c.functor.functor.map e.inv).app n ≫ (c.functor.functor.map e.hom).app n = 𝟙 _ :=
    fun e n => by
      rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        NatTrans.id_app]
  refine ⟨fun {m m' n n'} f g => ?_, fun m β n => ?_, fun a m n => ?_, fun m n γ => ?_⟩
  · change x ⊴ₗ ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
        c.lμ x m' n' = c.lμ x m n ≫ (c.functor.functor.map (x ⊴ₗ f)).app n ≫
          (c.functor.functor.obj (x ⊙ₗ m')).map g
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, c.lμ_naturality_right,
      c.lμ_naturality_middle_assoc]
  · change x ⊴ₗ (c.functor.balancing m β n).hom ≫ c.lμ x m (β ⊙ₗ n) ≫
        (c.functor.functor.obj (x ⊙ₗ m)).map (𝟙 (β ⊙ₗ n)) =
      c.lμ x (m ⊙ᵣ β) n ≫
        (c.functor.functor.map (BimoduleCategory.middleAssocIso x m β).inv).app n ≫
          (c.functor.balancing (x ⊙ₗ m) β n).hom
    have h := c.balancing_lδ x m β n
    have h' : (c.functor.balancing (x ⊙ₗ m) β n).hom =
        (c.functor.functor.map (BimoduleCategory.middleAssocIso x m β).hom).app n ≫
          c.lδ x (m ⊙ᵣ β) n ≫ x ⊴ₗ (c.functor.balancing m β n).hom ≫ c.lμ x m (β ⊙ₗ n) := by
      rw [← reassoc_of% h, c.lδ_lμ, Category.comp_id]
    rw [h', reassoc_of% hmap (BimoduleCategory.middleAssocIso x m β) n, c.lμ_lδ_assoc,
      CategoryTheory.Functor.map_id, Category.comp_id]
  · change x ⊴ₗ c.lδ a m n ≫ ((αₗ x a ((c.functor.functor.obj m).obj n)).inv ≫
          (DrinfeldCenter.halfBraiding X a).hom ⊵ₗ (c.functor.functor.obj m).obj n ≫
            (αₗ a x ((c.functor.functor.obj m).obj n)).hom) ≫ a ⊴ₗ c.lμ x m n =
      c.lμ x (a ⊙ₗ m) n ≫ (c.functor.functor.map ((αₗ x a m).inv ≫
        (DrinfeldCenter.halfBraiding X a).hom ⊵ₗ m ≫ (αₗ a x m).hom)).app n ≫ c.lδ a (x ⊙ₗ m) n
    have e₁ : (c.functor.functor.map (αₗ a x m).hom).app n ≫ c.lδ a (x ⊙ₗ m) n =
        c.lδ (a ⊗ x) m n ≫ (αₗ a x ((c.functor.functor.obj m).obj n)).hom ≫
          a ⊴ₗ c.lμ x m n := by
      rw [c.lδ_associativity_assoc, ← MonoidalLeftAction.actionHomRight_comp, c.lδ_lμ,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    have e₂ : (c.functor.functor.map (αₗ x a m).inv).app n ≫ c.lδ (x ⊗ a) m n =
        c.lδ x (a ⊙ₗ m) n ≫ x ⊴ₗ c.lδ a m n ≫
          (αₗ x a ((c.functor.functor.obj m).obj n)).inv := by
      have h := c.lδ_associativity x a m n
      rw [← cancel_mono (αₗ x a ((c.functor.functor.obj m).obj n)).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [h, reassoc_of% hmap (αₗ x a m) n]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [e₁, c.lδ_naturality_left_assoc, reassoc_of% e₂, c.lμ_lδ_assoc]
  · change x ⊴ₗ δᵣ (c.functor.functor.obj m) n γ ≫
        (BimoduleCategory.middleAssocIso x ((c.functor.functor.obj m).obj n) γ).inv ≫
          c.lμ x m n ⊵ᵣ γ =
      c.lμ x m (n ⊙ᵣ γ) ≫ (c.functor.functor.obj (x ⊙ₗ m)).map (𝟙 (n ⊙ᵣ γ)) ≫
        δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n γ
    have h := c.lδ_δᵣ x m n γ
    have h' : δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n γ =
        c.lδ x m (n ⊙ᵣ γ) ≫ x ⊴ₗ δᵣ (c.functor.functor.obj m) n γ ≫
          (BimoduleCategory.middleAssocIso x ((c.functor.functor.obj m).obj n) γ).inv ≫
            c.lμ x m n ⊵ᵣ γ := by
      rw [reassoc_of% h, Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
        c.lδ_lμ, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    rw [CategoryTheory.Functor.map_id, Category.id_comp, h', c.lμ_lδ_assoc]

include c in
/-- Regularity of the action of a morphism of the centre passes from the first factor to a
composite. -/
theorem exists_comp_comp_eq_actCenter_first {x y : DrinfeldCenter A.carrier} (φ : x ⟶ y)
    (h : ∃ ξ : M.actCenter.obj y ⟶ M.actCenter.obj x,
      M.actCenter.map φ ≫ ξ ≫ M.actCenter.map φ = M.actCenter.map φ) :
    ∃ ξ : P.actCenter.obj y ⟶ P.actCenter.obj x,
      P.actCenter.map φ ≫ ξ ≫ P.actCenter.map φ = P.actCenter.map φ := by
  obtain ⟨ξ, hξ⟩ := h
  obtain ⟨ζ, hζ⟩ := (isInducedIso_actCenter_first c y).exists_hom
    (isInducedIso_actCenter_first c x) ξ (𝟙 (𝟙 N))
  refine ⟨ζ, Subtype.ext (c.isRelativeDeligneProduct.natTrans_ext P.isFiniteAbelian.abelian
    (P.actCenter.obj x).isRightExactLinear (P.actCenter.obj y).isRightExactLinear
    fun m n => ?_)⟩
  let u := (DrinfeldCenter.forget A.carrier).obj x
  let v := (DrinfeldCenter.forget A.carrier).obj y
  let f : u ⟶ v := (DrinfeldCenter.forget A.carrier).map φ
  let p := (c.functor.functor.obj m).obj n
  let z : v ⊙ₗ p ⟶ u ⊙ₗ p := ζ.1.app p
  let s : v ⊙ₗ m ⟶ u ⊙ₗ m := ξ.1.app m
  have h₁ : z ≫ c.lμ u m n = c.lμ v m n ≫ (c.functor.functor.map s).app n :=
    (hζ m n).trans (congrArg (c.lμ v m n ≫ ·)
      ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))
  have h₂ : f ⊵ₗ m ≫ s ≫ f ⊵ₗ m = f ⊵ₗ m := congrArg (fun t => t.1.app m) hξ
  change f ⊵ₗ p ≫ z ≫ f ⊵ₗ p = f ⊵ₗ p
  have : Mono (c.lμ v m n) := inferInstanceAs (Mono (actCenterFirstIso c y m n).hom)
  rw [← cancel_mono (c.lμ v m n)]
  simp only [Category.assoc]
  rw [c.lμ_naturality_left, reassoc_of% h₁, c.lμ_naturality_left_assoc, ← NatTrans.comp_app,
    ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, h₂]

end Published.Links.IsFullyDualizable
