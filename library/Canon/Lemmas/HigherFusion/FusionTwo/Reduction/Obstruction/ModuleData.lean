/-
Weak actions by module 2-functors.
-/
import Canon.HigherFusion.FusionTwo.EndAssociatorNat
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Killing

/-!
# Weak actions by module 2-functors

Linear module 2-functors indexed by a magma, module transformations for the products and
invertible module modifications for associativity give a weak action of the magma on the
underlying 2-category.

* `HigherFusion.Reduction.ModuleMergeData`: the data.
* `HigherFusion.Reduction.ModuleMergeData.toMergeData`: the underlying weak action.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- An equation of pasted squares, the second pasting starting with an identity square, read
as an equation of moves. -/
theorem moveFst_of_pasteNat {o o' p p' q q' u u' : M} {P : o ⟶ o'} {Q : p ⟶ p'} {R : q ⟶ q'}
    {T : u ⟶ u'} {x : o ⟶ p} {x' : o' ⟶ p'} {y : p ⟶ q} {y' : p' ⟶ q'} {v : o ⟶ u} {v' : o' ⟶ u'}
    {w : u ⟶ q} {w' : u' ⟶ q'} (n₁ : P ≫ x' ≅ x ≫ Q) (n₂ : Q ≫ y' ≅ y ≫ R)
    (n₃ : P ≫ v' ≅ v ≫ T) (n₄ : T ≫ w' ≅ w ≫ R) {ψ : x ≫ y ⟶ 𝟙 o ≫ v ≫ w}
    {ψ' : x' ≫ y' ⟶ 𝟙 o' ≫ v' ≫ w'}
    (hN : P ◁ ψ' ≫ (pasteNat (ρ_ P ≪≫ (λ_ P).symm) (pasteNat n₃ n₄)).hom =
      (pasteNat n₁ n₂).hom ≫ ψ ▷ R) :
    moveFst n₁.hom y' ≫ x ◁ n₂.hom ≫ moveFst (ψ ≫ (λ_ _).hom) R =
      P ◁ (ψ' ≫ (λ_ _).hom) ≫ moveFst n₃.hom w' ≫ v ◁ n₄.hom := by
  simp only [pasteNat, moveFst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at hN ⊢
  calc _ = 𝟙 _ ⊗≫ ((α_ P x' y').inv ≫ n₁.hom ▷ y' ≫ (α_ x Q y').hom ≫ x ◁ n₂.hom ≫
        (α_ x y R).inv ≫ ψ ▷ R) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (P ◁ ψ' ≫ (α_ P (𝟙 o') (v' ≫ w')).inv ≫
        ((ρ_ P).hom ≫ (λ_ P).inv) ▷ (v' ≫ w') ≫ (α_ (𝟙 o) P (v' ≫ w')).hom ≫
        𝟙 o ◁ ((α_ P v' w').inv ≫ n₃.hom ▷ w' ≫ (α_ v T w').hom ≫ v ◁ n₄.hom ≫
          (α_ v w R).inv) ≫ (α_ (𝟙 o) (v ≫ w) R).inv) ⊗≫ 𝟙 _ := by rw [hN]
    _ = _ := by bicategory

/-- Linear module 2-functors indexed by a magma with module transformations for the products and
associativity cells. -/
structure ModuleMergeData (K : Type) [Mul K] (A : ModuleTwoCategory MC M) where
  /-- The module 2-functors. -/
  φ : K → ModuleTwoFunctor A A
  /-- The module 2-functors are linear. -/
  linear : ∀ g, (φ g).toPseudofunctor.IsLinear k
  /-- The module transformations for products. -/
  m : ∀ {g h u : K}, g * h = u → ((φ g).comp (φ h) ⟶ (φ u))
  /-- The associativity cells. -/
  α : ∀ {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n),
    postTransformation (m p) (φ l) ≫ m r ≅
      (assocTransformation (φ g) (φ h) (φ l) :
          ((φ g).comp (φ h)).comp (φ l) ⟶ (φ g).comp ((φ h).comp (φ l))) ≫
        preTransformation (φ g) (m q) ≫ m s

variable {k} {K : Type} [Mul K] {A : ModuleTwoCategory MC M} (D : ModuleMergeData k K A)

/-- The underlying weak action. -/
def ModuleMergeData.toMergeData : MergeData K M where
  T g := (D.φ g).toPseudofunctor
  m p := (D.m p).trans
  α := fun p q r s X ↦
    { hom := (D.α p q r s).hom.1.as.app X
      inv := (D.α p q r s).inv.1.as.app X
      hom_inv_id := congrArg (fun Γ ↦ Γ.1.as.app X) (D.α p q r s).hom_inv_id
      inv_hom_id := congrArg (fun Γ ↦ Γ.1.as.app X) (D.α p q r s).inv_hom_id } ≪≫ λ_ _
  α_natural := fun {g h l u v n} p q r s {X Y} f ↦ by
    have hN := (D.α p q r s).hom.1.as.naturality f
    simp only [comp_trans, naturality_comp_eq_pasteNat] at hN
    exact moveFst_of_pasteNat ((D.φ l).toPseudofunctor.mapSquare ((D.m p).trans.naturality f))
      ((D.m r).trans.naturality f) ((D.m q).trans.naturality ((D.φ g).map f))
      ((D.m s).trans.naturality f) hN

end HigherFusion.Reduction
