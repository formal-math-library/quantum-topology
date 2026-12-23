import Canon.Bridge.Proofs.TensorCat.TC.Composite

/-!
# Balanced functors of bimodule categories

A `Canon.BimoduleBalancedFunctor` is a balanced functor of bimodule categories in the official sense
`TensorCat.BalancedFunctor.IsBimoduleBalanced`, with the same balancing and the inverse lineators.

## Main definitions

* `Published2.Links.TensorMorita.balanced`: the official balanced functor.

## Main results

* `Published2.Links.TensorMorita.isBimoduleBalanced`: it respects the outer actions.
-/

noncomputable section

universe w

namespace Published2.Links.TensorMorita

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}

/-- The tensor product of a finite tensor category is right exact in the second factor. -/
theorem preservesFiniteColimits_tensorLeft (X : A.carrier) :
    Limits.PreservesFiniteColimits (tensorLeft X) :=
  (A.tensor_bilinear.1 X).2.2

/-- The tensor product of a finite tensor category is right exact in the first factor. -/
theorem preservesFiniteColimits_tensorRight (X : A.carrier) :
    Limits.PreservesFiniteColimits (tensorRight X) :=
  (A.tensor_bilinear.2 X).2.2

variable {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
  (T : Canon.BimoduleBalancedFunctor k A.toOther.carrier B.toOther.carrier C.toOther.carrier
    M.toOther.carrier N.toOther.carrier P.toOther.carrier)

/-- A balanced functor of finite bimodule categories as an official balanced functor. -/
abbrev balanced : BalancedFunctor k B.carrier M.carrier N.carrier P.carrier :=
  BalancedFunctor.ofOther T.toBalancedFunctor

/-- The left lineators of a balanced functor of finite bimodule categories. -/
instance balancedLeftLinear (n : N.carrier) :
    ((balanced T).functor.flip.obj n).LeftLinear A.carrier :=
  leftLinearOfLineator (T.toFunctor.flip.obj n) (fun a m => (T.leftIso a m n).symm)
    (fun {a a'} f m => by
      change (T.toFunctor.map (f ⊵ₗ m)).app n ≫ (T.leftIso a' m n).inv =
        (T.leftIso a m n).inv ≫ f ⊵ₗ (T.toFunctor.obj m).obj n
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.leftIso_naturality_left f m n), Iso.hom_inv_id,
        Category.comp_id])
    (fun a {m m'} g => by
      change (T.toFunctor.map (a ⊴ₗ g)).app n ≫ (T.leftIso a m' n).inv =
        (T.leftIso a m n).inv ≫ a ⊴ₗ (T.toFunctor.map g).app n
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.leftIso_naturality_middle a g n), Iso.hom_inv_id,
        Category.comp_id])
    (fun a a' m => by
      change (T.leftIso (a ⊗ a') m n).inv ≫ (αₗ a a' ((T.toFunctor.obj m).obj n)).hom =
        (T.toFunctor.map (αₗ a a' m).hom).app n ≫ (T.leftIso a (a' ⊙ₗ m) n).inv ≫
          a ⊴ₗ (T.leftIso a' m n).inv
      rw [Iso.inv_comp_eq, reassoc_of% (T.leftIso_assoc a a' m n)]
      simp [← MonoidalLeftAction.actionHomRight_comp])
    (fun m => by
      change (T.leftIso (𝟙_ A.carrier) m n).inv ≫ (λₗ ((T.toFunctor.obj m).obj n)).hom =
        (T.toFunctor.map (λₗ m).hom).app n
      rw [Iso.inv_comp_eq]
      exact (T.leftIso_unit m n).symm)

/-- The right lineators of a balanced functor of finite bimodule categories. -/
instance balancedRightLinear (m : M.carrier) :
    ((balanced T).functor.obj m).RightLinear C.carrier :=
  rightLinearOfLineator (T.toFunctor.obj m) (fun n e => (T.rightIso m n e).symm)
    (fun n {e e'} f => by
      change (T.toFunctor.obj m).map (n ⊴ᵣ f) ≫ (T.rightIso m n e').inv =
        (T.rightIso m n e).inv ≫ (T.toFunctor.obj m).obj n ⊴ᵣ f
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.rightIso_naturality_right m n f), Iso.hom_inv_id,
        Category.comp_id])
    (fun {n n'} g e => by
      change (T.toFunctor.obj m).map (g ⊵ᵣ e) ≫ (T.rightIso m n' e).inv =
        (T.rightIso m n e).inv ≫ (T.toFunctor.obj m).map g ⊵ᵣ e
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.rightIso_naturality_middle m g e), Iso.hom_inv_id,
        Category.comp_id])
    (fun n e e' => by
      change (T.rightIso m n (e ⊗ e')).inv ≫ (αᵣ ((T.toFunctor.obj m).obj n) e e').hom =
        (T.toFunctor.obj m).map (αᵣ n e e').hom ≫ (T.rightIso m (n ⊙ᵣ e) e').inv ≫
          (T.rightIso m n e).inv ⊵ᵣ e'
      rw [Iso.inv_comp_eq, reassoc_of% (T.rightIso_assoc m n e e')]
      simp [← MonoidalRightAction.comp_actionHomLeft])
    (fun n => by
      change (T.rightIso m n (𝟙_ C.carrier)).inv ≫ (ρᵣ ((T.toFunctor.obj m).obj n)).hom =
        (T.toFunctor.obj m).map (ρᵣ n).hom
      rw [Iso.inv_comp_eq]
      exact (T.rightIso_unit m n).symm)

/-- A balanced functor of finite bimodule categories respects the outer actions in the official
sense. -/
theorem isBimoduleBalanced : (balanced T).IsBimoduleBalanced A.carrier C.carrier := by
  refine ⟨fun a m n n' g => ?_, fun {m m'} f n e => ?_, fun a m n e => ?_,
      fun a m d n => ?_, fun m d n e => ?_⟩
  · change (T.toFunctor.obj (a ⊙ₗ m)).map g ≫ (T.leftIso a m n').inv =
      (T.leftIso a m n).inv ≫ a ⊴ₗ (T.toFunctor.obj m).map g
    rw [Iso.eq_inv_comp, ← reassoc_of% (T.leftIso_naturality_right a m g), Iso.hom_inv_id,
      Category.comp_id]
  · change (T.toFunctor.map f).app (n ⊙ᵣ e) ≫ (T.rightIso m' n e).inv =
      (T.rightIso m n e).inv ≫ (T.toFunctor.map f).app n ⊵ᵣ e
    rw [Iso.eq_inv_comp, ← reassoc_of% (T.rightIso_naturality_left f n e), Iso.hom_inv_id,
      Category.comp_id]
  · change (T.leftIso a m (n ⊙ᵣ e)).inv ≫ a ⊴ₗ (T.rightIso m n e).inv =
      (T.rightIso (a ⊙ₗ m) n e).inv ≫ (T.leftIso a m n).inv ⊵ᵣ e ≫
        (BimoduleCategory.middleAssocIso a ((T.toFunctor.obj m).obj n) e).hom
    rw [Iso.eq_inv_comp, ← cancel_epi ((T.leftIso a m n).hom ⊵ᵣ e)]
    erw [reassoc_of% (T.leftIso_rightIso a m n e)]
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.actionHomRight_comp]
    rfl
  · change (T.balance (a ⊙ₗ m) d n).hom ≫ (T.leftIso a m (d ⊙ₗ n)).inv =
      (T.toFunctor.map (BimoduleCategory.middleAssocIso a m d).hom).app n ≫
        (T.leftIso a (m ⊙ᵣ d) n).inv ≫ a ⊴ₗ (T.balance m d n).hom
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, T.leftIso_balance,
      Iso.inv_hom_id_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    erw [Iso.hom_inv_id]
    simp
  · change (T.balance m d (n ⊙ᵣ e)).hom ≫
        (T.toFunctor.obj m).map (BimoduleCategory.middleAssocIso d n e).inv ≫
          (T.rightIso m (d ⊙ₗ n) e).inv =
      (T.rightIso (m ⊙ᵣ d) n e).inv ≫ (T.balance m d n).hom ⊵ᵣ e
    rw [Iso.eq_inv_comp, ← cancel_mono (T.rightIso m (d ⊙ₗ n) e).hom, Category.assoc,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, T.rightIso_balance]
    rfl

end Published2.Links.TensorMorita
