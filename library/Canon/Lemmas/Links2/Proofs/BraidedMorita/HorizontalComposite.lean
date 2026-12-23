/-
Horizontal composites of centred bimodule categories: the structure of the proofs and the official
one.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.HorizontalTransport
import Canon.BraidedDualizability.RigidBrTens.Proofs.HCompositeForward
import Canon.Lemmas.Links2.Proofs.BraidedMorita.Centered
import Canon.Lemmas.Links2.Proofs.BraidedMorita.Composition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.InducedFunctor

/-!
# Horizontal composites of centred bimodule categories

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions. A horizontal composite of two centred
bimodule categories is their relative tensor product over the middle braided category, on which
pairs act componentwise. For official central algebras and centred bimodule categories the structure
of the proofs, `Canon.HorizontalComposition`, is the official one,
`PrTensor.CenteredBimod.HComposite`.

Any central algebra of the proofs is one of these up to an isomorphism of central structures, and
horizontal composites and the functors that they induce move along such isomorphisms.

## Main definitions and statements

* `Published2.Links.BraidedMorita.hcompositeEquiv`: horizontal composites.
* `Published2.Links.BraidedMorita.horizontalMove`: horizontal composites between central algebras
  of the proofs, moved to the corresponding official central algebras.
* `Published2.Links.BraidedMorita.isHorizontallyInduced_move`: the induced functors.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
open BraidedDualizability BraidedDualizability.CentralStructureIso Canon.Bridge.PrTensorCells
open scoped CategoryTheory.Prod

universe u

namespace Published2.Links.BraidedMorita

variable {k : Type u} [Field k]

section Official

/-- The centred structure of an official centred bimodule category that is translated forth and
back. -/
theorem centering_centeredBack {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
    (M : PrTensor.CenteredBimod C D) : (centeredBack (centered M)).centering = M.centering :=
  eq_of_heq (congr_arg_heq (fun X => X.centering) (centeredBack_centered M))

variable {A₁ A₂ A₃ : PrTensor.BrTensCat k} {C₁ D₁ : PrTensor.CentralAlg A₁ A₂}
  {C₂ D₂ : PrTensor.CentralAlg A₂ A₃} {X Y : PrTensor.CentralAlg A₁ A₃}
  {M : PrTensor.CenteredBimod C₁ D₁} {N : PrTensor.CenteredBimod C₂ D₂}
  {c : PrTensor.CentralAlg.Composite C₁ C₂ X} {d : PrTensor.CentralAlg.Composite D₁ D₂ Y}
  {Q : PrTensor.CenteredBimod X Y}

/-- A horizontal composite of the proofs as an official one. -/
noncomputable def hcompositeOf (h : Canon.HorizontalComposition (algComposition c)
    (algComposition d) (centered M) (centered N) (centered Q)) :
    PrTensor.CenteredBimod.HComposite M N c d Q :=
  let h' := hcompositeBack h
  { functor := h'.functor
    isRelativeDeligneKellyProduct := h'.isRelativeDeligneKellyProduct
    leftIso := h'.leftIso
    rightIso := h'.rightIso
    leftIso_naturality := h'.leftIso_naturality
    rightIso_naturality := h'.rightIso_naturality
    leftIso_associativity := h'.leftIso_associativity
    leftIso_unitality := h'.leftIso_unitality
    rightIso_associativity := h'.rightIso_associativity
    rightIso_unitality := h'.rightIso_unitality
    middle := h'.middle
    leftIso_balancing := h'.leftIso_balancing
    balancing_leftIso := h'.balancing_leftIso
    rightIso_balancing := h'.rightIso_balancing
    balancing_rightIso := h'.balancing_rightIso
    centering_eq := fun p m n => by
      have h := h'.centering_eq p m n
      rw [centering_centeredBack] at h
      exact h }

variable (M N c d Q) in
/-- **Horizontal composites of centred bimodule categories.** The official presentations of `Q` as
the composite of `M` and `N` along the middle braided category are those of the proofs. -/
noncomputable def hcompositeEquiv : PrTensor.CenteredBimod.HComposite M N c d Q ≃
    Canon.HorizontalComposition (algComposition c) (algComposition d) (centered M) (centered N)
      (centered Q) where
  toFun := hcompositeForward
  invFun := hcompositeOf
  left_inv _ := rfl
  right_inv _ := rfl

end Official

attribute [local instance] Canon.CenteredBimodule.outerRightAction
  Canon.CenteredBimodule.outerLeftAction

section Composite

/-- Mutually inverse morphisms cancel under a right action. -/
theorem action_cancel {D Q : Type*} [Category D] [MonoidalCategory D] [Category Q]
    [MonoidalRightAction D Q] {d d' d'' : D} {f : d ⟶ d'} {f' : d' ⟶ d} (h : f ≫ f' = 𝟙 d) (q : Q)
    (g : d ⟶ d'') : q ⊴ᵣ f ≫ q ⊴ᵣ (f' ≫ g) = q ⊴ᵣ g := by
  rw [← MonoidalRightAction.actionHomRight_comp, reassoc_of% h]

variable {A₁ A₂ A₃ : Canon.BraidedTensorCat.{u, u, u + 1} k} {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A₁.carrier A₃.carrier T.carrier}
  {C₁ D₁ : Canon.CentralAlgebra A₁ A₂} {C₂ D₂ : Canon.CentralAlgebra A₂ A₃}
  {X Y : Canon.CentralAlgebra A₁ A₃} {M : Canon.CenteredBimodule C₁ D₁}
  {N : Canon.CenteredBimodule C₂ D₂}

/-- A horizontal composite stays one when its source is replaced by an isomorphic one. -/
noncomputable def horizontalSource (e : CentralStructureIso s t)
    {g : Canon.CentralAlgebraComposition C₁ C₂ (⟨T, s⟩ : Canon.CentralAlgebra A₁ A₃)}
    {g' : Canon.CentralAlgebraComposition D₁ D₂ Y}
    {Z : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A₁ A₃) Y}
    (h : Canon.HorizontalComposition g g' M N Z) :
    Canon.HorizontalComposition (e.compositionTarget g) g' M N (e.source Z) where
  toFunctor := h.toFunctor
  rightExactLinear_left := h.rightExactLinear_left
  rightExactLinear_right := h.rightExactLinear_right
  balance := h.balance
  balance_naturality_left := h.balance_naturality_left
  balance_naturality_middle := h.balance_naturality_middle
  balance_naturality_right := h.balance_naturality_right
  pentagon := h.pentagon
  triangle := h.triangle
  leftIso := h.leftIso
  leftIso_naturality := h.leftIso_naturality
  leftIso_assoc := h.leftIso_assoc
  leftIso_unit := h.leftIso_unit
  leftIso_balance := h.leftIso_balance
  leftIso_middle := h.leftIso_middle
  rightIso := h.rightIso
  rightIso_naturality := h.rightIso_naturality
  rightIso_assoc := h.rightIso_assoc
  rightIso_unit := h.rightIso_unit
  rightIso_balance := h.rightIso_balance
  rightIso_middle := h.rightIso_middle
  actions_commute := h.actions_commute
  universal := h.universal
  centeredLeft a m n := by
    have ho := congrArg ((e.leftIso.inv.app a).f ⊵ₗ (h.toFunctor.obj m).obj n ≫ ·)
      (h.centeredLeft a m n)
    refine Eq.trans (Category.assoc _ _ _) (ho.trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm)
  centeredRight a m n := by
    have ho := congrArg ((e.rightIso.inv.app a).f ⊵ₗ (h.toFunctor.obj m).obj n ≫ ·)
      (h.centeredRight a m n)
    refine Eq.trans (Category.assoc _ _ _) (ho.trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm)

/-- A horizontal composite stays one when its target is replaced by an isomorphic one. -/
noncomputable def horizontalTarget (e : CentralStructureIso s t)
    {g : Canon.CentralAlgebraComposition C₁ C₂ X}
    {g' : Canon.CentralAlgebraComposition D₁ D₂ (⟨T, s⟩ : Canon.CentralAlgebra A₁ A₃)}
    {Z : Canon.CenteredBimodule X (⟨T, s⟩ : Canon.CentralAlgebra A₁ A₃)}
    (h : Canon.HorizontalComposition g g' M N Z) :
    Canon.HorizontalComposition g (e.compositionTarget g') M N (e.target Z) where
  toFunctor := h.toFunctor
  rightExactLinear_left := h.rightExactLinear_left
  rightExactLinear_right := h.rightExactLinear_right
  balance := h.balance
  balance_naturality_left := h.balance_naturality_left
  balance_naturality_middle := h.balance_naturality_middle
  balance_naturality_right := h.balance_naturality_right
  pentagon := h.pentagon
  triangle := h.triangle
  leftIso := h.leftIso
  leftIso_naturality := h.leftIso_naturality
  leftIso_assoc := h.leftIso_assoc
  leftIso_unit := h.leftIso_unit
  leftIso_balance := h.leftIso_balance
  leftIso_middle := h.leftIso_middle
  rightIso := h.rightIso
  rightIso_naturality := h.rightIso_naturality
  rightIso_assoc := h.rightIso_assoc
  rightIso_unit := h.rightIso_unit
  rightIso_balance := h.rightIso_balance
  rightIso_middle := h.rightIso_middle
  actions_commute := h.actions_commute
  universal := h.universal
  centeredLeft a m n := by
    have hi : (e.leftIso.hom.app a).f ≫ (e.leftIso.inv.app a).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.leftIso.hom_inv_id_app a)
    refine Eq.trans ?_ (h.centeredLeft a m n)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (action_cancel (D := T.carrier) (Q := Z.carrier) hi _ (g'.leftIso.hom.app a)))
  centeredRight a m n := by
    have hi : (e.rightIso.hom.app a).f ≫ (e.rightIso.inv.app a).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.rightIso.hom_inv_id_app a)
    refine Eq.trans ?_ (h.centeredRight a m n)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (action_cancel (D := T.carrier) (Q := Z.carrier) hi _ (g'.rightIso.hom.app a)))

end Composite

section Induced

/-- A square stays commutative when a morphism is put in front of its two sides. -/
theorem comp_square {Q Q' : Type*} [Category Q] [Category Q'] (H : Q ⥤ Q') {x₀ x₁ x₂ : Q}
    {y₀ y₁ y₂ z w₀ w₁ : Q'} {b : x₀ ⟶ x₂} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} (hb : b = b₁ ≫ b₂)
    {i₀ : H.obj x₀ ⟶ y₀} {i₁ : H.obj x₁ ⟶ y₁} {i₂ : H.obj x₂ ⟶ y₂} {c : y₂ ⟶ z} {d₀ : y₀ ⟶ w₀}
    {d₁ : y₁ ⟶ w₁} {f₁ : y₀ ⟶ y₁} {f₂ : w₀ ⟶ w₁} {a : w₁ ⟶ z} {a' : w₀ ⟶ z} (ha : a' = f₂ ≫ a)
    (h₂ : H.map b₂ ≫ i₂ ≫ c = i₁ ≫ d₁ ≫ a) (h₁ : H.map b₁ ≫ i₁ = i₀ ≫ f₁)
    (h : f₁ ≫ d₁ = d₀ ≫ f₂) : H.map b ≫ i₂ ≫ c = i₀ ≫ d₀ ≫ a' := by
  rw [hb, H.map_comp, Category.assoc, h₂, reassoc_of% h₁, reassoc_of% h, ha]

/-- A square stays commutative when a morphism is put behind its two sides. -/
theorem square_comp {Q Q' : Type*} [Category Q] [Category Q'] (H : Q ⥤ Q') {x₁ x₂ x₃ : Q}
    {y₁ y₂ y₃ z z' w₁ : Q'} {b : x₁ ⟶ x₃} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} (hb : b = b₂ ≫ b₃)
    {i₁ : H.obj x₁ ⟶ y₁} {i₂ : H.obj x₂ ⟶ y₂} {i₃ : H.obj x₃ ⟶ y₃} {c : y₂ ⟶ z} {c' : y₃ ⟶ z'}
    {d₁ : y₁ ⟶ w₁} {g₁ : y₂ ⟶ y₃} {g₂ : z ⟶ z'} {a : w₁ ⟶ z} {a' : w₁ ⟶ z'} (ha : a' = a ≫ g₂)
    (h₂ : H.map b₂ ≫ i₂ ≫ c = i₁ ≫ d₁ ≫ a) (h₁ : H.map b₃ ≫ i₃ = i₂ ≫ g₁)
    (h : g₁ ≫ c' = c ≫ g₂) : H.map b ≫ i₃ ≫ c' = i₁ ≫ d₁ ≫ a' := by
  rw [hb, H.map_comp, Category.assoc, reassoc_of% h₁, h, reassoc_of% h₂, ha]

variable {A B E : Canon.BraidedTensorCat.{u, u, u + 1} k} {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier} (e : CentralStructureIso s t)

/-- Induced functors of horizontal composites, when the target of the first factor is replaced by an
isomorphic one. -/
theorem isHorizontallyInduced_targetFst {C₁ : Canon.CentralAlgebra A B}
    {C₂ D₂ : Canon.CentralAlgebra B E} {X Y : Canon.CentralAlgebra A E}
    {g : Canon.CentralAlgebraComposition C₁ C₂ X}
    {g' : Canon.CentralAlgebraComposition (⟨T, s⟩ : Canon.CentralAlgebra A B) D₂ Y}
    {M M' : Canon.CenteredBimodule C₁ (⟨T, s⟩ : Canon.CentralAlgebra A B)}
    {N N' : Canon.CenteredBimodule C₂ D₂} {Z Z' : Canon.CenteredBimodule X Y}
    {h : Canon.HorizontalComposition g g' M N Z} {h' : Canon.HorizontalComposition g g' M' N' Z'}
    {F : Canon.CenteredBimodule.Hom M M'} {G : Canon.CenteredBimodule.Hom N N'}
    {H : Canon.CenteredBimodule.Hom Z Z'} (φ : Canon.IsHorizontallyInduced h h' F G H) :
    Canon.IsHorizontallyInduced (e.horizontalTargetFst h) (e.horizontalTargetFst h')
      (homTargetEquiv e M M' F) G H := by
  obtain ⟨φ⟩ := φ
  refine ⟨⟨φ.iso, φ.naturality, fun m a n => ?_, φ.leftAction, φ.rightAction⟩⟩
  have hn := φ.naturality ((m : M.carrier) ⊴ᵣ (e.rightIso.inv.app a).f) (𝟙 n)
  have hd := congrArg (fun f => (h'.toFunctor.map f).app (G.functor.toFunctor.obj n))
    (δᵣ_naturality_right F.functor.toFunctor (m : M.carrier) (e.rightIso.inv.app a).f)
  refine comp_square H.functor.toFunctor (balancedTargetFst_shift e h m a n)
    (balancedTargetFst_shift e h' (F.functor.toFunctor.obj m) a (G.functor.toFunctor.obj n))
    (φ.balance m a n) (f₁ := (h'.toFunctor.map (F.functor.toFunctor.map
      ((m : M.carrier) ⊴ᵣ (e.rightIso.inv.app a).f))).app (G.functor.toFunctor.obj n)) ?_ ?_
  · simp only [CategoryTheory.Functor.map_id, Category.comp_id] at hn
    exact hn
  · simp only [Functor.map_comp, NatTrans.comp_app] at hd
    exact hd

/-- Induced functors of horizontal composites, when the source of the second factor is replaced by
an isomorphic one. -/
theorem isHorizontallyInduced_sourceSnd {C₁ D₁ : Canon.CentralAlgebra E A}
    {D₂ : Canon.CentralAlgebra A B} {X Y : Canon.CentralAlgebra E B}
    {g : Canon.CentralAlgebraComposition C₁ (⟨T, s⟩ : Canon.CentralAlgebra A B) X}
    {g' : Canon.CentralAlgebraComposition D₁ D₂ Y} {M M' : Canon.CenteredBimodule C₁ D₁}
    {N N' : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) D₂}
    {Z Z' : Canon.CenteredBimodule X Y} {h : Canon.HorizontalComposition g g' M N Z}
    {h' : Canon.HorizontalComposition g g' M' N' Z'} {F : Canon.CenteredBimodule.Hom M M'}
    {G : Canon.CenteredBimodule.Hom N N'} {H : Canon.CenteredBimodule.Hom Z Z'}
    (φ : Canon.IsHorizontallyInduced h h' F G H) :
    Canon.IsHorizontallyInduced (e.horizontalSourceSnd h) (e.horizontalSourceSnd h') F
      (homSourceEquiv e N N' G) H := by
  obtain ⟨φ⟩ := φ
  refine ⟨⟨φ.iso, φ.naturality, fun m a n => ?_, φ.leftAction, φ.rightAction⟩⟩
  have hn := φ.naturality (𝟙 m) ((e.leftIso.hom.app a).f ⊵ₗ (n : N.carrier))
  have hd := congrArg (fun f => (h'.toFunctor.obj (F.functor.toFunctor.obj m)).map f)
    (δₗ_naturality_left G.functor.toFunctor (e.leftIso.hom.app a).f (n : N.carrier))
  refine square_comp H.functor.toFunctor (balancedSourceSnd_shift e h m a n)
    (balancedSourceSnd_shift e h' (F.functor.toFunctor.obj m) a (G.functor.toFunctor.obj n))
    (φ.balance m a n) (g₁ := (h'.toFunctor.obj (F.functor.toFunctor.obj m)).map
      (G.functor.toFunctor.map ((e.leftIso.hom.app a).f ⊵ₗ (n : N.carrier)))) ?_ ?_
  · simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hn
    exact (congrArg (fun f => H.functor.toFunctor.map f ≫ _) (Category.id_comp _).symm).trans hn
  · simp only [Functor.map_comp] at hd
    exact hd

end Induced

section Move

variable {A₁ A₂ A₃ : PrTensor.BrTensCat k} {C₁ D₁ : Canon.CentralAlgebra (br A₁) (br A₂)}
  {C₂ D₂ : Canon.CentralAlgebra (br A₂) (br A₃)} {X Y : Canon.CentralAlgebra (br A₁) (br A₃)}

/-- A centred bimodule category between central algebras of the proofs, moved to the corresponding
official central algebras. -/
noncomputable abbrev move {A B : PrTensor.BrTensCat k} {Z W : Canon.CentralAlgebra (br A) (br B)}
    (M : Canon.CenteredBimodule Z W) :
    Canon.CenteredBimodule (alg (algBack Z)) (alg (algBack W)) :=
  (algBackIso W).symm.target ((algBackIso Z).symm.source M)

/-- A functor of centred bimodule categories between central algebras of the proofs, moved to the
corresponding official central algebras. -/
noncomputable abbrev moveHom {A B : PrTensor.BrTensCat k}
    {Z W : Canon.CentralAlgebra (br A) (br B)} {M N : Canon.CenteredBimodule Z W}
    (F : Canon.CenteredBimodule.Hom M N) : Canon.CenteredBimodule.Hom (move M) (move N) :=
  homTargetEquiv (algBackIso W).symm _ _ (homSourceEquiv (algBackIso Z).symm M N F)

/-- A composite of central algebras of the proofs, moved to the corresponding official central
algebras. -/
noncomputable abbrev moveComposition (g : Canon.CentralAlgebraComposition C₁ C₂ X) :
    Canon.CentralAlgebraComposition (alg (algBack C₁)) (alg (algBack C₂)) (alg (algBack X)) :=
  (algBackIso X).symm.compositionTarget
    ((algBackIso C₂).symm.compositionSnd ((algBackIso C₁).symm.compositionFst g))

variable {g : Canon.CentralAlgebraComposition C₁ C₂ X}
  {g' : Canon.CentralAlgebraComposition D₁ D₂ Y} {M M' : Canon.CenteredBimodule C₁ D₁}
  {N N' : Canon.CenteredBimodule C₂ D₂} {Z Z' : Canon.CenteredBimodule X Y}

/-- A horizontal composite between central algebras of the proofs, moved to the corresponding
official central algebras. -/
noncomputable def horizontalMove (h : Canon.HorizontalComposition g g' M N Z) :
    Canon.HorizontalComposition (moveComposition g) (moveComposition g') (move M) (move N)
      (move Z) :=
  horizontalTarget (algBackIso Y).symm (horizontalSource (algBackIso X).symm
    ((algBackIso D₂).symm.horizontalTargetSnd ((algBackIso C₂).symm.horizontalSourceSnd
      ((algBackIso D₁).symm.horizontalTargetFst ((algBackIso C₁).symm.horizontalSourceFst h)))))

/-- The functors that are induced on horizontal composites stay the same when the composites are
moved to the corresponding official central algebras. -/
theorem isHorizontallyInduced_move {h : Canon.HorizontalComposition g g' M N Z}
    {h' : Canon.HorizontalComposition g g' M' N' Z'} {F : Canon.CenteredBimodule.Hom M M'}
    {G : Canon.CenteredBimodule.Hom N N'} {H : Canon.CenteredBimodule.Hom Z Z'}
    (φ : Canon.IsHorizontallyInduced h h' F G H) :
    Canon.IsHorizontallyInduced (horizontalMove h) (horizontalMove h') (moveHom F) (moveHom G)
      (moveHom H) := by
  have φ₁ : Canon.IsHorizontallyInduced ((algBackIso C₁).symm.horizontalSourceFst h)
      ((algBackIso C₁).symm.horizontalSourceFst h') (homSourceEquiv (algBackIso C₁).symm M M' F)
      G H :=
    φ.map fun φ => ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩
  exact (isHorizontallyInduced_sourceSnd (algBackIso C₂).symm
    (isHorizontallyInduced_targetFst (algBackIso D₁).symm φ₁)).map fun φ =>
      ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩

end Move

end Published2.Links.BraidedMorita
