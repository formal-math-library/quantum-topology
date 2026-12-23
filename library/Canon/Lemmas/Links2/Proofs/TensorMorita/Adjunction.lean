import Canon.Lemmas.Links2.Proofs.TensorMorita.Composite
import Canon.Lemmas.Links2.Proofs.TensorMorita.LeftZigzag
import Canon.Lemmas.Links2.Proofs.TensorMorita.RightZigzag
import Canon.Lemmas.TensorCat.AssociatorBasic
import Canon.Lemmas.TensorCat.AssociatorUnique
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedFunctorCongr
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Other.Proofs.HigherCategory.TensorMorita.Dualizable

/-!
# Adjunctions of finite bimodule categories

`Canon.BimoduleAdjunction M N` writes each of the two triangles of an adjunction of bimodule
categories by means of one balanced functor. The official notion `TensorCat.FinBimodCat.Adjunction`
composes induced functors and associators instead. The two notions agree, and so do chains of
adjunctions that are infinite in both directions.

## Main results

* `Published2.Links.TensorMorita.nonempty_bimoduleZigzagLeft_iff`,
  `Published2.Links.TensorMorita.nonempty_bimoduleZigzagRight_iff`: the two triangles agree.
* `Published2.Links.TensorMorita.nonempty_bimoduleAdjunction_iff`: adjunctions agree.
* `Published2.Links.TensorMorita.hasAdjointChain_iff`: infinite chains of adjunctions agree.
-/

noncomputable section

universe w

namespace Published2.Links.TensorMorita

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open FinBimodCat (toOtherFunctor)

section Universal

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}
  {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  (c : FinBimodCat.Composite M N P)

/-- A bimodule functor `K` out of a composite is induced by identities, from the composite to the
composite followed by `K`. -/
theorem isInducedFunctor_postcomp (K : P ⟶ P') :
    IsInducedFunctor c.functor (balanced (c.toOther.postcomp (toOtherFunctor K))) (𝟙 M) (𝟙 N)
      K := by
  refine ⟨fun u v => Iso.refl _, fun {u u' v v'} f f' => ?_, fun u β v => ?_, fun d u v => ?_,
    fun u v d => ?_⟩
  · exact (Category.comp_id _).trans ((K.toFunctor.map_comp _ _).trans (Category.id_comp _).symm)
  · refine Eq.trans ?_ (Category.id_comp _).symm
    change K.toFunctor.map _ ≫ 𝟙 _ ≫
        K.toFunctor.map ((c.functor.functor.obj u).map (𝟙 _)) =
      K.toFunctor.map ((c.functor.functor.map (𝟙 _)).app v) ≫
        K.toFunctor.map (c.functor.balancing u β v).hom
    simp
  · refine Eq.trans ?_ (Category.id_comp _).symm
    change K.toFunctor.map _ ≫ _ ≫ d ⊴ₗ 𝟙 _ =
      K.toFunctor.map ((c.functor.functor.map (𝟙 _)).app v) ≫
        K.toFunctor.map _ ≫ δₗ K.toFunctor d _
    simp
    rfl
  · refine Eq.trans ?_ (Category.id_comp _).symm
    change K.toFunctor.map _ ≫ _ ≫ 𝟙 _ ⊵ᵣ d =
      K.toFunctor.map ((c.functor.functor.obj u).map (𝟙 _)) ≫
        K.toFunctor.map _ ≫ δᵣ K.toFunctor _ d
    simp
    rfl

variable {b : BalancedFunctor k B.carrier M'.carrier N'.carrier P'.carrier}
  [∀ n : N'.carrier, Functor.LeftLinear (b.functor.flip.obj n) A.carrier]
  [∀ m : M'.carrier, Functor.RightLinear (b.functor.obj m) C.carrier]

/-- Two bimodule functors induce one from a composite to the target of a balanced functor. -/
theorem exists_isInduced (hb : b.IsBimoduleBalanced A.carrier C.carrier) (F : M ⟶ M')
    (G : N ⟶ N') : ∃ H : P ⟶ P', IsInducedFunctor c.functor b F G H :=
  c.isRelativeDeligneProduct.exists_isInducedFunctor P'.isFiniteAbelian.abelian
    c.isBimoduleBalanced hb P.leftAction_bilinear.1 P.rightAction_bilinear.1
    P'.leftAction_bilinear.1 P'.rightAction_bilinear.1 F G

/-- Two bimodule functors induced by the same pair are isomorphic. -/
theorem nonempty_iso_of_isInduced {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'}
    (h : IsInducedFunctor c.functor b F G H) (h' : IsInducedFunctor c.functor b F G H') :
    Nonempty (H ≅ H') :=
  IsInducedFunctor.nonempty_iso c.isRelativeDeligneProduct P'.isFiniteAbelian.abelian
    P.leftAction_bilinear.1 P.rightAction_bilinear.1
    P'.leftAction_bilinear.1 P'.rightAction_bilinear.1 h h'

end Universal

section Triangles

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular preservesFiniteColimits_tensorLeft
  preservesFiniteColimits_tensorRight

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}
  {F : FinBimodCat k A B} {G : FinBimodCat k B A} {GF : FinBimodCat k A A} {FG : FinBimodCat k B B}
  (cGF : FinBimodCat.Composite F G GF) (cFG : FinBimodCat.Composite G F FG)
  (η : FinBimodCat.regular A ⟶ GF) (ε : FG ⟶ FinBimodCat.regular B)

/-- **The first triangle.** For bimodule categories `F` and `G` with composites in both orders, a
unit and a counit, the first triangle in the form of one balanced functor is the official one. -/
theorem nonempty_bimoduleZigzagLeft_iff (h₁ h₂) :
    Nonempty (Canon.BimoduleZigzagLeft (C := A.carrier) (D := B.carrier) (M := F.carrier)
      (N := G.carrier) (P := GF.carrier) (Q := FG.carrier) cGF.toOther cFG.toOther
      (toOtherFunctor η) (toOtherFunctor ε) h₁ h₂) ↔
    ∃ (X Y : FinBimodCat k A B) (cX : FinBimodCat.Composite GF F X)
      (cY : FinBimodCat.Composite F FG Y) (h₁ : F ⟶ X) (a : X ⟶ Y) (h₂ : Y ⟶ F),
      (FinBimodCat.Composite.leftUnit F).IsInduced cX η (𝟙 F) h₁ ∧
        FinBimodCat.Composite.IsAssociator cGF cX cFG cY a ∧
          cY.IsInduced (FinBimodCat.Composite.rightUnit F) (𝟙 F) ε h₂ ∧
            Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 F) := by
  constructor
  · rintro ⟨T, iso, triangle, h⟩
    have hI : IsInducedFunctor (FinBimodCat.Composite.leftUnit F).functor (balanced T) η (𝟙 F)
        (𝟙 F) :=
      ⟨_, isInducedFunctorIso_of_left h⟩
    obtain ⟨X, ⟨cX⟩⟩ := FinBimodCat.exists_composite GF F
    obtain ⟨Y, ⟨cY⟩⟩ := FinBimodCat.exists_composite F FG
    obtain ⟨a, a', ha, -, -⟩ := FinBimodCat.Composite.exists_isAssociator cGF cX cFG cY
    obtain ⟨h₁, hh₁⟩ := exists_isInduced (FinBimodCat.Composite.leftUnit F) cX.isBimoduleBalanced
      η (𝟙 F)
    obtain ⟨h₂, hh₂⟩ := exists_isInduced cY
      (FinBimodCat.Composite.rightUnit F).isBimoduleBalanced (𝟙 F) ε
    obtain ⟨H, hH⟩ := exists_isInduced cX (isBimoduleBalanced T) (𝟙 GF) (𝟙 F)
    have ha₂ := isAssociator_comp ha (isBimoduleBalanced _)
      (FinBimodCat.Composite.rightUnit F).isBimoduleBalanced (isInducedFunctor_postcomp cFG ε) hh₂
    obtain ⟨e, he⟩ := (exists_isAssociatorIso_iff (isBimoduleBalanced T)
      (isInducedFunctor_id cGF.functor) hH).2 ⟨_, isRebracketing_of_left h⟩
    obtain ⟨ψ⟩ := IsAssociator.nonempty_iso cGF.isRelativeDeligneProduct cX.isRelativeDeligneProduct
      F.isFiniteAbelian.abelian GF.rightAction_bilinear.1 X.leftAction_bilinear.1
      X.rightAction_bilinear.1 F.leftAction_bilinear.1 F.rightAction_bilinear.1 ha₂
      ⟨cGF.isBimoduleBalanced, cX.isBimoduleBalanced, isBimoduleBalanced _,
        (FinBimodCat.Composite.rightUnit F).isBimoduleBalanced, e, he⟩
    obtain ⟨χ⟩ := nonempty_iso_of_isInduced (FinBimodCat.Composite.leftUnit F)
      (IsInducedFunctor.congr (isBimoduleBalanced T) (Bicategory.rightUnitor η)
        (Bicategory.leftUnitor (𝟙 F)) (IsInducedFunctor.comp hh₁ hH)) hI
    exact ⟨X, Y, cX, cY, h₁, a, h₂, hh₁, ha, hh₂, ⟨Bicategory.whiskerLeftIso h₁ ψ ≪≫ χ⟩⟩
  · rintro ⟨X, Y, cX, cY, h₁, a, h₂, hh₁, ha, hh₂, ⟨φ⟩⟩
    have hK := isInducedFunctor_postcomp cX (a ≫ h₂)
    have ha₂ := isAssociator_comp ha (isBimoduleBalanced _)
      (FinBimodCat.Composite.rightUnit F).isBimoduleBalanced (isInducedFunctor_postcomp cFG ε) hh₂
    obtain ⟨iso, hR⟩ := (exists_isAssociatorIso_iff (isBimoduleBalanced _)
      (isInducedFunctor_id cGF.functor) hK).1 ha₂.exists_isAssociatorIso
    obtain ⟨e, he⟩ := IsInducedFunctor.of_iso φ
      (IsInducedFunctor.congr (isBimoduleBalanced _) (Bicategory.rightUnitor η)
        (Bicategory.leftUnitor (𝟙 F)) (IsInducedFunctor.comp hh₁ hK))
    exact ⟨_, _, _, isBimoduleZigzagLeft hR he⟩

/-- **The second triangle.** For bimodule categories `F` and `G` with composites in both orders, a
unit and a counit, the second triangle in the form of one balanced functor is the official one. -/
theorem nonempty_bimoduleZigzagRight_iff (h₁ h₂) :
    Nonempty (Canon.BimoduleZigzagRight (C := A.carrier) (D := B.carrier) (M := F.carrier)
      (N := G.carrier) (P := GF.carrier) (Q := FG.carrier) cGF.toOther cFG.toOther
      (toOtherFunctor η) (toOtherFunctor ε) h₁ h₂) ↔
    ∃ (X Y : FinBimodCat k B A) (cX : FinBimodCat.Composite G GF X)
      (cY : FinBimodCat.Composite FG G Y) (h₁ : G ⟶ X) (a : Y ⟶ X) (a' : X ⟶ Y) (h₂ : Y ⟶ G),
      (FinBimodCat.Composite.rightUnit G).IsInduced cX (𝟙 G) η h₁ ∧
        FinBimodCat.Composite.IsAssociator cFG cY cGF cX a ∧
          Nonempty (a' ≫ a ≅ 𝟙 X) ∧ Nonempty (a ≫ a' ≅ 𝟙 Y) ∧
            cY.IsInduced (FinBimodCat.Composite.leftUnit G) ε (𝟙 G) h₂ ∧
              Nonempty (h₁ ≫ a' ≫ h₂ ≅ 𝟙 G) := by
  constructor
  · rintro ⟨T, iso, triangle, h⟩
    have hI : IsInducedFunctor (FinBimodCat.Composite.rightUnit G).functor (balanced T) (𝟙 G) η
        (𝟙 G) :=
      ⟨_, isInducedFunctorIso_of_right h⟩
    obtain ⟨X, ⟨cX⟩⟩ := FinBimodCat.exists_composite G GF
    obtain ⟨Y, ⟨cY⟩⟩ := FinBimodCat.exists_composite FG G
    obtain ⟨a, a', ha, ⟨α⟩, ⟨β⟩⟩ := FinBimodCat.Composite.exists_isAssociator cFG cY cGF cX
    obtain ⟨h₁, hh₁⟩ := exists_isInduced (FinBimodCat.Composite.rightUnit G) cX.isBimoduleBalanced
      (𝟙 G) η
    obtain ⟨h₂, hh₂⟩ := exists_isInduced cY
      (FinBimodCat.Composite.leftUnit G).isBimoduleBalanced ε (𝟙 G)
    obtain ⟨H, hH⟩ := exists_isInduced cX (isBimoduleBalanced T) (𝟙 G) (𝟙 GF)
    have ha₂ := isAssociator_comp ha cGF.isBimoduleBalanced (isBimoduleBalanced T)
      (isInducedFunctor_id cGF.functor) hH
    obtain ⟨e, he⟩ := (exists_isAssociatorIso_iff
      (FinBimodCat.Composite.leftUnit G).isBimoduleBalanced (isInducedFunctor_postcomp cFG ε)
      hh₂).2 ⟨_, isRebracketing_of_right h⟩
    obtain ⟨ψ⟩ := IsAssociator.nonempty_iso (a := h₂) cFG.isRelativeDeligneProduct
      cY.isRelativeDeligneProduct G.isFiniteAbelian.abelian FG.rightAction_bilinear.1
      Y.leftAction_bilinear.1 Y.rightAction_bilinear.1 G.leftAction_bilinear.1
      G.rightAction_bilinear.1
      ⟨cFG.isBimoduleBalanced, cY.isBimoduleBalanced, cGF.isBimoduleBalanced,
        isBimoduleBalanced T, e, he⟩ ha₂
    obtain ⟨χ⟩ := nonempty_iso_of_isInduced (FinBimodCat.Composite.rightUnit G)
      (IsInducedFunctor.congr (isBimoduleBalanced T) (Bicategory.leftUnitor (𝟙 G))
        (Bicategory.rightUnitor η) (IsInducedFunctor.comp hh₁ hH)) hI
    have ω : a' ≫ h₂ ≅ H :=
      Bicategory.whiskerLeftIso a' ψ ≪≫ (Bicategory.associator a' a H).symm ≪≫
        Bicategory.whiskerRightIso β H ≪≫ Bicategory.leftUnitor H
    exact ⟨X, Y, cX, cY, h₁, a, a', h₂, hh₁, ha, ⟨β⟩, ⟨α⟩, hh₂,
      ⟨Bicategory.whiskerLeftIso h₁ ω ≪≫ χ⟩⟩
  · rintro ⟨X, Y, cX, cY, h₁, a, a', h₂, hh₁, ha, ⟨β⟩, ⟨α⟩, hh₂, ⟨φ⟩⟩
    have hK := isInducedFunctor_postcomp cX (a' ≫ h₂)
    have ω : a ≫ a' ≫ h₂ ≅ h₂ := (Bicategory.associator a a' h₂).symm ≪≫
      Bicategory.whiskerRightIso α h₂ ≪≫ Bicategory.leftUnitor h₂
    have ha₂ := IsAssociator.of_iso ω (isAssociator_comp ha cGF.isBimoduleBalanced
      (isBimoduleBalanced _) (isInducedFunctor_id cGF.functor) hK)
    obtain ⟨iso, hR⟩ := (exists_isAssociatorIso_iff
      (FinBimodCat.Composite.leftUnit G).isBimoduleBalanced (isInducedFunctor_postcomp cFG ε)
      hh₂).1 ha₂.exists_isAssociatorIso
    obtain ⟨e, he⟩ := IsInducedFunctor.of_iso φ
      (IsInducedFunctor.congr (isBimoduleBalanced _) (Bicategory.leftUnitor (𝟙 G))
        (Bicategory.rightUnitor η) (IsInducedFunctor.comp hh₁ hK))
    exact ⟨_, _, _, isBimoduleZigzagRight hR he⟩

end Triangles

variable {k : Type w} [Field k] {A B : Canon.FiniteTensorCat.{w, w, w + 1} k}
  (M : Canon.FiniteBimoduleCat.{w, w, w + 1} k A.carrier B.carrier)

/-- **Adjunctions of bimodule categories.** A finite bimodule category `M` from `A` to `B` and one
from `B` to `A` have an adjunction exactly when they have an official one. -/
theorem nonempty_bimoduleAdjunction_iff
    (N : Canon.FiniteBimoduleCat.{w, w, w + 1} k B.carrier A.carrier) :
    Nonempty (Canon.BimoduleAdjunction M N) ↔
      Nonempty (FinBimodCat.Adjunction (official M) (official N)) := by
  constructor
  · rintro ⟨X⟩
    let cGF : FinBimodCat.Composite (official M) (official N) (official X.unitTarget) :=
      .ofOther X.unitBalanced X.unitBalanced_isRelativeTensor
    let cFG : FinBimodCat.Composite (official N) (official M) (official X.counitSource) :=
      .ofOther X.counitBalanced X.counitBalanced_isRelativeTensor
    let η : FinBimodCat.regular (.ofOther A) ⟶ official X.unitTarget :=
      FinBimodCat.ofOtherFunctor X.unit
    let ε : official X.counitSource ⟶ FinBimodCat.regular (.ofOther B) :=
      FinBimodCat.ofOtherFunctor X.counit
    exact ⟨{
      GF := official X.unitTarget
      FG := official X.counitSource
      compGF := cGF
      compFG := cFG
      unit := η
      counit := ε
      left_zigzag := (nonempty_bimoduleZigzagLeft_iff cGF cFG η ε X.unitBalanced_isRelativeTensor
        X.counitBalanced_isRelativeTensor).1 X.left_triangle
      right_zigzag := (nonempty_bimoduleZigzagRight_iff cGF cFG η ε X.unitBalanced_isRelativeTensor
        X.counitBalanced_isRelativeTensor).1 X.right_triangle }⟩
  · rintro ⟨X⟩
    exact ⟨{
      unitTarget := X.GF.toOther
      counitSource := X.FG.toOther
      unitBalanced := X.compGF.toOther
      unitBalanced_isRelativeTensor := X.compGF.isRelativeTensor_toOther
      counitBalanced := X.compFG.toOther
      counitBalanced_isRelativeTensor := X.compFG.isRelativeTensor_toOther
      unit := toOtherFunctor X.unit
      counit := toOtherFunctor X.counit
      left_triangle := (nonempty_bimoduleZigzagLeft_iff _ _ _ _ _ _).2 X.left_zigzag
      right_triangle := (nonempty_bimoduleZigzagRight_iff _ _ _ _ _ _).2 X.right_zigzag }⟩

/-- **Chains of adjunctions of bimodule categories.** A finite bimodule category is part of a chain
of adjunctions that is infinite in both directions exactly when it is part of an official one. -/
theorem hasAdjointChain_iff :
    M.HasAdjointChain ↔ Nonempty (FinBimodCat.AdjunctionChain (official M)) := by
  constructor
  · rintro ⟨R, L, rfl, h⟩
    exact ⟨{
      forward := fun i => official (R i)
      backward := fun i => official (L i)
      forward_zero := rfl
      adjunction := fun i => ((nonempty_bimoduleAdjunction_iff _ _).1 (h i).1).some
      adjunction' := fun i => ((nonempty_bimoduleAdjunction_iff _ _).1 (h i).2).some }⟩
  · rintro ⟨c⟩
    refine ⟨fun i => (c.forward i).toOther, fun i => (c.backward i).toOther, ?_, fun i =>
      ⟨(nonempty_bimoduleAdjunction_iff _ _).2 ⟨c.adjunction i⟩,
        (nonempty_bimoduleAdjunction_iff _ _).2 ⟨c.adjunction' i⟩⟩⟩
    exact congrArg FinBimodCat.toOther c.forward_zero

end Published2.Links.TensorMorita
