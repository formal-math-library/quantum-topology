/-
The bimodule category of a tensor endofunctor is invertible exactly when the functor is an
equivalence.
-/
import Canon.CategoryTheory.Monoidal.Fusion.GroupAction
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.Class
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.Inner
import Canon.Lemmas.TensorCat.Functor

/-!
# The outer bimodule categories are those of tensor autoequivalences

* `FurtherTheory.OuterTwist.twisted_isInvertible_iff`: `M_F` is invertible exactly when `F` is an
  equivalence.
* `FurtherTheory.OuterTwist.outer_iff`: the objects of `Out(C)` are the `M_F` of the tensor
  autoequivalences `F`, up to equivalence.
-/

noncomputable section

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat BimoduleCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section General

variable {k : Type w} [Field k] {A D : FinTensorCat.{w, v, u} k}

/-- Monoidally isomorphic functors have equivalent bimodule categories. -/
theorem twisted_isEquivalent_of_iso {F G : D.carrier ⥤ A.carrier} [F.Monoidal] [G.Monoidal]
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) (i : F ≅ G)
    [NatTrans.IsMonoidal i.hom] : (twisted F hF).IsEquivalent (twisted G hG) := by
  obtain ⟨x, y, p, h₁, h₂, j, hj⟩ := (twisted_isEquivalent_iff G G hG hG).1
    ⟨𝟙 _, inferInstanceAs (𝟭 A.carrier).IsEquivalence⟩
  exact (twisted_isEquivalent_iff F G hF hG).2
    ⟨x, y, p, h₁, h₂, i ≪≫ j, inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ j.hom))⟩

/-- The isomorphisms `𝟙 ⊗ a ≅ a ⊗ 𝟙` form an intertwiner for the identity functor. -/
def unitIntertwiner (A : Type u) [Category.{v} A] [MonoidalCategory A] :
    Intertwiner (𝟭 A) (𝟙_ A) where
  iso a := λ_ a ≪≫ (ρ_ a).symm
  naturality {a b} f := by
    change 𝟙_ A ◁ f ≫ (λ_ b).hom ≫ (ρ_ b).inv = ((λ_ a).hom ≫ (ρ_ a).inv) ≫ f ▷ 𝟙_ A
    monoidal
  tensor a b := by
    change ((λ_ (a ⊗ b)).hom ≫ (ρ_ (a ⊗ b)).inv) ≫ 𝟙 (a ⊗ b) ▷ 𝟙_ A =
      (α_ (𝟙_ A) a b).inv ≫ ((λ_ a).hom ≫ (ρ_ a).inv) ▷ b ≫
        (α_ a (𝟙_ A) b).hom ≫ a ◁ ((λ_ b).hom ≫ (ρ_ b).inv) ≫ (α_ a b (𝟙_ A)).inv
    monoidal
  unit := by
    change ((λ_ (𝟙_ A)).hom ≫ (ρ_ (𝟙_ A)).inv) ≫ 𝟙 (𝟙_ A) ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom =
      (ρ_ (𝟙_ A)).hom
    monoidal

/-- The bimodule category of the identity functor is `A`. -/
theorem twisted_id_isEquivalent (h : IsRightExactLinear k (𝟭 A.carrier)) :
    (twisted (𝟭 A.carrier) h).IsEquivalent (FinBimodCat.regular A) := by
  have h' : (tensorRight (𝟙_ A.carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (rightUnitorNatIso A.carrier).symm
  exact ⟨Intertwiner.hom (M := FinBimodCat.regular A) h (unitIntertwiner A.carrier), h'⟩

/-- The product of `M_F` and `M_G` is `A` when `F ∘ G` is the identity. -/
theorem nonempty_composite_regular {F : D.carrier ⥤ A.carrier} [F.Monoidal]
    (hF : IsRightExactLinear k F) {G : A.carrier ⥤ D.carrier} [G.Monoidal]
    (hG : IsRightExactLinear k G) (i : G ⋙ F ≅ 𝟭 A.carrier) [NatTrans.IsMonoidal i.hom] :
    Nonempty (FinBimodCat.Composite (twisted F hF) (twisted G hG) (FinBimodCat.regular A)) := by
  have h : IsRightExactLinear k (𝟭 A.carrier) := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨Φ, hΦ⟩ := twisted_isEquivalent_of_iso (hG.comp hF) h i
  obtain ⟨Ψ, hΨ⟩ := twisted_id_isEquivalent h
  exact ⟨(twistedComposite F hF G hG).postcomp (Φ ≫ Ψ)
    (@Functor.isEquivalence_trans _ _ _ _ _ _ Φ.toFunctor Ψ.toFunctor hΦ hΨ)⟩

/-- The bimodule category of a tensor autoequivalence is invertible. -/
theorem isInvertible_twisted (e : A.carrier ≌ A.carrier) [e.functor.Monoidal]
    (h : IsRightExactLinear k e.functor) : (twisted e.functor h).IsInvertible := by
  let : e.inverse.Monoidal := e.inverseMonoidal
  have : e.IsMonoidal := isMonoidal_inverseMonoidal e
  have h' : IsRightExactLinear k e.inverse := IsRightExactLinear.inverse e h
  have h₁ : NatTrans.IsMonoidal e.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.counit)
  have h₂ : NatTrans.IsMonoidal e.unitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.unit)
  have h₃ : NatTrans.IsMonoidal e.unitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)
  exact ⟨twisted e.inverse h', nonempty_composite_regular h h' e.counitIso,
    nonempty_composite_regular h' h e.unitIso.symm⟩

/-- The bimodule category of a tensor endofunctor is `A` exactly when the functor is the conjugation
by an invertible object. -/
theorem twisted_isEquivalent_regular_iff {F : A.carrier ⥤ A.carrier} [F.Monoidal]
    (hF : IsRightExactLinear k F) : (twisted F hF).IsEquivalent (FinBimodCat.regular A) ↔
      ∃ (x y : A.carrier) (_ : ExactPairing x y) (_ : IsIso (η_ x y)) (_ : IsIso (ε_ x y))
        (i : F ≅ conjugation x y), NatTrans.IsMonoidal i.hom := by
  have h₁ : IsRightExactLinear k (𝟭 A.carrier) := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨Ψ, hΨ⟩ := twisted_id_isEquivalent h₁
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence Ψ hΨ
    have hJ : J.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' Ψ.toFunctor
      (FinBimodCat.toFunctorIso η₂).symm (FinBimodCat.toFunctorIso η₁)
    obtain ⟨x, y, p, h₁, h₂, i, hi⟩ := (twisted_isEquivalent_iff F (𝟭 A.carrier) hF h₁).1
      ⟨Φ ≫ J, @Functor.isEquivalence_trans _ _ _ _ _ _ Φ.toFunctor J.toFunctor hΦ hJ⟩
    exact ⟨x, y, p, h₁, h₂, i ≪≫ (conjugation x y).leftUnitor,
      inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ (conjugation x y).leftUnitor.hom))⟩
  · rintro ⟨x, y, p, h₂, h₃, i, hi⟩
    obtain ⟨Φ, hΦ⟩ := (twisted_isEquivalent_iff F (𝟭 A.carrier) hF h₁).2
      ⟨x, y, p, h₂, h₃, i ≪≫ (conjugation x y).leftUnitor.symm,
        inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ (conjugation x y).leftUnitor.inv))⟩
    exact ⟨Φ ≫ Ψ, @Functor.isEquivalence_trans _ _ _ _ _ _ Φ.toFunctor Ψ.toFunctor hΦ hΨ⟩

end General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- The bimodule category of a tensor endofunctor is invertible exactly when the functor is an
equivalence. -/
theorem twisted_isInvertible_iff (F : C.carrier ⥤ C.carrier) [F.Monoidal]
    (hF : IsRightExactLinear k F) : (twisted F hF).IsInvertible ↔ F.IsEquivalence := by
  constructor
  · rintro ⟨N, ⟨c⟩, ⟨c'⟩⟩
    have hM : IsModuleEquivalent k C.carrier (twisted F hF).carrier C.carrier :=
      (isModuleEquivalent_iff _).2 ⟨F, inferInstance, hF, 𝟙 _,
        inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
    obtain ⟨-, hN⟩ := (isFullSubgroup_outer C).inverse ⟨⟨N, ⟨c⟩, ⟨c'⟩⟩, hM⟩ c c'
    obtain ⟨H, _, hH, Ψ, hΨ⟩ := (isModuleEquivalent_iff N).1 hN
    have h₁ : (twisted (H ⋙ F) (hH.comp hF)).IsEquivalent (FinBimodCat.regular C) := by
      obtain ⟨K, -, hK⟩ := (twistedComposite F hF H hH).exists_isInduced_isEquivalence c (𝟙 _) Ψ
        (inferInstanceAs (𝟭 C.carrier).IsEquivalence) hΨ
      exact ⟨K, hK⟩
    have h₂ : (twisted (F ⋙ H) (hF.comp hH)).IsEquivalent (FinBimodCat.regular C) := by
      obtain ⟨K, -, hK⟩ := (twistedComposite H hH F hF).exists_isInduced_isEquivalence c' Ψ (𝟙 _)
        hΨ (inferInstanceAs (𝟭 C.carrier).IsEquivalence)
      exact ⟨K, hK⟩
    obtain ⟨x, y, _, _, _, i, -⟩ := (twisted_isEquivalent_regular_iff _).1 h₁
    obtain ⟨x', y', _, _, _, i', -⟩ := (twisted_isEquivalent_regular_iff _).1 h₂
    have e₁ : (H ⋙ F).IsEquivalence :=
      @Functor.isEquivalence_of_iso _ _ _ _ _ _ i.symm (isEquivalence_conjugation x y)
    have e₂ : (F ⋙ H).IsEquivalence :=
      @Functor.isEquivalence_of_iso _ _ _ _ _ _ i'.symm (isEquivalence_conjugation x' y')
    have : H.Faithful := Functor.Faithful.of_comp H F
    exact { faithful := Functor.Faithful.of_comp F H
            full := Functor.Full.of_comp_faithful F H
            essSurj := ⟨fun X => ⟨H.obj ((H ⋙ F).objPreimage X), ⟨(H ⋙ F).objObjPreimageIso X⟩⟩⟩ }
  · intro h
    let : F.asEquivalence.functor.Monoidal := ‹F.Monoidal›
    exact isInvertible_twisted F.asEquivalence hF

/-- A bimodule category equivalent to an invertible one is invertible. -/
theorem isInvertible_of_isEquivalent {M N : FinBimodCat k C C} (h : M.IsEquivalent N)
    (hM : M.IsInvertible) : N.IsInvertible := by
  obtain ⟨Ψ, hΨ⟩ := h
  exact EquivClassCat.exists_inverse_composite ((FinBimodCat.Composite.leftUnit M).postcomp Ψ hΨ)
    (FinBimodCat.isInvertible_regular C) hM

/-- A tensor autoequivalence is right exact. -/
theorem isRightExactLinear_aut (F : TensorAutoequivalence k C.carrier) :
    IsRightExactLinear k F.toFunctor :=
  ⟨F.additive, F.linear, inferInstance⟩

/-- The bimodule category `M_F` of a tensor autoequivalence `F`. -/
abbrev autTwisted (F : TensorAutoequivalence k C.carrier) : FinBimodCat k C C :=
  twisted F.toFunctor (isRightExactLinear_aut F)

/-- The bimodule category of a tensor autoequivalence is an object of `Out(C)`. -/
theorem autTwisted_mem (F : TensorAutoequivalence k C.carrier) : (autTwisted F).IsInvertible ∧
    IsModuleEquivalent k C.carrier (autTwisted F).carrier C.carrier :=
  ⟨(twisted_isInvertible_iff _ _).2 F.isEquivalence, (isModuleEquivalent_iff _).2
    ⟨F.toFunctor, F.monoidal, isRightExactLinear_aut F, 𝟙 _,
      inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩⟩

/-- The objects of `Out(C)` are the bimodule categories of the tensor autoequivalences, up to
equivalence. -/
theorem outer_iff (M : FinBimodCat k C C) :
    M.IsInvertible ∧ IsModuleEquivalent k C.carrier M.carrier C.carrier ↔
      ∃ F : TensorAutoequivalence k C.carrier, (autTwisted F).IsEquivalent M := by
  constructor
  · rintro ⟨hM, h⟩
    obtain ⟨F, _, hF, Ψ, hΨ⟩ := (isModuleEquivalent_iff M).1 h
    obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence Ψ hΨ
    have := (twisted_isInvertible_iff F hF).1 (isInvertible_of_isEquivalent ⟨J,
      Functor.IsEquivalence.mk' Ψ.toFunctor (FinBimodCat.toFunctorIso η₂).symm
        (FinBimodCat.toFunctorIso η₁)⟩ hM)
    exact ⟨⟨F, inferInstance, inferInstance, hF.1, hF.2.1⟩, Ψ, hΨ⟩
  · rintro ⟨F, h⟩
    exact ⟨isInvertible_of_isEquivalent h (autTwisted_mem F).1, (isModuleEquivalent_iff M).2
      ⟨F.toFunctor, F.monoidal, isRightExactLinear_aut F, h⟩⟩

end FurtherTheory.OuterTwist
