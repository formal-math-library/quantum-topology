import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.LoopTransport
import Canon.Lemmas.FurtherTheory.FusionLoops.ModelLoops
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.MultiplesTransport

/-!
# Linear models of double loops in the fully dualizable part

* `exists_linear_loopComparisons`: Between equivalent objects comparisons of double loops are
  carried over, linearity for any classes of endomorphisms of the unit included.
* `exists_linear_loopComparisons_incl`, `exists_linear_loopComparisons_part`: Linear comparisons of
  the double loops at a fusion category among finite tensor categories are carried to its image in
  the part, so to an object of the part over every value of the fusion category.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion
open _root_.HigherFusion.FusEmbedding

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord _root_.TensorCat TensorCat

noncomputable section

namespace HigherFusion

/-- A functor isomorphic to a linear one after a functor that carries related morphisms to related
ones is linear. -/
theorem IsLinearFor.of_iso_comp {A A' : Type*} [Category A] [Category A'] {B : Type w}
    [Category.{v} B] [Preadditive B] [Linear ℂ B]
    {R : ℂ → ∀ {g h : A}, (g ⟶ h) → (g ⟶ h) → Prop}
    {R' : ℂ → ∀ {g h : A'}, (g ⟶ h) → (g ⟶ h) → Prop} {F : A' ⥤ A} {G : A ⥤ B} {G' : A' ⥤ B}
    (hG : IsLinearFor R G) (i : G' ≅ F ⋙ G)
    (hF : ∀ z {g h : A'} (η θ : g ⟶ h), R' z η θ → R z (F.map η) (F.map θ)) :
    IsLinearFor R' G' := by
  intro z g h η θ H
  rw [← NatIso.naturality_1 i.symm θ, ← NatIso.naturality_1 i.symm η]
  simp only [Functor.comp_map]
  rw [hG z _ _ (hF z η θ H), Linear.smul_comp, Linear.comp_smul]

/-- Along a path of objects the multiples between double loops at its ends correspond. -/
theorem IsUnitMultiple.loopEnds {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) {γ : ((pathGamma C).obj (1 : ℕ)).Obj}
    {y x : (C.obj (1 : ℕ)).Obj} (h₀ : objMap ((pathGamma.ev C 0).app (1 : ℕ)) γ = y)
    (h₁ : objMap ((pathGamma.ev C 1).app (1 : ℕ)) γ = x)
    (e₀ : objMap (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) h₀ h₀)
      (((pathGamma C).obj (1 : ℕ)).idHom γ) = (C.obj (1 : ℕ)).idHom y)
    (e₁ : objMap (homSpaceMapOfEq ((pathGamma.ev C 1).app (1 : ℕ)) h₁ h₁)
      (((pathGamma C).obj (1 : ℕ)).idHom γ) = (C.obj (1 : ℕ)).idHom x)
    [(hoCat.map
      (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) h₀ h₀ e₀ e₀)).IsEquivalence]
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {p q : hoCat (((C.obj (1 : ℕ)).homSpace y y).homSpace ((C.obj (1 : ℕ)).idHom y)
      ((C.obj (1 : ℕ)).idHom y))} {η θ : p ⟶ q} (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ
      ((hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 1).app (1 : ℕ)) h₁ h₁ e₁ e₁)).map
        ((hoCat.map
          (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) h₀ h₀ e₀ e₀)).inv.map η))
      ((hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 1).app (1 : ℕ)) h₁ h₁ e₁ e₁)).map
        ((hoCat.map
          (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) h₀ h₀ e₀ e₀)).inv.map θ)) :=
  H.pathEnds hC h₀ h₀ e₀ e₀ h₁ h₁ e₁ e₁

/-- On double loops the map of 2-morphisms is the map of loops. -/
theorem twoHomMap_idHom_eq_loopMap {X X' : NUpleSimplicialSpace.{0} 3} (g : X ⟶ X') {x : X.Obj}
    {x' : X'.Obj} (h : objMap g x = x')
    (e : objMap (homSpaceMapOfEq g h h) (X.idHom x) = X'.idHom x') :
    HigherFusion.twoHomMap g h h e e = loopMap g h :=
  rfl

/-- Along a path of objects multiples by members of a class of endomorphisms of the unit
correspond. -/
theorem IsMultipleBy.loopEnds {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) {γ : ((pathGamma A).obj (1 : ℕ)).Obj}
    {y x : (A.obj (1 : ℕ)).Obj} (h₀ : objMap ((pathGamma.ev A 0).app (1 : ℕ)) γ = y)
    (h₁ : objMap ((pathGamma.ev A 1).app (1 : ℕ)) γ = x)
    [(hoCat.map (loopMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀)).IsEquivalence]
    (S : ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)
    {p q : hoCat (((A.obj (1 : ℕ)).homSpace y y).homSpace ((A.obj (1 : ℕ)).idHom y)
      ((A.obj (1 : ℕ)).idHom y))} {η θ : p ⟶ q} (H : IsMultipleBy S η θ) :
    IsMultipleBy S
      ((hoCat.map (loopMap ((pathGamma.ev A 1).app (1 : ℕ)) h₁)).map
        ((hoCat.map (loopMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀)).inv.map η))
      ((hoCat.map (loopMap ((pathGamma.ev A 1).app (1 : ℕ)) h₁)).map
        ((hoCat.map (loopMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀)).inv.map θ)) := by
  obtain ⟨a, φ, hφ, hm⟩ := H
  have e₀ := objMap_homSpaceMapOfEq_idHom ((pathGamma.ev A 0).app (1 : ℕ)) h₀
  have e₁ := objMap_homSpaceMapOfEq_idHom ((pathGamma.ev A 1).app (1 : ℕ)) h₁
  refine ⟨a, φ, hφ, ?_⟩
  have h₂ : (hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀ h₀ e₀
      e₀)).IsEquivalence := by
    rw [twoHomMap_idHom_eq_loopMap]; infer_instance
  have H := @IsUnitMultiple.loopEnds A hA γ y x h₀ h₁ e₀ e₁ h₂ a φ p q η θ hm
  simp only [twoHomMap_idHom_eq_loopMap] at H
  exact H

/-- The ends of paths of objects are equivalences on double loops. -/
theorem isEquivalence_loopMap_ev {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) (i : Fin 2) {γ : ((pathGamma A).obj (1 : ℕ)).Obj}
    {z : (A.obj (1 : ℕ)).Obj} (h : objMap ((pathGamma.ev A i).app (1 : ℕ)) γ = z) :
    (hoCat.map (loopMap ((pathGamma.ev A i).app (1 : ℕ)) h)).IsEquivalence :=
  isEquivalence_loopMap_of_isWeakEquivalence ((isSymmetricMonoidalComplete_pathGamma hA).2 (1 : ℕ))
    (hA.2 (1 : ℕ)) _ (fun M => isWeakEquivalence_pathSpace_ev ((A.obj (1 : ℕ)).obj M) i) h

variable {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Between equivalent objects comparisons of double loops are carried over, linearity for any
classes of endomorphisms of the unit included. -/
theorem exists_linear_loopComparisons {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A)
    (S : ℂ → ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)
    {x y : (A.obj (1 : ℕ)).Obj} (e : IsEquivalentObj (A.obj (1 : ℕ)) x y)
    (c : GridComparisons (A.obj (1 : ℕ)) x B)
    (hc : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) c.realize) :
    ∃ c' : GridComparisons (A.obj (1 : ℕ)) y B,
      IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) c'.realize := by
  obtain ⟨(γ : ((pathGamma A).obj (1 : ℕ)).Obj), h₀, h₁⟩ :=
    FusionFieldTheory.Core.exists_pathUple_obj (hA.2 (1 : ℕ)) (isEquivalentObj_symm e)
  have := isEquivalence_loopMap_ev hA 0 h₀
  have := isEquivalence_loopMap_ev hA 1 h₁
  obtain ⟨c', ⟨i⟩⟩ := exists_loopComparisons_map
    ((isSymmetricMonoidalComplete_pathGamma hA).2 (1 : ℕ)) (hA.2 (1 : ℕ))
    ((pathGamma.ev A 0).app (1 : ℕ)) h₀ (c.pullback ((pathGamma.ev A 1).app (1 : ℕ)) h₁)
  let F₀ := hoCat.map (loopMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀)
  let F₁ := hoCat.map (loopMap ((pathGamma.ev A 1).app (1 : ℕ)) h₁)
  let ζ : c'.realize ≅ (F₀.inv ⋙ F₁) ⋙ c.realize :=
    c'.realize.leftUnitor.symm ≪≫
      Functor.isoWhiskerRight F₀.asEquivalence.counitIso.symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F₀.inv i ≪≫
          (Functor.associator _ _ _).symm
  exact ⟨c', hc.of_iso_comp ζ fun z _ _ η θ H => IsMultipleBy.loopEnds hA h₀ h₁ (S z) H⟩

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Linear comparisons of the double loops at a fusion category among finite tensor categories are
carried to its image in the fully dualizable part. -/
theorem exists_linear_loopComparisons_incl {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (c : GridComparisons (E.tc.obj (1 : ℕ)) (E.pres.obj Φ) B)
    (hc : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) η θ) c.realize)
    {y : (E.model.obj (1 : ℕ)).Obj} (hy : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) (E.pres.obj Φ)) :
    ∃ c' : GridComparisons (E.part.obj (1 : ℕ)) (objMap (E.incl.app (1 : ℕ)) y) B,
      E.PreservesScalarMultiples c'.realize := by
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  obtain ⟨c₁, hc₁⟩ := exists_linear_loopComparisons E.pres.monoidal
    (fun z {_} φ => IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z))
    (isEquivalentObj_symm hy) c hc
  have := E.isEquivalence_loopMap_toTC y
  have := E.isEquivalence_loopMap_incl y
  obtain ⟨c', ⟨j⟩⟩ := exists_loopComparisons_map (E.model_complete.2 _) (E.part_complete.2 _)
    (E.incl.app (1 : ℕ)) rfl (c₁.pullback τ rfl)
  dsimp only [GridComparisons.pullback, EndComparisons.pullback] at j
  have e := objMap_homSpaceMapOfEq_idHom (E.incl.app (1 : ℕ))
    (rfl : objMap (E.incl.app (1 : ℕ)) y = _)
  have e' := objMap_homSpaceMapOfEq_idHom τ (rfl : objMap τ y = _)
  have k : hoCat.map (HigherFusion.twoHomMap (E.incl.app (1 : ℕ)) rfl rfl e e) ⋙ c'.realize ≅
      hoCat.map (HigherFusion.twoHomMap τ rfl rfl e' e') ⋙ c₁.realize := by
    rw [twoHomMap_idHom_eq_loopMap, twoHomMap_idHom_eq_loopMap]
    exact j
  exact ⟨c', E.preservesScalarMultiples_of_model
    (f := (E.model.obj (1 : ℕ)).idHom y) (f' := (E.model.obj (1 : ℕ)).idHom y)
    rfl rfl e e rfl rfl e' e' c'.realize c₁.realize hc₁ k⟩

/-- Linear comparisons of the double loops at a fusion category among finite tensor categories are
carried to an object of the part over every value of the fusion category. -/
theorem exists_linear_loopComparisons_part {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (c : GridComparisons (E.tc.obj (1 : ℕ)) (E.pres.obj Φ) B)
    (hc : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) η θ) c.realize)
    {p : (C.obj (1 : ℕ)).Obj} (hp : E.IsObjValue Φ p) :
    ∃ x : (E.part.obj (1 : ℕ)).Obj,
      IsEquivalentObj (C.obj (1 : ℕ)) (objMap (E.partι.app (1 : ℕ)) x) p ∧
        ∃ c' : GridComparisons (E.part.obj (1 : ℕ)) x B, E.PreservesScalarMultiples c'.realize :=
  have ⟨_, hy, hy'⟩ := hp
  ⟨_, hy', E.exists_linear_loopComparisons_incl c hc hy⟩

end FusEmbedding

end HigherFusion

end

end FurtherTheory.FusionLoops
