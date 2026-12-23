/-
Endomorphism comparisons carried across whiskering with a universal arrow.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.WhiskerScalars
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.TransposeMultiples
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.EndExists
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPullback
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPush
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingFunctor

/-!
# Endomorphisms of a universal arrow, with composition

Whiskering with a universal arrow `a` is a map of composition structures, so comparisons that
exhibit a monoidal category as the endomorphisms of the identity of the second part under
composition exhibit it as the endomorphisms of `a` under composition.

* `FurtherTheory.exists_endComparisons_transfer`: comparisons pushed along an equivalence.
* `FurtherTheory.isUniversalArrow_of_iso`: universality depends on the class of the arrow.
* `FurtherTheory.exists_endComparisons_whisker`: the comparisons at a universal arrow.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open HigherFusion.LevelTheory HigherFusion.PairingSpan
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace FurtherTheory

/-- Comparisons with composition move along a span whose two legs are equivalences on
endomorphisms. -/
theorem exists_endComparisons_transfer {P Q Y : NUpleSimplicialSpace.{0} 2}
    (hP : IsCompleteNFoldSegal P) (hY : IsCompleteNFoldSegal Y) (g₀ : P ⟶ Q) (g : P ⟶ Y)
    {j : P.Obj} {q : Q.Obj} {y : Y.Obj} (h₀ : objMap g₀ j = q) (h : objMap g j = y)
    [(hoCat.map (homSpaceMapOfEq g₀ h₀ h₀)).IsEquivalence]
    [(hoCat.map (homSpaceMapOfEq g h h)).IsEquivalence]
    {B : Type w} [Category.{v} B] [MonoidalCategory B] (c₀ : EndComparisons Q q B) :
    ∃ d : EndComparisons Y y B,
      Nonempty (hoCat.map (homSpaceMapOfEq g h h) ⋙ d.realize ≅
        hoCat.map (homSpaceMapOfEq g₀ h₀ h₀) ⋙ c₀.realize) := by
  let c := c₀.pullback g₀ h₀
  obtain ⟨B₁, _, _, ⟨d₁⟩⟩ := exists_endComparisons y hY
  let d₀ := d₁.pullback g h
  have : d₀.toReading.realize.IsEquivalence := d₀.isEquivalence
  have : c.toReading.realize.IsEquivalence := c.isEquivalence
  let H := EndReading.functor d₀.toReading c.toReading
  let _ : H.Monoidal := EndReading.functorMonoidal d₀.toReading c.toReading (isSegalChains j hP)
  have : H.IsEquivalence :=
    inferInstanceAs (d₀.toReading.realize.inv ⋙ c.toReading.realize).IsEquivalence
  refine ⟨d₁.push H, ⟨?_⟩⟩
  change _ ≅ c.realize
  exact (Functor.associator _ _ _).symm ≪≫
    EndReading.functorIso d₀.toReading c.toReading

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  {T : (D.obj (2 : ℕ)).Obj} {O : (D.obj (0 : ℕ)).Obj}

include hD

/-- Universality depends only on the component of the arrow. -/
theorem isUniversalArrow_of_iso {a a' : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj}
    (i : hoCat.mk a ≅ hoCat.mk a') (hf : IsUniversalArrow (baseTheory D) (baseHom T O a)) :
    IsUniversalArrow (baseTheory D) (baseHom T O a') := by
  have hX := isCompleteNFoldSegal_homSpace (hD.2 (1 : ℕ)) (foldObj T) (unitObj O)
  have hB := (isSymmetricMonoidalComplete_baseTheory D hD).2 (1 : ℕ)
  have e : SSet.π₀.mk (baseArrow (D.obj (1 : ℕ)) a') = SSet.π₀.mk (baseArrow (D.obj (1 : ℕ)) a) :=
    Bridge.π₀_mk_app_eq (baseArrowMap (D.obj (1 : ℕ)) (foldObj T) (unitObj O))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1
        (isEquivalentObj_of_hoCat_iso hX i.symm))
  have e' : hoCat.homMk (baseArrow (D.obj (1 : ℕ)) a') =
      hoCat.homMk (baseArrow (D.obj (1 : ℕ)) a) :=
    hoCat.homMk_eq_of_isEquivalentObj ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hB _ _) _ _).2 e)
  have h : baseHom T O a' = baseHom T O a := by
    unfold baseHom
    rw [e']
  exact h ▸ hf

set_option maxHeartbeats 400000 in
-- elaboration unfolds the levels of the mapping objects
/-- **Composition at the second part is composition at a universal arrow**: comparisons of the
endomorphisms of the identity of the second part with `B` give comparisons of the endomorphisms of
`a` with `B` that agree with them along whiskering, and keep products with endomorphisms of the
unit where those do. -/
theorem exists_endComparisons_whisker
    (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
    (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as)
    {B : Type w} [Category.{v} B] [MonoidalCategory B]
    (c : EndComparisons ((D.obj (1 : ℕ)).homSpace (secondPart T) (secondPart T))
      ((D.obj (1 : ℕ)).idHom (secondPart T)) B) :
    ∃ (j : (whiskerApex a).Obj)
      (h : objMap (whiskerTarget a) j = (D.obj (1 : ℕ)).idHom (secondPart T))
      (hk : objMap (whiskerComposite a) j = a)
      (d : EndComparisons ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)) a B),
      Nonempty (hoCat.map (homSpaceMapOfEq (whiskerComposite a) hk hk) ⋙ d.realize ≅
        hoCat.map (homSpaceMapOfEq (whiskerTarget a) h h) ⋙ c.realize) ∧
      ∃ W : hoCat (((D.obj (1 : ℕ)).homSpace (secondPart T) (secondPart T)).homSpace
            ((D.obj (1 : ℕ)).idHom (secondPart T)) ((D.obj (1 : ℕ)).idHom (secondPart T))) ⥤
          hoCat (((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).homSpace a a),
        W.IsEquivalence ∧ Nonempty (W ⋙ d.realize ≅ c.realize) ∧
          ∀ {b : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} (φ : b ⟶ b) {g g'}
            (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (W.map η) (W.map θ) := by
  obtain ⟨j, h, hk⟩ := exists_whiskerBase a hD
  have := isEquivalence_baseTarget a hD h h
  have := isEquivalence_baseComposite a hD hf hd hk hk
  obtain ⟨d, ⟨i⟩⟩ := exists_endComparisons_transfer (isCompleteNFoldSegal_whiskerApex a hD)
    (isCompleteNFoldSegal_homSpace (hD.2 (1 : ℕ)) _ _) (whiskerTarget a) (whiskerComposite a) h hk c
  let e := (hoCat.map (homSpaceMapOfEq (whiskerTarget a) h h)).asEquivalence
  let F := hoCat.map (homSpaceMapOfEq (whiskerComposite a) hk hk)
  have hW : (e.inverse ⋙ F).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ e.inverse F e.isEquivalence_inverse this
  let i₁ : (e.inverse ⋙ F) ⋙ d.realize ≅ c.realize :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse i ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso c.realize ≪≫
      Functor.leftUnitor _
  refine ⟨j, h, hk, d, ⟨i⟩, e.inverse ⋙ F, hW, ⟨i₁⟩, fun {b} φ {g g'} η θ H => ?_⟩
  have h₁ := H.comp hD (e.counit.app g) (e.counitInv.app g')
  rw [← e.fun_inv_map, ← e.fun_inv_map] at h₁
  exact isUnitMultiple_toComposite hD
    (p₀ := homSpaceMap (D.map (SegalGamma.segalMorphism 2 0)) T T)
    (p₁ := homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) T T)
    (pf := homSpaceMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T)
    (d₂ := (D.obj (1 : ℕ)).compFirst (foldObj T) (foldObj T) (unitObj O))
    (d₀ := (D.obj (1 : ℕ)).compSecond (foldObj T) (foldObj T) (unitObj O))
    (d₁ := (D.obj (1 : ℕ)).compComposite (foldObj T) (foldObj T) (unitObj O))
    (a₀ := (D.obj (1 : ℕ)).idHom (firstPart T)) (e₀ := a) (w := j) (w' := j)
    (fun v v' e₀ e₁ => isUnitMultiple_homSpaceMap_fold hD v v' e₀ e₁)
    (fun {r s _ _} v v' e₀ e₁ => by
      have k := (isUnitMultiple_horizontal (W := r) (W' := s) hD rfl rfl rfl rfl rfl rfl v v' φ).1
      simp only [homSpaceMapOfEq_rfl] at k
      exact k e₀ e₁) h h hk hk h₁

end FurtherTheory

end
