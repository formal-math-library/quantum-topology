import Canon.Lemmas.ClassicalLanglands.Curve.FieldChange
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.AbelJacobi
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Degree
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Equivalence
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Tensor
import Canon.Lemmas.LanglandsStatement.RankOne.FieldChange.PieceFunctions
import Canon.Lemmas.LanglandsStatement.RankOne.FieldChange.Proofs.LineClasses
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Assembly
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.BundleLines
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.InverseMorphisms

/-!
# Quotients of Poincaré bundles over every field of characteristic zero

Quotients of Poincaré bundles on `Pic × Pic` are trivial over an algebraically closed field of
characteristic zero.  For a geometrically connected curve this holds over every field of
characteristic zero: the quotient is the class of a line, which is trivial over an algebraic
closure, and functions on pairs of line bundles of given degrees are constants there.

## Main results

* `LanglandsSpectral.RankOne.IsPoincareQuotient.eq_one_picard_of_field`.
* `LanglandsSpectral.RankOne.sheafClass_eq_of_laws_of_injective`: **the Poincaré bundle is unique**.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.1.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsSpectral.RankOne

open ClassicalLanglands ClassicalPrestack DerivedGeometry.Prestack LanglandsStatement
open LanglandsStatement.StackLine
open LanglandsStatement.RankOne (degreePiece)
open SatakeTheory.MainEquivalence (prodSecondMap)

attribute [local instance] DivisionRing.toRatAlgebra

section Closed

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom] (K : Type u) [Field K]
  [Algebra k K]

variable (X) in
/-- The curve over a larger field. -/
theorem isSmoothProjectiveCurve_fieldChange : IsSmoothProjectiveCurve (fieldChange K X).hom :=
  inferInstanceAs (IsSmoothProjectiveCurve ((Over.pullback _).obj X).hom)

variable (X) in
/-- Functions on pairs of line bundles of given degrees, over algebras over an algebraically closed
field, are constants. -/
theorem hasConstantFunctions_restrictField_picardPieces [IsAlgClosed K] (d e : ℤ) :
    (((degreePiece X d).prod (degreePiece X e)).restrictField K).HasConstantFunctions :=
  have := isSmoothProjectiveCurve_fieldChange X K
  hasConstantFunctions_restrictField_degreePieces
    (isPointEquivalence_picardFieldChange K X).reachesPoints
    (fun _ _ => hasFibreDegree_pullback_productFieldChange_iff.symm) d e

variable [CharZero K] [IsAlgClosed K] {Z : Prestack K} {j : (linePrestack K).toPrestack ⟶ Z}
  {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- A line on the square of the Picard stack that is trivial along the diagonal and multiplicative
has a trivial class over algebras over an algebraically closed field. -/
theorem bundleClass_restrictField_eq_one (hj : IsUniversalMapTo IsDerivedStack j.hom)
    (hL : IsLineBundle Z L) (M : StackLine (picardSquare X))
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : IsDiagonalMap a)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : IsTensorMap m)
    (h₁ : Nonempty ((M.pullback (prodSecondMap (picardPrestack X) a)).Iso (trivial _)))
    (h₂ : Nonempty ((M.pullback (prodSecondMap (picardPrestack X) m)).Iso
      ((M.pullback (prodSecondMap (picardPrestack X) (picardSquareFst X))).tensor
        (M.pullback (prodSecondMap (picardPrestack X) (picardSquareSnd X)))))) :
    bundleClass j L (M.restrictField K) = 1 := by
  obtain ⟨hE, hp⟩ := isPointEquivalence_picardFieldChange K X
  have : (picardFieldChange K X).toFunctor.Full := ⟨fun {_ _} => (hE _ _).2⟩
  have : (picardFieldChange K X).toFunctor.Faithful := ⟨fun {_ _ _ _} h => (hE _ _).1 h⟩
  obtain ⟨E', -, -, e⟩ := SatakeTheory.exists_inverse hp
  obtain ⟨a', ha', ea⟩ := exists_isDiagonalMap_fieldChange K ha
  obtain ⟨m', hm'⟩ := exists_isTensorMap (fieldChange K X)
  have hq : IsPoincareQuotient (X := fieldChange K X) (pullbackClass
      (toPrestackMap (picardSquareFieldChange K X)) (bundleClass j L (M.restrictField K))) :=
    ⟨exists_isLineBundle_pullbackClass hL _ _,
      ⟨a', ha', pullbackClass_restrictPair_eq_one hj hL ea h₁⟩,
        m', hm', pullbackClass_restrictPair_eq_mul hj hL (hm.nonempty_fieldChange K hm') h₂ rfl⟩
  have := isSmoothProjectiveCurve_fieldChange X K
  exact eq_one_of_restrictPair e e hq.eq_one_picard

end Closed

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom]

/-- **Quotients of Poincaré bundles on `Pic × Pic` are trivial** over every field of characteristic
zero, for a geometrically connected curve. -/
theorem IsPoincareQuotient.eq_one_picard_of_field
    {c : SheafClasses ((picardPrestack X).prod (picardPrestack X)).toPrestack}
    (hc : IsPoincareQuotient c) : c = 1 := by
  obtain ⟨⟨N, hN, rfl⟩, ⟨a, ha, h₁⟩, m, hm, h₂⟩ := hc
  obtain ⟨Z, η, hη, L, hL⟩ := LanglandsStatement.exists_classifyingStack_generatingLineBundle k
  obtain ⟨i, hi, -⟩ := exists_linesMap hη
  obtain ⟨M, hM⟩ := exists_bundleClass_eq hη hi hL hN
  obtain ⟨Z', η', hη', L', hL'⟩ :=
    LanglandsStatement.exists_classifyingStack_generatingLineBundle (AlgebraicClosure k)
  obtain ⟨j, hj, -⟩ := exists_linesMap hη'
  rw [← hM] at h₁ h₂ ⊢
  exact bundleClass_eq_one_of_parts hi hL.1 hj hL'
    (fun S _ h => eq_one_of_degreePieces_prod S h)
    (hasConstantFunctions_restrictField_picardPieces X (AlgebraicClosure k))
    (bundleClass_restrictField_eq_one (AlgebraicClosure k) hj hL'.1 M ha hm
      (nonempty_iso_trivial_of_pullbackClass_eq_one hi hL _ h₁)
      (nonempty_iso_tensor_of_pullbackClass_eq_mul hi hL h₂))

/-- **The Poincaré bundle is unique** over every field of characteristic zero: if `β : Pic ⟶ B`
detects classes of sheaves on `B × Pic`, then one line bundle there is multiplicative for tensor
products and has a given inverse image along the map of the diagonal. -/
theorem sheafClass_eq_of_laws_of_injective {B : Prestack k} {β : (picardPrestack X).toPrestack ⟶ B}
    (hβ : Function.Injective (pullbackClass (toPrestackPairs β (picardPrestack X))))
    {M N : (QCoh (Prestack.prod B (picardPrestack X).toPrestack) : SSet.{u + 1}) _⦋0⦌}
    (hM : IsLineBundle _ M) (hN : IsLineBundle _ N)
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : IsDiagonalMap a)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : IsTensorMap m)
    (h : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap a)) (sheafClass M) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap a)) (sheafClass N))
    (h₁ : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap m)) (sheafClass M) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareFst X))) (sheafClass M) *
        pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareSnd X)))
          (sheafClass M))
    (h₂ : pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap m)) (sheafClass N) =
      pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareFst X))) (sheafClass N) *
        pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap (picardSquareSnd X)))
          (sheafClass N)) :
    sheafClass M = sheafClass N := by
  obtain ⟨L, -, hL, hq⟩ := exists_isPoincareQuotient hM hN ha hm h h₁ h₂
  have e : sheafClass L = 1 := hβ ((hq _ β).eq_one_picard_of_field.trans (map_one _).symm)
  rw [← hL, e, _root_.one_mul]

end LanglandsSpectral.RankOne
