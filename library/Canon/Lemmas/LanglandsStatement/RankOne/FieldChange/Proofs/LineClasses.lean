import Canon.Lemmas.LanglandsStatement.RankOne.FieldChange.PairMaps
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.PicardUnique
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.LineClasses
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.LinesTensor
import Canon.Lemmas.LanglandsStatement.StackLine.FieldDescent

/-!
# Classes of lines over an extension of the field

A field `K` over `k` gives each line on a prestack on `k`-algebras one on the restriction of the
prestack to `K`-algebras.  Its class is trivial, or a product of two, along the morphisms where that
of the first line is so.  Conversely a line with trivial class over `K` is trivial if functions over
`K`-algebras are constants on parts of the prestack that detect trivial classes.

## Main results

* `LanglandsStatement.StackLine.pullbackClass_restrictPair_eq_one` and
  `LanglandsStatement.StackLine.pullbackClass_restrictPair_eq_mul`: classes over `K`.
* `LanglandsStatement.StackLine.bundleClass_eq_one_of_parts`: descent to `k`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat

namespace LanglandsStatement.StackLine

open ClassicalPrestack DerivedGeometry.Prestack LanglandsSpectral.RankOne
open SatakeTheory.MainEquivalence (prodSecondMap)

attribute [local instance] DivisionRing.toRatAlgebra

section Classes

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k} {V W : ClassicalPrestack k}
  {j : (linePrestack k).toPrestack ⟶ Z} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- The class of a tensor product of lines. -/
theorem bundleClass_tensor (hj : IsUniversalMapTo IsDerivedStack j.hom) (hL : IsLineBundle Z L)
    (M N : StackLine V) : bundleClass j L (M.tensor N) = bundleClass j L M * bundleClass j L N :=
  pullbackClass_classify_tensor hj M N hL

/-- Inverse images of the class of a line are classes of line bundles. -/
theorem exists_isLineBundle_pullbackClass (hL : IsLineBundle Z L) (M : StackLine V)
    {Y : Prestack k} (f : Y ⟶ V.toPrestack) :
    ∃ N, IsLineBundle Y N ∧ sheafClass N = pullbackClass f (bundleClass j L M) :=
  ⟨_, hL.pullback (f ≫ M.classify j), by
    rw [bundleClass, pullbackClass_pullbackClass, pullbackClass_sheafClass]⟩

/-- The class of the trivial line is one. -/
theorem bundleClass_trivial (hj : IsUniversalMapTo IsDerivedStack j.hom) (hL : IsLineBundle Z L) :
    bundleClass j L (trivial V) = 1 := by
  have h := (bundleClass_tensor hj hL (trivial V) (trivial V)).symm.trans
    (bundleClass_congr (j := j) (L := L) (tensorTrivialIso (trivial V)))
  have hu : IsUnit (bundleClass j L (trivial V)) := by
    rw [bundleClass, pullbackClass_sheafClass]
    obtain ⟨-, N, -, e⟩ := isLineBundle_iff_sheafClass.1 (hL.pullback ((trivial V).classify j))
    exact .of_mul_eq_one _ e
  exact hu.mul_eq_left.1 h

/-- A line whose class is trivial along a morphism is trivial along it. -/
theorem nonempty_iso_trivial_of_pullbackClass_eq_one (hj : IsUniversalMapTo IsDerivedStack j.hom)
    (hL : IsGeneratingLineBundle Z L) (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    {M : StackLine W} (h : pullbackClass (toPrestackMap F) (bundleClass j L M) = 1) :
    Nonempty ((M.pullback F).Iso (trivial _)) :=
  nonempty_iso_of_bundleClass_eq hj hL (by
    rw [bundleClass_pullback, h, bundleClass_trivial hj hL.1])

/-- A line whose class along a morphism is the product of those along two others is a tensor product
of inverse images. -/
theorem nonempty_iso_tensor_of_pullbackClass_eq_mul (hj : IsUniversalMapTo IsDerivedStack j.hom)
    (hL : IsGeneratingLineBundle Z L) {F G H : V.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {M : StackLine W} (h : pullbackClass (toPrestackMap F) (bundleClass j L M) =
      pullbackClass (toPrestackMap G) (bundleClass j L M) *
        pullbackClass (toPrestackMap H) (bundleClass j L M)) :
    Nonempty ((M.pullback F).Iso ((M.pullback G).tensor (M.pullback H))) :=
  nonempty_iso_of_bundleClass_eq hj hL (by
    rw [bundleClass_tensor hj hL.1, bundleClass_pullback, bundleClass_pullback,
      bundleClass_pullback, h])

end Classes

variable {k : Type u} [Field k] {K : Type u} [Field K] [CharZero K] [Algebra k K] {Z : Prestack K}
  {j : (linePrestack K).toPrestack ⟶ Z} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

section Pairs

variable {P Q R : ClassicalPrestack k} {P' Q' R' : ClassicalPrestack K}
  {E : P'.toBasedCategory ⥤ᵇ (P.restrictField K).toBasedCategory}
  {S : Q'.toBasedCategory ⥤ᵇ (Q.restrictField K).toBasedCategory}
  {F : R'.toBasedCategory ⥤ᵇ (R.restrictField K).toBasedCategory}

/-- The class of an inverse image over `K`-algebras. -/
theorem bundleClass_restrictField_pullback (F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory)
    (M : StackLine Q) : bundleClass j L ((M.pullback F).restrictField K) =
      pullbackClass (toPrestackMap (restrictFieldMap K F)) (bundleClass j L (M.restrictField K)) :=
  (bundleClass_congr (restrictFieldPullback K F M)).trans (bundleClass_pullback _ _)

/-- The inverse image of the class of a line along a morphism of the second components. -/
theorem pullbackClass_prodSecondMap_restrictField {a : Q.toBasedCategory ⥤ᵇ R.toBasedCategory}
    {a' : Q'.toBasedCategory ⥤ᵇ R'.toBasedCategory}
    (ea : Nonempty (a'.comp F ⟶ S.comp (restrictFieldMap K a))) (M : StackLine (P.prod R)) :
    pullbackClass (toPrestackMap (prodSecondMap P' a')) (pullbackClass (toPrestackMap (restrictPair
        ((fiberProductFst P'.toFinal R'.toFinal).comp E)
          ((fiberProductSnd P'.toFinal R'.toFinal).comp F)))
            (bundleClass j L (M.restrictField K))) =
      pullbackClass (toPrestackMap (restrictPair ((fiberProductFst P'.toFinal Q'.toFinal).comp E)
        ((fiberProductSnd P'.toFinal Q'.toFinal).comp S)))
          (bundleClass j L ((M.pullback (prodSecondMap P a)).restrictField K)) := by
  rw [pullbackClass_pullbackClass, ← toPrestackMap_comp, bundleClass_restrictField_pullback,
    pullbackClass_pullbackClass, ← toPrestackMap_comp]
  exact DFunLike.congr_fun (pullbackClass_toPrestackMap_congr
    (nonempty_prodSecondMap_comp_hom (E := E) (F := F) ea)) _

/-- A line that is trivial along a morphism of the second components is so over `K`-algebras. -/
theorem pullbackClass_restrictPair_eq_one (hj : IsUniversalMapTo IsDerivedStack j.hom)
    (hL : IsLineBundle Z L) {a : Q.toBasedCategory ⥤ᵇ R.toBasedCategory}
    {a' : Q'.toBasedCategory ⥤ᵇ R'.toBasedCategory}
    (ea : Nonempty (a'.comp F ⟶ S.comp (restrictFieldMap K a))) {M : StackLine (P.prod R)}
    (h : Nonempty ((M.pullback (prodSecondMap P a)).Iso (trivial _))) :
    pullbackClass (toPrestackMap (prodSecondMap P' a')) (pullbackClass (toPrestackMap
      (restrictPair ((fiberProductFst P'.toFinal R'.toFinal).comp E)
        ((fiberProductSnd P'.toFinal R'.toFinal).comp F)))
          (bundleClass j L (M.restrictField K))) = 1 := by
  rw [pullbackClass_prodSecondMap_restrictField ea, bundleClass_congr (h.some.restrictField K),
    restrictField_trivial, bundleClass_trivial hj hL, map_one]

/-- A line that is multiplicative in the second component is so over `K`-algebras. -/
theorem pullbackClass_restrictPair_eq_mul (hj : IsUniversalMapTo IsDerivedStack j.hom)
    (hL : IsLineBundle Z L) {m : (R.prod R).toBasedCategory ⥤ᵇ R.toBasedCategory}
    {m' : (R'.prod R').toBasedCategory ⥤ᵇ R'.toBasedCategory}
    (em : Nonempty (m'.comp F ⟶ (restrictPair ((fiberProductFst R'.toFinal R'.toFinal).comp F)
      ((fiberProductSnd R'.toFinal R'.toFinal).comp F)).comp (restrictFieldMap K m)))
    {M : StackLine (P.prod R)} (h : Nonempty ((M.pullback (prodSecondMap P m)).Iso
      ((M.pullback (prodSecondMap P (fiberProductFst R.toFinal R.toFinal))).tensor
        (M.pullback (prodSecondMap P (fiberProductSnd R.toFinal R.toFinal))))))
    {c : SheafClasses (P'.prod R').toPrestack} (hc : c = pullbackClass
      (toPrestackMap (restrictPair ((fiberProductFst P'.toFinal R'.toFinal).comp E)
        ((fiberProductSnd P'.toFinal R'.toFinal).comp F))) (bundleClass j L (M.restrictField K))) :
    pullbackClass (toPrestackMap (prodSecondMap P' m')) c =
      pullbackClass (toPrestackMap (prodSecondMap P' (fiberProductFst R'.toFinal R'.toFinal))) c *
        pullbackClass (toPrestackMap (prodSecondMap P' (fiberProductSnd R'.toFinal R'.toFinal)))
          c := by
  subst hc
  rw [pullbackClass_prodSecondMap_restrictField em, bundleClass_congr (h.some.restrictField K),
    restrictField_tensor, bundleClass_tensor hj hL, map_mul,
    pullbackClass_prodSecondMap_restrictField ⟨eqToHom (restrictPair_comp_fst).symm⟩,
    pullbackClass_prodSecondMap_restrictField ⟨eqToHom (restrictPair_comp_snd).symm⟩]

/-- A class on pairs of points over `K`-algebras is one if it is so on the pairs of points of two
prestacks that give all points. -/
theorem eq_one_of_restrictPair {E' : (P.restrictField K).toBasedCategory ⥤ᵇ P'.toBasedCategory}
    {F' : (R.restrictField K).toBasedCategory ⥤ᵇ R'.toBasedCategory}
    (e : Nonempty (E'.comp E ⟶ BasedFunctor.id _)) (f : Nonempty (F'.comp F ⟶ BasedFunctor.id _))
    {c : SheafClasses ((P.prod R).restrictField K).toPrestack}
    (h : pullbackClass (toPrestackMap (restrictPair ((fiberProductFst P'.toFinal R'.toFinal).comp E)
      ((fiberProductSnd P'.toFinal R'.toFinal).comp F))) c = 1) : c = 1 := by
  have h' := congrArg (pullbackClass (toPrestackMap (prodLift
    ((restrictFieldMap K (fiberProductFst P.toFinal R.toFinal)).comp E')
      ((restrictFieldMap K (fiberProductSnd P.toFinal R.toFinal)).comp F')))) h
  rw [map_one, pullbackClass_pullbackClass, ← toPrestackMap_comp] at h'
  have key := DFunLike.congr_fun (pullbackClass_toPrestackMap_congr
    (nonempty_prodLift_comp_restrictPair_hom e f)) c
  have hid : pullbackClass (toPrestackMap (BasedFunctor.id
      ((P.prod R).restrictField K).toBasedCategory)) c = c := by
    obtain ⟨N, rfl⟩ := exists_sheafClass_eq c
    rw [show toPrestackMap (BasedFunctor.id ((P.prod R).restrictField K).toBasedCategory) = 𝟙 _ from
      toPrestackMap_id, pullbackClass_sheafClass, underlyingPullback_id]
    rfl
  exact hid.symm.trans (key.symm.trans h')

end Pairs

section Descent

variable [CharZero k] {Z₀ : Prestack k} {i : (linePrestack k).toPrestack ⟶ Z₀}
  {L₀ : (QCoh Z₀ : SSet.{u + 1}) _⦋0⦌}

/-- **A line with trivial class over `K`-algebras** is trivial on the prestacks where functions over
`K`-algebras are constants. -/
theorem pullbackClass_bundleClass_eq_one {P Q : ClassicalPrestack k}
    (hi : IsUniversalMapTo IsDerivedStack i.hom) (hL₀ : IsLineBundle Z₀ L₀)
    (hj : IsUniversalMapTo IsDerivedStack j.hom) (hL : IsGeneratingLineBundle Z L) {M : StackLine Q}
    (hM : bundleClass j L (M.restrictField K) = 1) (G : P.toBasedCategory ⥤ᵇ Q.toBasedCategory)
    (hP : (P.restrictField K).HasConstantFunctions) :
    pullbackClass (toPrestackMap G) (bundleClass i L₀ M) = 1 := by
  obtain ⟨e⟩ := nonempty_iso_of_bundleClass_eq hj hL (M := trivial (P.restrictField K))
    (N := (M.pullback G).restrictField K) (by
      rw [bundleClass_trivial hj hL.1, bundleClass_restrictField_pullback, hM, map_one])
  obtain ⟨e⟩ := nonempty_trivial_iso_of_restrictField e hP
  rw [← bundleClass_pullback, ← bundleClass_congr e, bundleClass_trivial hi hL₀]

/-- **Descent to `k`**: a line on the square of a prestack with a trivial class over `K`-algebras is
trivial if the prestack has parts that detect trivial classes and functions on pairs of parts are
constants over `K`-algebras. -/
theorem bundleClass_eq_one_of_parts (hi : IsUniversalMapTo IsDerivedStack i.hom)
    (hL₀ : IsLineBundle Z₀ L₀) (hj : IsUniversalMapTo IsDerivedStack j.hom)
    (hL : IsGeneratingLineBundle Z L) {T : ClassicalPrestack k} {ι : Type*}
    {W : ι → ClassicalPrestack k} {w : ∀ d, (W d).toBasedCategory ⥤ᵇ T.toBasedCategory}
    (hw : ∀ (S : ClassicalPrestack k) {c : SheafClasses (S.prod T).toPrestack},
      (∀ d, pullbackClass (toPrestackMap (prodSecondMap S (w d))) c = 1) → c = 1)
    (hW : ∀ d e, (((W d).prod (W e)).restrictField K).HasConstantFunctions)
    {M : StackLine (T.prod T)} (hM : bundleClass j L (M.restrictField K) = 1) :
    bundleClass i L₀ M = 1 := by
  refine eq_one_of_swapped (hw T) fun d => eq_one_of_swapped (hw (W d)) fun e => ?_
  rw [pairValue, pairValue, pullbackClass_pullbackClass, ← toPrestackMap_comp]
  exact pullbackClass_bundleClass_eq_one hi hL₀ hj hL hM _ (hW d e)

end Descent

end LanglandsStatement.StackLine
