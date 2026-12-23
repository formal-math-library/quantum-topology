/-
Exchanges of circles that complement the action of a loop.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.CoefficientMap
import Canon.Lemmas.HeegaardFloer.Involutive.Levels
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.LoopImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.TopComplements
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionProducts

/-!
# Exchanges that complement the action of a loop

When the triangle map of a change of the upper circles complements the action of a loop on torsion
generators, it takes the highest class to its image under the loop.

## Main results

* `FurtherProofs.FloerNaturality.hasLoopImage_of_isComplement`.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs rightProduct)
open FurtherTheory.RibbonMaps (loopDiscs)
open HeegaardFloer.Involutive.LocalMap (isHomogeneous_levelMap)
open HeegaardFloer.InvolutiveCone (isHomogeneous_U)
open FurtherProofs.InvolutiveCobordism
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.FlavourLevels (restrictCoeff isSummable_of_finite)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {ι : Type*}
  [Fintype ι] {q : ι → D.Surface}

section Pair

variable (hk : D.k = 1) {M : D.Generator i j → ℤ}
  (hM : IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M)
include hk hM

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The discs between torsion generators lower the degree by one. -/
theorem isGradedBy_discs (hij : i ≠ j) (P : D.PathOn) :
    GradedTower.IsGradedBy (restrictCoeff (discs m P) (torsionGenerators D m i j)
      (torsionGenerators D m i j)) fun x => M x.1 :=
  isGradedBy_setCount (D := D.pair i j hij) hk m fun x y d hd =>
    (isTorsionDegree_iff (E := D.pair i j hij) hk m).1 hM x.1 y.1
      ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m x.1).2 x.2)
      ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m y.1).2 y.2) d hd

omit hk [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- So do the weighted discs. -/
theorem degree_eq_of_loopDiscs_ne_zero {P : D.PathOn} {x y : torsionGenerators D m i j} {n : ℤ}
    (h : loopDiscs (D.curve i) (D.curve j) (D.w m) q P x.1 y.1 n ≠ 0) :
    M x.1 - M y.1 = 1 - 2 * n := by
  obtain ⟨t, ht⟩ := exists_disc_of_loopDiscs_ne_zero h
  exact hM x.1 y.1 x.2 y.2 t.1.1 1 n t.1.2 ht

end Pair

/-- **An exchange that complements the action of a loop** takes the highest class to its image under
the loop. -/
theorem hasLoopImage_of_isComplement
    (H : IsProductSetting D m .minus .minus .minus (torsionGenerators D m i j)
      (torsionGenerators D m j l) (torsionGenerators D m i l))
    (hrel : HaveFamilyRelations H.one m i j l) (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e)
    {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {w : D.Generator i l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hP : Δ.IsRegularPath 3 i j hij (J i j)) (hQ : Δ.IsRegularPath 3 j l hjl (J j l))
    (hR : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t)
    (hθ : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) θ)
    (hw : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) (J i l) w)
    (h : IsComplement (lowerLevel (ZMod 2) (torsionGenerators D m i j) Flavour.minus.levels)
      (pathDifferential m .minus (torsionGenerators D m i j) (J i j))
      (lowerLevel (ZMod 2) (torsionGenerators D m i l) Flavour.minus.levels)
      (pathDifferential m .minus (torsionGenerators D m i l) (J i l))
      (loopMap m .minus (torsionGenerators D m i l) q (J i l))
      (levelMap (restrictCoeff (rightProduct m K θ) (torsionGenerators D m i j)
        (torsionGenerators D m i l)) Flavour.minus.levels)) :
    HasLoopImage Δ m hij hjl hil q := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨Ms, hMs⟩ := exists_isGradingFamily
  obtain ⟨g, hg⟩ := exists_hasTorsionDegree hMs H.one hjl hθ
  obtain ⟨-, M, e, hM, hu⟩ := exists_isTopCycle_torsionPart hij ht
  obtain ⟨-, M', e', hM', hu'⟩ := exists_isTopCycle_torsionPart hil hw
  obtain ⟨M₁, hM₁, hMM⟩ := exists_isTorsionDegree (isMoveDegree_modelDegree hMs) H.one hij hil ht.1
    hw.1 hM (F := fun x v n => restrictCoeff (rightProduct m K θ) (torsionGenerators D m i j)
      (torsionGenerators D m i l) x v n ≠ 0) (κ := g - (D.d : ℚ) / 2) fun x v n hn => by
    have := modelDegree_of_rightProduct_ne_zero H.one m hij hjl hil hMs hrel hg
      ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) H.one m x.1).2 x.2)
      ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i l hil) H.one m v.1).2 v.2) hn
    linarith
  obtain ⟨k, hk⟩ := exists_eq_add_of_isTorsionDegree hw hM' hM₁
  refine ⟨J i j, J i l, t, w, _, hP, hR, ht, hw, isUpperMap_rightProduct hij hjl hK hθ hQ, ?_⟩
  have hG := isGradedBy_discs H.one hM hij (J i j)
  have hG' := isGradedBy_discs H.one hM' hil (J i l)
  refine h.sub_mem_range_of_isTopCycle (M := fun x => M x.1) (M' := fun x => M' x.1) (k := -k)
    (isHomogeneous_U _) ?_ (isHomogeneous_U _) ?_ ?_
    (H.top.isEquivariantChainMap_loopMap H.one hR hq) ?_ (H.top.loopMap_comp_self H.one hR hq)
    (isTopCycle_shiftDown ?_ hu) (isTopCycle_shiftDown ?_ hu')
  · refine isHomogeneous_levelMap (isSummable_of_finite hG.finite _) fun x y n hn => ?_
    linarith [hG.degree_eq x y n hn]
  · refine isHomogeneous_levelMap (isSummable_of_finite hG'.finite _) fun x y n hn => ?_
    linarith [hG'.degree_eq x y n hn]
  · refine isHomogeneous_levelMap (isSummable_of_finite
      ((hasFlavour_rightProduct hK hθ H).finite (by simp [Flavour.minus])) _) fun x y n hn => ?_
    linarith [hMM x y n hn, hk y]
  · refine isHomogeneous_levelMap (isSummable_of_finite
      ((H.top.hasFlavour_loopDiscs H.one hR).finite (by simp [Flavour.minus])) _) fun x y n hn => ?_
    linarith [degree_eq_of_loopDiscs_ne_zero hM' hn]
  · exact H.fst.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H.one hP
  · exact H.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H.one hR

end FurtherProofs.FloerNaturality
