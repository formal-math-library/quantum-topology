/-
Lemmas only: the discs of a strongly admissible diagram at a regular path.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.SignedLevels
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.TwistedDifferential

/-!
# Discs at a regular path

On the generators of a `Spin^c` structure for which a diagram is strongly admissible the discs of
index one at a regular path are finitely many, and the signs of the pairs of discs cancel shift by
shift.  So the totally twisted complex is one.

## Main results

* `HeegaardFloer.finite_disc_of_isAdmissibleFor`: finitely many discs.
* `HeegaardFloer.finsum_composable_shift_eq_zero`: the signs of the pairs of one shift cancel.
-/

open scoped Manifold ContDiff ENNReal
open Set FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1}
  {J : D.StructurePath} (hJ : IsRegular D hd J)

include hJ

/-- The discs of index one between two generators are finitely many. -/
theorem finite_disc_of_isAdmissibleFor {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : D.IsAdmissibleFor .infinity s) {x y : D.Generator} (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D.spinGenerators s) : Finite (Disc D.lower D.upper J x y) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact (data D hd).finite_disc_of_strong (by norm_num) ENNReal.ofNat_ne_top rfl
    (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hs.1 trivial)
      (AnalyticBridge.hasIndexPairing D subset_rfl)) hJ.1 hJ.2 hx hy

omit [CompactSpace Y] in
/-- Discs have no negative multiplicity at the basepoint. -/
theorem classMultiplicity_nonneg (x y : Gen D.lower D.upper) (τ : Disc D.lower D.upper J x y) :
    0 ≤ classMultiplicity τ.1.1 D.basepoint := by
  obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := τ
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ.1 hu hz
    ((isDomain_classMultiplicity φ _ hz _).2 rfl)

omit [CompactSpace Y] in
/-- At a regular path the signs of the composable pairs of one shift cancel. -/
theorem finsum_composable_shift_eq_zero (or : D.Orientations) {x v : D.Generator}
    {g : ℤ × (D.Surface → ℤ)}
    [Finite {t : Composable D.lower D.upper J x v // classShift D.basepoint (glue t) = g}] :
    ∑ᶠ t : {t : Composable D.lower D.upper J x v // classShift D.basepoint (glue t) = g},
      CoherentOrientation.diskSign or (x := x) (y := t.1.1) J t.1.2.1.1.1 t.1.2.1.2.1 *
        CoherentOrientation.diskSign or (x := t.1.1) (y := v) J t.1.2.2.1.1 t.1.2.2.2.1 = 0 := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have hpairs := FarFloer.Signs.Degeneration.hasSignedPairs_of_isMinusRegular (data D hd) rfl hp
    hp' hJ.1 hJ.2 (fun _ h => h) or
  have hfull := FarFloer.Signs.Degeneration.signedFull_eq_zero (D := pointed D hd) rfl (data D hd)
    hJ.1 hJ.2 (fun _ h => h) or
  have hshift (χ : Cls D.lower D.upper x v) (h : IsFull D.lower D.upper χ) :
      classShift D.basepoint χ = (-1, 0) := by
    have h1 (p : D.Surface) (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
        classMultiplicity χ p = 1 := ((isDomain_classMultiplicity χ p hp _).1 (h p hp)).symm
    refine Prod.ext (by simp [classShift, h1 _ hz]) (funext fun p => ?_)
    simp only [classShift, Pi.zero_apply]
    split_ifs with hp
    · rw [h1 p hp, h1 _ hz, sub_self]
    · rfl
  refine FarFloer.Signs.Degeneration.finsum_eq_zero_of_fibres _
    (fun t => if x = v ∧ IsFull D.lower D.upper (glue t.1) then none else some (glue t.1)) ?_
  rintro (_ | χ)
  · by_cases hxv : x = v ∧ g = (-1, 0)
    · obtain ⟨rfl, rfl⟩ := hxv
      refine Eq.trans ?_
        ((FarFloer.Signs.Degeneration.finsum_full_eq_signedFull (o := or) x).trans (hfull x))
      refine finsum_eq_of_bijective (fun t => ⟨t.1.1, ?_⟩) ⟨?_, ?_⟩ fun t => rfl
      · by_contra hn
        exact absurd t.2 (by simp [hn])
      · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
      · exact fun t => ⟨⟨⟨t.1, hshift _ t.2⟩, if_pos ⟨rfl, t.2⟩⟩, rfl⟩
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨⟨t, hn⟩, ht⟩ => hxv ?_⟩ _
      split_ifs at ht with hf
      exact ⟨hf.1, hn.symm.trans (hshift _ hf.2)⟩
  · by_cases hχ : ¬ (x = v ∧ IsFull D.lower D.upper χ) ∧ classShift D.basepoint χ = g ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2
    · obtain ⟨hnf, hn, h2⟩ := hχ
      refine Eq.trans ?_ ((FarFloer.Signs.Degeneration.finsum_glue_eq (o := or) χ).trans
        (hpairs x v χ h2 hnf))
      refine finsum_eq_of_bijective (fun t => ⟨t.1.1, ?_⟩) ⟨?_, ?_⟩ fun t => rfl
      · have ht := t.2
        split_ifs at ht
        exact Option.some_injective _ ht
      · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
      · rintro ⟨t, rfl⟩
        exact ⟨⟨⟨t, hn⟩, if_neg hnf⟩, rfl⟩
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨⟨t, hn⟩, ht⟩ => hχ ?_⟩ _
      split_ifs at ht with hf
      obtain rfl := Option.some_injective _ ht
      exact ⟨hf, hn, (isMaslovIndex_juxtapose ha hb hab x.2 t.1.2 v.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl⟩

end HeegaardFloer

end
