import Canon.Lemmas.FloerTheory.CorrectionTerm.GivenGrading
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.SignedTripleModel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.WeaklyAdmissible
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.SelfMatching

/-!
# The signed complexes of a rational homology sphere

At a regular path of a diagram of a rational homology sphere every disc of index one has a sign,
so the signed counts reduce to the counts modulo two.  The signs of the composable pairs of one
multiplicity cancel, over the classes that do not cover the surface once by the oriented ends and
over those that do by the vanishing of the signed degeneration count.  So the differential of
`CF^∞` over the integers squares to zero (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 4.1 and Lemma 4.13).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.finsum_composable_eq_zero`: the cancelling
  pairs of one multiplicity.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.holdsForGenericPath_signedLevels`: square
  zero and the reduction.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.isCorrectionTerm_iff_forall`: the correction
  term from the bottoms in all gradings.
-/

open scoped Manifold ContDiff Polynomial ENNReal

open Set HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Degeneration

open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

open _root_.FloerTheory.CorrectionTerm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1}
  {J : D.StructurePath} (hJ : IsRegular D hd J) (or : D.Orientations)

include hJ

omit [CompactSpace Y] in
/-- At a regular path the signs of the composable pairs of one multiplicity cancel. -/
theorem finsum_composable_eq_zero {x v : D.Generator} {n : ℤ}
    [Finite {t : Composable D.lower D.upper J x v //
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint (glue t) n}] :
    ∑ᶠ t : {t : Composable D.lower D.upper J x v //
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint (glue t) n},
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
  refine FarFloer.Signs.Degeneration.finsum_eq_zero_of_fibres _
    (fun t => if x = v ∧ IsFull D.lower D.upper (glue t.1) then none else some (glue t.1)) ?_
  rintro (_ | χ)
  · by_cases hxv : x = v ∧ n = 1
    · obtain ⟨rfl, rfl⟩ := hxv
      refine Eq.trans ?_
        ((FarFloer.Signs.Degeneration.finsum_full_eq_signedFull (o := or) x).trans (hfull x))
      refine finsum_eq_of_bijective (fun t => ⟨t.1.1, ?_⟩) ⟨?_, ?_⟩ fun t => rfl
      · by_contra hn
        exact absurd t.2 (by simp [hn])
      · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
      · exact fun t => ⟨⟨⟨t.1, t.2 _ hz⟩, if_pos ⟨rfl, t.2⟩⟩, rfl⟩
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨⟨t, hn⟩, ht⟩ => hxv ?_⟩ _
      split_ifs at ht with hf
      exact ⟨hf.1, (existsUnique_mult (glue t) hz).unique hn (hf.2 _ hz)⟩
  · by_cases hχ : ¬ (x = v ∧ IsFull D.lower D.upper χ) ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint χ n ∧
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

omit [CompactSpace Y] in
/-- At a regular path every disc of index one has a sign. -/
theorem diskSign_eq_one_or (x y : D.Generator) (t : Disc D.lower D.upper J x y) :
    CoherentOrientation.diskSign or (x := x) (y := y) J t.1.1 t.2.1 = 1 ∨
      CoherentOrientation.diskSign or (x := x) (y := y) J t.1.1 t.2.1 = -1 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc (D := pointed D hd) (p := 3) (data D hd)
    (by norm_num) ENNReal.ofNat_ne_top (fun _ h => h) or hJ.1 t.1.2
    (fun u hu => hJ.2 x y t.1.1 u hu ?_) t.2.2
  obtain ⟨z, z', hz⟩ := GLUA.exists_ne_of_isMaslovIndex (pointed D hd).isCurveFamily_lower
    (pointed D hd).isCurveFamily_upper (pointed D hd).crosses x.2 t.1.2 one_ne_zero hu.2.1
    hu.2.2.1
  by_contra! hall
  exact hz ((hall z).trans (hall z').symm)

/-- **Square zero and reduction modulo two at a regular path** of an admissible diagram, on the
generators of a structure that has a relative grading by the integers. -/
theorem signedLevels_of_isRegular {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (hadm : D.IsAdmissibleFor .plus t) {M : D.Generator → ℤ}
    (hM : D.IsRelativeGrading (D.spinGenerators t) M)
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0) :
    (∀ v, levelDifferential (integralCoefficients or J (D.spinGenerators t))
        Flavour.infinity.levels
        (levelDifferential (integralCoefficients or J (D.spinGenerators t))
          Flavour.infinity.levels v) = 0) ∧
    castTwo (integralCoefficients or J (D.spinGenerators t)) =
      fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct) := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hclosed : ∀ x y : D.Generator, x ∈ D.spinGenerators t →
      Nonempty (Cls D.lower D.upper x y) → y ∈ D.spinGenerators t :=
    fun x y hx hc => (SpinClass.mem_spinGenerators_iff_joined D hx).2 hc
  have hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators t) := by
    refine AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hadm.2 fun h => ?_)
      (AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators t)))
    exact absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num)
  have hfin : ∀ x ∈ D.spinGenerators t, ∀ y ∈ D.spinGenerators t, ∀ n,
      Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n) :=
    fun x hx y hy n =>
      (data D hd).finite_levelDisc hp hp' hJ.1 hJ.2 rfl (0 : Fin 1) hw hanti hx hy n
  have hnn : ∀ (x y : D.Generator) (s : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint s.1.1 n → 0 ≤ n := by
    rintro x y ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ.1 hu
      ((pointed D hd).w_notMem (0 : Fin 1)) hn
  obtain ⟨c, hc⟩ : ∃ c : D.spinGenerators t → D.spinGenerators t → ℤ → ℤ,
      c = fun x y => DiscLevels.weightCount (fun _ _ s : _ => s.1.1)
        (fun a b (s : Disc D.lower D.upper J a b) =>
          CoherentOrientation.diskSign or (x := a) (y := b) J s.1.1 s.2.1) D.basepoint x.1 y.1 :=
    ⟨_, rfl⟩
  have heq : integralCoefficients or J (D.spinGenerators t) = c := funext fun x => funext fun y =>
    funext fun n => hc ▸ integralHomology_count_eq_weightCount or J hnn hz (hfin x.1 x.2 y.1 y.2 n)
  have H : GradedTower.IsGradedBy (integralCoefficients or J (D.spinGenerators t)) fun x => M x :=
    GradedTower.isGradedBy_integralCoefficients or J hM h0
  constructor
  · intro v
    have hconv : FlavourLevels.convolve c c = fun _ _ _ => 0 :=
      funext fun x => funext fun z => funext fun n => by
        have := DiscLevels.finite_pairs (A := Disc D.lower D.upper J)
          (B := Disc D.lower D.upper J) (f := fun _ _ s => s.1.1) (g := fun _ _ s => s.1.1) hz hnn
          hnn hclosed hfin hfin x.2 z.2 n
        rw [hc, DiscLevels.convolve_weightCount hz hnn hnn hclosed hfin hfin x z n]
        exact finsum_composable_eq_zero hJ or
    have hsum : FlavourLevels.IsSummable c Flavour.infinity.levels :=
      FlavourLevels.isSummable_of_finite (heq ▸ H.finite) _
    have := FlavourLevels.ordConnected_levels Flavour.infinity
    have hcomp := FlavourLevels.levelMap_comp (heq ▸ H.eq_zero_of_neg) (heq ▸ H.eq_zero_of_neg)
      hsum hsum (by rw [hconv]; intro x y i _; simp)
    rw [heq, AnalyticBridge.levelDifferential_eq_levelMap]
    refine (LinearMap.congr_fun hcomp v).trans (Finsupp.ext fun p => ?_)
    rw [hconv, FlavourLevels.levelMap_apply (fun x y i _ => by simp)]
    simp
  · funext x y n
    simp only [castTwo, heq, hc]
    rcases lt_or_ge n 0 with hn | hn
    · rw [DiscLevels.weightCount_of_neg hnn x.1 y.1 hn, Int.cast_zero]
      exact (DiscLevels.count_of_neg x.1 y.1 hn).symm
    · have := hfin x.1 x.2 y.1 y.2 n
      have := Fintype.ofFinite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n)
      refine Eq.trans ?_
        (DiscLevels.levelCount_eq_natCard ha hb hab hz hn (hfin x.1 x.2 y.1 y.2 n)).symm
      change (((∑ᶠ s : DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n,
        CoherentOrientation.diskSign or (x := x.1) (y := y.1) J s.1.1.1 s.1.2.1 : ℤ)) : ZMod 2) = _
      rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype, Int.cast_sum]
      refine (Finset.sum_congr rfl fun s _ => ?_).trans ((Finset.sum_const (1 : ZMod 2)).trans ?_)
      · rcases diskSign_eq_one_or hJ or x.1 y.1 s.1 with h | h <;> rw [h] <;> decide
      · rw [nsmul_one]; rfl

omit hJ in
/-- **Square zero and reduction modulo two at generic paths**, on every set of generators of a
rational homology sphere that classes of discs do not leave. -/
theorem holdsForGenericPath_signedLevels (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hg : 0 < D.genus) (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => ∀ or : D.Orientations,
      (∀ v, levelDifferential (integralCoefficients or J (D.spinGenerators t))
          Flavour.infinity.levels
          (levelDifferential (integralCoefficients or J (D.spinGenerators t))
            Flavour.infinity.levels v) = 0) ∧
      castTwo (integralCoefficients or J (D.spinGenerators t)) =
        fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct) := by
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  exact AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_isRegular D (by omega)) fun J hJ or =>
      signedLevels_of_isRegular hJ or (RationalGrading.isAdmissibleFor hY D .plus t) (hM _)
        (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _)

omit hJ in
/-- **The correction term from the bottoms in all gradings**, on a rational homology sphere. -/
theorem isCorrectionTerm_iff_forall (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {t : Manifold.VectorFieldClass (𝓡 3) Y} {d : ℚ} :
    IsCorrectionTerm o t d ↔ (∃ deg : DegreeFamily, IsAbsoluteGrading deg) ∧
      ∀ deg : {deg : DegreeFamily // IsAbsoluteGrading deg}, HoldsOnEveryDiagram o t fun D =>
        ∀ or : D.Orientations, D.HoldsForGenericPath fun J => IsBottomIn deg or J t d :=
  isCorrectionTerm_iff hY (fun D hg => RationalGrading.gradingIndeterminacy_eq_zero hY D hg _)
    fun _ hg => holdsForGenericPath_signedLevels hY hg t

end FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

end
