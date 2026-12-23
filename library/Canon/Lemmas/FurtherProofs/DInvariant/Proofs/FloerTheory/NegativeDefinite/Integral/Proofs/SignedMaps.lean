import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.OddScalar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.IntegralBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SignedLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.Maps

/-!
# The signed maps of one knot

Over the integers a two-handle cobordism raises correction terms when every `Spin^c` structure of
it is realised by a signed chain map of `CF^∞` of degree `(c₁² + b₂) / 4` whose reduction modulo
two is onto on homology, and it attains them when over each structure of the incoming end one is
realised by a signed map whose reduction is bijective at multiplicity zero.  The reductions of
such maps are maps as asked for over the field with two elements, so one construction of signed
maps serves both coefficients.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.HasSignedOntoMapAt`, `HasSignedOntoMaps`,
  `HasSignedHatBijectiveMapAt`, `HasSignedHatBijectiveMaps`: the maps.
* `FloerTheory.NegativeDefinite.HasIntegralTowers M`: what is used of the invariance over `ℤ`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_integral_of_hasSignedOntoMaps`,
  `attains_integral_of_hasSignedHatBijectiveMaps`: the inequalities over the integers.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.HasSignedOntoMaps.hasOntoMaps`,
  `HasSignedHatBijectiveMaps.hasHatBijectiveMaps`: the maps modulo two.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set HeegaardFloer AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.FlavourLevels

open FloerTheory.CorrectionTerm FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable (M N : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
  (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier) (r : ℚ)

/-- At the paths `J`, `J'` integral coefficients from the generators of `t` to those of `t'` give
a chain map over the integers of `CF^∞` whose non-zero entries raise the degree by `r + 2 n` and
whose reduction modulo two is onto on homology. -/
def HasSignedOntoMapAt {M N : BordismB.ClosedOrientedManifold 3} (deg : DegreeFamily)
    (D : AnalyticDiagram M.orientation) (D' : AnalyticDiagram N.orientation)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier)
    (r : ℚ) (or : D.Orientations) (or' : D'.Orientations) (J : D.StructurePath)
    (J' : D'.StructurePath) : Prop :=
  ∃ f : D.spinGenerators t → D'.spinGenerators t' → ℤ → ℤ,
    (∀ x y n, n < 0 → f x y n = 0) ∧
    (∀ x y n, f x y n ≠ 0 → deg D' y.1 - deg D x.1 = r + 2 * n) ∧
    (∀ v, levelDifferential (integralCoefficients or' J' (D'.spinGenerators t'))
        Flavour.infinity.levels (levelMap f Flavour.infinity.levels v) =
      levelMap f Flavour.infinity.levels (levelDifferential
        (integralCoefficients or J (D.spinGenerators t)) Flavour.infinity.levels v)) ∧
    ∀ v', levelDifferential (spinCount D' t' J') Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential (spinCount D t J) Flavour.infinity.levels v = 0 ∧
        levelMap (mapTwo f) Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential (spinCount D' t' J') Flavour.infinity.levels)

/-- At the paths `J`, `J'` integral coefficients from the generators of `t` to those of `t'` give
a chain map over the integers of `CF^∞` whose non-zero entries raise the degree by `r + 2 n` and
whose reduction modulo two is bijective at multiplicity zero. -/
def HasSignedHatBijectiveMapAt {M N : BordismB.ClosedOrientedManifold 3} (deg : DegreeFamily)
    (D : AnalyticDiagram M.orientation) (D' : AnalyticDiagram N.orientation)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier)
    (r : ℚ) (or : D.Orientations) (or' : D'.Orientations) (J : D.StructurePath)
    (J' : D'.StructurePath) : Prop :=
  ∃ f : D.spinGenerators t → D'.spinGenerators t' → ℤ → ℤ,
    (∀ x y n, n < 0 → f x y n = 0) ∧
    (∀ x y n, f x y n ≠ 0 → deg D' y.1 - deg D x.1 = r + 2 * n) ∧
    (∀ v, levelDifferential (integralCoefficients or' J' (D'.spinGenerators t'))
        Flavour.infinity.levels (levelMap f Flavour.infinity.levels v) =
      levelMap f Flavour.infinity.levels (levelDifferential
        (integralCoefficients or J (D.spinGenerators t)) Flavour.infinity.levels v)) ∧
    Function.Bijective (levelMap (mapTwo f) Flavour.hat.levels)

/-- For every absolute grading there are diagrams of `M` and `N` with generators of `t` and `t'`
and systems of orientations of them such that at some paths with any generic properties integral
coefficients between these generators give a chain map of `CF^∞` over the integers whose non-zero
entries raise the degree by `r + 2 n` and whose reduction modulo two is onto on homology. -/
def HasSignedOntoMaps : Prop :=
  ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
    ∃ (D : AnalyticDiagram M.orientation) (D' : AnalyticDiagram N.orientation),
      0 < D.genus ∧ (D.spinGenerators t).Nonempty ∧
      0 < D'.genus ∧ (D'.spinGenerators t').Nonempty ∧
      ∃ (or : D.Orientations) (or' : D'.Orientations),
      ∀ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
        D.HoldsForGenericPath P → D'.HoldsForGenericPath P' → ∃ J J', P J ∧ P' J' ∧
          HasSignedOntoMapAt deg D D' t t' r or or' J J'

/-- The same with a map whose reduction is bijective at multiplicity zero. -/
def HasSignedHatBijectiveMaps : Prop :=
  ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
    ∃ (D : AnalyticDiagram M.orientation) (D' : AnalyticDiagram N.orientation),
      0 < D.genus ∧ (D.spinGenerators t).Nonempty ∧
      0 < D'.genus ∧ (D'.spinGenerators t').Nonempty ∧
      ∃ (or : D.Orientations) (or' : D'.Orientations),
      ∀ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
        D.HoldsForGenericPath P → D'.HoldsForGenericPath P' → ∃ J J', P J ∧ P' J' ∧
          HasSignedHatBijectiveMapAt deg D D' t t' r or or' J J'

/-- A correction term over the integers is, in every diagram, absolute grading and system of
orientations, the bottom of a single rational tower at generic paths. -/
def HasIntegralTowers : Prop :=
  ∀ t : Manifold.VectorFieldClass (𝓡 3) M.carrier, ∀ d : ℚ, IsCorrectionTerm M.orientation t d →
    ∀ (deg : {deg : DegreeFamily // IsAbsoluteGrading deg}) (D : AnalyticDiagram M.orientation),
      0 < D.genus → ∀ or : D.Orientations, D.HoldsForGenericPath fun J =>
        IsRationalTowerAt or J t ∧ IsBottomIn deg or J t d

variable {M N t t' r}

/-- The reduction of a signed chain map is one modulo two. -/
theorem levelMap_mapTwo_comm (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram M.orientation} (hg : 0 < D.genus)
    {D' : AnalyticDiagram N.orientation} (hg' : 0 < D'.genus) {or : D.Orientations}
    {or' : D'.Orientations} {J : D.StructurePath} {J' : D'.StructurePath}
    (hc : castTwo (integralCoefficients or J (D.spinGenerators t)) = spinCount D t J)
    (hc' : castTwo (integralCoefficients or' J' (D'.spinGenerators t')) = spinCount D' t' J')
    {f : D.spinGenerators t → D'.spinGenerators t' → ℤ → ℤ}
    (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hd : ∀ x y n, f x y n ≠ 0 → deg D' y.1 - deg D x.1 = r + 2 * n)
    (hcomm : ∀ v, levelDifferential (integralCoefficients or' J' (D'.spinGenerators t'))
        Flavour.infinity.levels (levelMap f Flavour.infinity.levels v) =
      levelMap f Flavour.infinity.levels (levelDifferential
        (integralCoefficients or J (D.spinGenerators t)) Flavour.infinity.levels v))
    (v : D.spinGenerators t × Flavour.infinity.levels →₀ ZMod 2) :
    levelDifferential (spinCount D' t' J') Flavour.infinity.levels
        (levelMap (mapTwo f) Flavour.infinity.levels v) =
      levelMap (mapTwo f) Flavour.infinity.levels
        (levelDifferential (spinCount D t J) Flavour.infinity.levels v) := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  obtain ⟨L, a, hL⟩ := hdeg.lifts D t hg
    (hasTorsionChernClass_of_isRationalHomologySphere M.orientation hM t)
  obtain ⟨L', a', hL'⟩ := hdeg.lifts D' t' hg'
    (hasTorsionChernClass_of_isRationalHomologySphere N.orientation hN t')
  have H := GradedTower.isGradedBy_integralCoefficients or J hL.1
    (RationalGrading.gradingIndeterminacy_eq_zero hM D hg _)
  have H' := GradedTower.isGradedBy_integralCoefficients or' J' hL'.1
    (RationalGrading.gradingIndeterminacy_eq_zero hN D' hg' _)
  rw [← hc, ← hc']
  have key : ∀ t₀ : ℤ, (∀ x y n, f x y n ≠ 0 → L' y.1 = L x.1 + t₀ + 2 * n) →
      levelDifferential (castTwo (integralCoefficients or' J' (D'.spinGenerators t')))
          Flavour.infinity.levels (levelMap (mapTwo f) Flavour.infinity.levels v) =
        levelMap (mapTwo f) Flavour.infinity.levels (levelDifferential
          (castTwo (integralCoefficients or J (D.spinGenerators t))) Flavour.infinity.levels v) :=
    fun t₀ h₀ => (isTowerMap_mapTwo (GradedTower.IsTowerMap.mk hneg h₀ hcomm) H H').comm v
  by_cases hne : ∃ x y n, f x y n ≠ 0
  · obtain ⟨x₀, y₀, n₀, h₀⟩ := hne
    refine key (L' y₀.1 - L x₀.1 - 2 * n₀) fun x y n hn => ?_
    have e₀ := hd x₀ y₀ n₀ h₀
    have e := hd x y n hn
    rw [hL.2 x.1 x.2, hL'.2 y.1 y.2] at e
    rw [hL.2 x₀.1 x₀.2, hL'.2 y₀.1 y₀.2] at e₀
    have : ((L' y.1 : ℤ) : ℚ) = ((L x.1 + (L' y₀.1 - L x₀.1 - 2 * n₀) + 2 * n : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  · exact key 0 fun x y n hn => (hne ⟨x, y, n, hn⟩).elim

/-- Signed onto maps give onto maps modulo two. -/
theorem HasSignedOntoMaps.hasOntoMaps (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (h : HasSignedOntoMaps M N t t' r) : HasOntoMaps M N t t' r := by
  intro deg hdeg
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  obtain ⟨D, D', hg, hne, hg', hne', or, or', hmaps⟩ := h deg hdeg
  refine ⟨D, D', hg, hne, hg', hne', fun P P' hP hP' => ?_⟩
  obtain ⟨J, J', ⟨hJ, hc⟩, ⟨hJ', hc'⟩, f, hneg, hd, hcomm, honto⟩ :=
    hmaps _ _ (holdsForGenericPath_and D hP (holdsForGenericPath_signedLevels hM hg t))
      (holdsForGenericPath_and D' hP' (holdsForGenericPath_signedLevels hN hg' t'))
  exact ⟨J, J', hJ, hJ', mapTwo f, fun x y n hn => by simp [mapTwo, hneg x y n hn],
    fun x y n hn => hd x y n fun h0 => hn (by simp [mapTwo, h0]),
    levelMap_mapTwo_comm hM hN hdeg hg hg' (hc or).2 (hc' or').2 hneg hd hcomm, honto⟩

/-- Signed maps bijective at multiplicity zero modulo two give such maps modulo two. -/
theorem HasSignedHatBijectiveMaps.hasHatBijectiveMaps
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (h : HasSignedHatBijectiveMaps M N t t' r) : HasHatBijectiveMaps M N t t' r := by
  intro deg hdeg
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  obtain ⟨D, D', hg, hne, hg', hne', or, or', hmaps⟩ := h deg hdeg
  refine ⟨D, D', hg, hne, hg', hne', fun P P' hP hP' => ?_⟩
  obtain ⟨J, J', ⟨hJ, hc⟩, ⟨hJ', hc'⟩, f, hneg, hd, hcomm, hbij⟩ :=
    hmaps _ _ (holdsForGenericPath_and D hP (holdsForGenericPath_signedLevels hM hg t))
      (holdsForGenericPath_and D' hP' (holdsForGenericPath_signedLevels hN hg' t'))
  exact ⟨J, J', hJ, hJ', mapTwo f, fun x y n hn => by simp [mapTwo, hneg x y n hn],
    fun x y n hn => hd x y n fun h0 => hn (by simp [mapTwo, h0]),
    levelMap_mapTwo_comm hM hN hdeg hg hg' (hc or).2 (hc' or').2 hneg hd hcomm, hbij⟩

/-- **The inequality from signed onto maps**, over the integers. -/
theorem raises_integral_of_hasSignedOntoMaps {W : BordismB M N}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hTM : HasIntegralTowers M) (hTN : HasIntegralTowers N)
    (h : ∀ (s : SpinCStructure W.orientation) t t' q,
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
      IsChernSquare W.orientation s q → HasSignedOntoMaps M N t t'
        ((q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)) / 4)) :
    Raises integralCorrectionTerms W := by
  intro s t t' hin hout d d' q hd hd' hq
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  obtain ⟨deg, hdeg⟩ := hd.2.1
  obtain ⟨D, D', hg, -, hg', -, or, or', hmaps⟩ := h s t t' q hin hout hq deg hdeg
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  obtain ⟨J, J', ⟨⟨hQ, hb⟩, hc⟩, ⟨⟨hQ', hb'⟩, hc'⟩, f, hneg, hdg, hcomm, honto⟩ :=
    hmaps _ _ (holdsForGenericPath_and D (hTM t d hd ⟨deg, hdeg⟩ D hg or)
        (holdsForGenericPath_signedLevels hM hg t))
      (holdsForGenericPath_and D' (hTN t' d' hd' ⟨deg, hdeg⟩ D' hg' or')
        (holdsForGenericPath_signedLevels hN hg' t'))
  obtain ⟨L, a, hL⟩ := hdeg.lifts D t hg
    (hasTorsionChernClass_of_isRationalHomologySphere M.orientation hM t)
  obtain ⟨L', a', hL'⟩ := hdeg.lifts D' t' hg'
    (hasTorsionChernClass_of_isRationalHomologySphere N.orientation hN t')
  have := bottom_add_le_of_reduction_onto
    (GradedTower.isGradedBy_integralCoefficients or J hL.1
      (RationalGrading.gradingIndeterminacy_eq_zero hM D hg _))
    (GradedTower.isGradedBy_integralCoefficients or' J' hL'.1
      (RationalGrading.gradingIndeterminacy_eq_zero hN D' hg' _))
    (hc or).1 (hc' or').1 (hQ L hL.1) (hQ' L' hL'.1) hneg hcomm
    (by
      have h2 := (hc or).2
      have h2' := (hc' or').2
      rw [h2, h2']
      exact honto)
    (fun x y n hn => by
      have := hdg x y n hn
      rw [hL.2 x.1 x.2, hL'.2 y.1 y.2] at this
      exact this)
    (isLevelTowerBottom_of_isBottomIn hL hb) (isLevelTowerBottom_of_isBottomIn hL' hb')
  linarith

/-- **The opposite inequality from signed maps bijective at multiplicity zero modulo two**, over
the integers. -/
theorem attains_integral_of_hasSignedHatBijectiveMaps {W : BordismB M N}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hTM : HasIntegralTowers M) (hTN : HasIntegralTowers N)
    (h : ∀ t, ∃ (s : SpinCStructure W.orientation)
      (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier) (q : ℚ),
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' ∧
      IsChernSquare W.orientation s q ∧ HasSignedHatBijectiveMaps M N t t'
        ((q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)) / 4)) :
    Attains integralCorrectionTerms W := by
  intro t
  obtain ⟨s, t', q, hin, hout, hq, hm⟩ := h t
  refine ⟨s, t', q, hin, hout, hq, fun d d' hd hd' => ?_⟩
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  obtain ⟨deg, hdeg⟩ := hd.2.1
  obtain ⟨D, D', hg, -, hg', -, or, or', hmaps⟩ := hm deg hdeg
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  obtain ⟨J, J', hJ, hJ', f, hneg, hdg, hcomm, hbij⟩ :=
    hmaps _ _ (hTM t d hd ⟨deg, hdeg⟩ D hg or) (hTN t' d' hd' ⟨deg, hdeg⟩ D' hg' or')
  obtain ⟨L, a, hL⟩ := hdeg.lifts D t hg
    (hasTorsionChernClass_of_isRationalHomologySphere M.orientation hM t)
  obtain ⟨L', a', hL'⟩ := hdeg.lifts D' t' hg'
    (hasTorsionChernClass_of_isRationalHomologySphere N.orientation hN t')
  have := bottom_le_of_reduction_bijective
    (GradedTower.isGradedBy_integralCoefficients or J hL.1
      (RationalGrading.gradingIndeterminacy_eq_zero hM D hg _))
    (GradedTower.isGradedBy_integralCoefficients or' J' hL'.1
      (RationalGrading.gradingIndeterminacy_eq_zero hN D' hg' _))
    hneg hcomm hbij
    (fun x y n hn => by
      have := hdg x y n hn
      rw [hL.2 x.1 x.2, hL'.2 y.1 y.2] at this
      exact this)
    (isLevelTowerBottom_of_isBottomIn hL hJ.2) (isLevelTowerBottom_of_isBottomIn hL' hJ'.2)
  linarith

/-- The towers of a rational homology sphere from the three inputs of its uniqueness. -/
theorem hasIntegralTowers (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hinf : ∀ t, HasRationalTowers M.orientation t) (heq : ∀ t, HaveEqualBottoms M.orientation t)
    (hagree : ∀ (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (deg deg' : DegreeFamily),
      IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
      ∀ D : AnalyticDiagram M.orientation, 0 < D.genus →
        ∀ x ∈ D.spinGenerators t, deg D x = deg' D x) :
    HasIntegralTowers M := by
  intro t d hd deg D hg or
  obtain ⟨d₀, hiff, hall⟩ := existsUnique_isCorrectionTerm hM deg (hinf t) (heq t) (hagree t)
  obtain rfl : d = d₀ := (hiff d).1 hd
  exact hall deg D hg or

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
