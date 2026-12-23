import Canon.Lemmas.FloerTheory.CorrectionTerm.TowerOffset
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.FurtherNotions.GenericPaths.Membership
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SignedLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.TorsionChernClass

/-!
# The bottom of the tower over the integers

On a diagram of a rational homology sphere whose `HF^∞` over `ℤ` is one rational tower, as
`ℤ[U, U⁻¹]` is, a lift of an absolute grading has the clauses on the pieces of `HF⁺` and one
bottom of the tower.  When the
bottoms on any two diagrams agree at generic paths, one number is the bottom on all diagrams, for
all systems of orientations and generic paths, and it is then the one correction term as soon as
absolute gradings agree.

## Main definitions

* `FloerTheory.HasInfinityTowers o t`: `HF^∞` over `ℤ` is `ℤ[U, U⁻¹]` on every diagram.
* `FloerTheory.HasRationalTowers o t`: it is one tower up to torsion of odd order on every diagram.
* `FloerTheory.HaveEqualBottoms o t`: any two diagrams have the same bottom.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.exists_bottom`: one bottom for all diagrams, systems and
  generic paths.
* `FurtherProofs.DInvariant.FloerTheory.existsUnique_isCorrectionTerm`: it is the one correction
  term.
* `FurtherProofs.DInvariant.FloerTheory.isCorrectionTerm_of_bottom`: the bottom in one diagram is
  the correction term. -/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory
open _root_.FloerTheory.CorrectionTerm (IsBottomIn)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- For generic paths of every diagram of positive genus and every system of orientations the
infinity homology over `ℤ` of the generators of `t` is `ℤ[U, U⁻¹]`. -/
def HasInfinityTowers (o : Manifold.Orientation (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations, D.HoldsForGenericPath fun J =>
    Nonempty (infinityHomology or J (D.spinGenerators t) ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])

/-- The infinity homology over `ℤ` of the generators of `t` is one rational tower in every relative
grading of them. -/
def IsRationalTowerAt {D : AnalyticDiagram o} (or : D.Orientations) (J : D.StructurePath)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  ∀ M : D.Generator → ℤ, D.IsRelativeGrading (D.spinGenerators t) M →
    RationalTower.IsRationalTower (integralCoefficients or J (D.spinGenerators t)) fun x => M x.1

/-- For generic paths of every diagram of positive genus and every system of orientations the
infinity homology over `ℤ` of the generators of `t` is one rational tower. -/
def HasRationalTowers (o : Manifold.Orientation (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations, D.HoldsForGenericPath fun J =>
    IsRationalTowerAt or J t

/-- For an absolute grading, two diagrams of positive genus and systems of orientations of them,
the bottoms of the towers of `t` at a generic pair of paths are equal. -/
def HaveEqualBottoms (o : Manifold.Orientation (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  ∀ (deg : {deg : DegreeFamily // IsAbsoluteGrading deg}) (D D' : AnalyticDiagram o),
    0 < D.genus → 0 < D'.genus → ∀ (or : D.Orientations) (or' : D'.Orientations),
      D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
        ∀ d d', IsBottomIn deg or J t d → IsBottomIn deg or' J' t d' → d = d'

/-- Raising the degrees of the generators by `s` moves the pieces by `s`. -/
theorem levelPlusPiece_congr {R : Type*} [CommRing R] {G : Type*} (c : G → G → ℤ → R)
    {M M' : G → ℤ} {s : ℤ} (h : ∀ x, M' x = M x + s) (k : ℤ) :
    levelPlusPiece c M' (k + s) = levelPlusPiece c M k := by
  have hset : {b : G × Flavour.plus.levels | levelDegree M' b = k + s} =
      {b | levelDegree M b = k} := by
    ext b
    simp only [levelDegree, mem_ofPred_eq, h]
    omega
  unfold levelPlusPiece homologyPiece
  rw [hset]

/-- A bottom read in one lift of the grading is the bottom read in any other. -/
theorem isLevelTowerBottom_of_isBottomIn {deg : {deg : DegreeFamily // IsAbsoluteGrading deg}}
    {D : AnalyticDiagram o} {or : D.Orientations} {J : D.StructurePath}
    {M : D.Generator → ℤ} {a : ℚ} (hM : IsLiftedGrading deg.1 D t M a) {d : ℚ}
    (hd : IsBottomIn deg or J t d) :
    IsLevelTowerBottom (integralCoefficients or J (D.spinGenerators t)) (fun x => M x.1) a d := by
  obtain ⟨-, M', a', hM', hd'⟩ := hd
  rcases (D.spinGenerators t).eq_empty_or_nonempty with hG | ⟨x₀, hx₀⟩
  · have : IsEmpty (D.spinGenerators t) := isEmpty_coe_sort.2 hG
    obtain ⟨⟨k, g, -, -, hne, -⟩, -⟩ := hd'
    refine absurd ?_ (hne 1 one_ne_zero)
    suffices g = 0 by rw [this, smul_zero]
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective v
    have hw : w = 0 := Finsupp.ext fun p => (this.false p.1).elim
    subst hw
    exact (Submodule.Quotient.mk_eq_zero _).2
      (by convert Submodule.zero_mem _ using 1; exact Subtype.ext (map_zero _))
  · have hs : ∀ x : D.spinGenerators t, M x.1 = M'.1 x.1 + (M x₀ - M'.1 x₀) := fun x => by
      have h₁ := hM.2 x.1 x.2
      have h₂ := hM'.2 x.1 x.2
      have h₃ := hM.2 x₀ hx₀
      have h₄ := hM'.2 x₀ hx₀
      have : (M x.1 : ℚ) = (M'.1 x.1 : ℚ) + ((M x₀ - M'.1 x₀ : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast this
    have ha : a' = ((M x₀ - M'.1 x₀ : ℤ) : ℚ) + a := by
      have h₃ := hM.2 x₀ hx₀
      have h₄ := hM'.2 x₀ hx₀
      push_cast
      linarith
    unfold IsLevelTowerBottom IsLeastFreeDegree
    unfold IsLeastFreeDegree at hd'
    convert hd' using 1
    ext q
    constructor
    · rintro ⟨k, g, hg, hi, hne, rfl⟩
      refine ⟨k - (M x₀ - M'.1 x₀), g, ?_, hi, hne, by rw [ha]; push_cast; ring⟩
      rw [← sub_add_cancel k (M x₀ - M'.1 x₀), levelPlusPiece_congr _ hs] at hg
      exact hg
    · rintro ⟨k, g, hg, hi, hne, rfl⟩
      refine ⟨k + (M x₀ - M'.1 x₀), g, ?_, hi, hne, by rw [ha]; push_cast; ring⟩
      rw [levelPlusPiece_congr _ hs]
      exact hg

variable (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
  (deg : {deg : DegreeFamily // IsAbsoluteGrading deg})

include hY

omit [CompactSpace Y] in
/-- A copy of `ℤ[U, U⁻¹]` on every diagram is one rational tower on every diagram. -/
theorem HasInfinityTowers.hasRationalTowers (hinf : HasInfinityTowers o t) :
    HasRationalTowers o t := fun D hg or => by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  exact AnalyticDiagram.holdsForGenericPath_mono (hinf D hg or) fun J ⟨e⟩ M hM =>
    RationalTower.IsRationalTower.of_equiv (GradedTower.isGradedBy_integralCoefficients or J hM
      (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _)) e

/-- Generic paths of a diagram of positive genus read the towers of every structure. -/
theorem holdsForGenericPath_isTowerDatum (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => IsTowerDatum D J t :=
  AnalyticDiagram.holdsForGenericPath_mono (FurtherNotions.GenericPaths.holdsForGenericPath_mem D)
    fun _ hJ => ⟨hY, hg, RationalGrading.isAdmissibleFor hY D .infinity t, hJ⟩

section Diagram

variable {D : AnalyticDiagram o} {or : D.Orientations} {J : D.StructurePath}

/-- **The clauses of one diagram**: where `HF^∞` is one rational tower, a lift of the grading has
the clauses on the pieces and exactly one bottom of the tower. -/
theorem exists_lift_properties (hJ : IsTowerDatum D J t) (hQ : IsRationalTowerAt or J t) :
    ∃ (M : D.Generator → ℤ) (hM : D.IsRelativeGrading (D.spinGenerators t) M ∧
        D.gradingIndeterminacy (D.spinGenerators t) = 0) (a : ℚ),
      IsLiftedGrading deg.1 D t M a ∧
      DirectSum.IsInternal (plusPiece or J (D.spinGenerators t) ⟨M, hM⟩) ∧
      (∀ k g, g ∈ plusPiece or J (D.spinGenerators t) ⟨M, hM⟩ k →
        (Polynomial.X : ℤ[X]) • g ∈ plusPiece or J (D.spinGenerators t) ⟨M, hM⟩ (k - 2)) ∧
      (∃ k₀, ∀ k < k₀, plusPiece or J (D.spinGenerators t) ⟨M, hM⟩ k = ⊥) ∧
      (∃ k₁, ∀ k ≥ k₁,
        (∀ g ∈ plusPiece or J (D.spinGenerators t) ⟨M, hM⟩ k,
          ∃ h ∈ infinityPiece or J (D.spinGenerators t) ⟨M, hM⟩ k,
            MapsToPlus or J (D.spinGenerators t) h g) ∧
          ∀ h ∈ infinityPiece or J (D.spinGenerators t) ⟨M, hM⟩ k,
            MapsToPlus or J (D.spinGenerators t) h 0 → h = 0) ∧
      ∃ d, IsBottomIn deg or J t d ∧ ∀ d', IsBottomIn deg or J t d' → d' = d := by
  obtain ⟨M, a, hM⟩ :=
    deg.2.lifts D t hJ.2.1 (hasTorsionChernClass_of_isRationalHomologySphere o hY t)
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D hJ.2.1 (D.spinGenerators t)
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have H := GradedTower.isGradedBy_integralCoefficients or J hM.1 h0
  obtain ⟨d, hd, hu⟩ := GradedTower.existsUnique_isTowerBottom H a (hQ M hM.1).exists_free
  exact ⟨M, ⟨hM.1, h0⟩, a, hM, (GradedTower.isInternal_piece H Flavour.plus :),
    fun _ _ hg => GradedTower.X_smul_mem_piece H Flavour.plus hg,
    GradedTower.exists_piece_eq_bot H, (GradedTower.exists_bijective_high H :), d,
    ⟨hJ, ⟨M, hM.1, h0⟩, a, hM, hd⟩,
    fun d' h' => hu d' (isLevelTowerBottom_of_isBottomIn hM h')⟩

/-- Where `HF^∞` is one rational tower there is a bottom. -/
theorem exists_isBottomIn (hJ : IsTowerDatum D J t) (hQ : IsRationalTowerAt or J t) :
    ∃ d, IsBottomIn deg or J t d := by
  obtain ⟨_, _, _, _, _, _, _, _, d, hd, -⟩ := exists_lift_properties hY deg hJ hQ
  exact ⟨d, hd⟩

/-- There is only one bottom where `HF^∞` is one rational tower. -/
theorem isBottomIn_unique (hQ : IsRationalTowerAt or J t) {d d' : ℚ}
    (hd : IsBottomIn deg or J t d) (hd' : IsBottomIn deg or J t d') : d = d' := by
  obtain ⟨_, _, _, _, _, _, _, _, d₀, -, hu⟩ := exists_lift_properties hY deg hd.1 hQ
  exact (hu d hd).trans (hu d' hd').symm

end Diagram

/-- **One bottom for all diagrams**, systems of orientations and generic paths. -/
theorem exists_bottom (hinf : HasRationalTowers o t) (heq : HaveEqualBottoms o t) :
    ∃ d : ℚ, ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations,
      D.HoldsForGenericPath fun J =>
        IsRationalTowerAt or J t ∧ IsBottomIn deg or J t d := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have hbot : ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations,
      D.HoldsForGenericPath fun J => IsRationalTowerAt or J t ∧ ∃ d, IsBottomIn deg or J t d :=
    fun D hg or => AnalyticDiagram.holdsForGenericPath_mono (FlavourLevels.holdsForGenericPath_and D
      (hinf D hg or) (holdsForGenericPath_isTowerDatum hY D hg t)) fun _ ⟨hQ, hJ⟩ =>
        ⟨hQ, exists_isBottomIn hY deg hJ hQ⟩
  obtain ⟨D₀, hg₀, -⟩ := RationalGrading.exists_diagram o hY
  obtain ⟨or₀⟩ := D₀.nonempty_orientations
  obtain ⟨J₀, ⟨-, d, hd⟩, hJ₀⟩ :=
    FlavourLevels.exists_path_and D₀ (hbot D₀ hg₀ or₀) (heq deg D₀ D₀ hg₀ hg₀ or₀ or₀)
  refine ⟨d, fun D hg or => AnalyticDiagram.holdsForGenericPath_mono
    (FlavourLevels.holdsForGenericPath_and D (hbot D hg or) (heq deg D D₀ hg hg₀ or or₀))
    fun J ⟨⟨hQ, d₁, hd₁⟩, hJ⟩ => ⟨hQ, ?_⟩⟩
  obtain ⟨J', ⟨⟨-, d₂, hd₂⟩, h'⟩, h₀'⟩ := FlavourLevels.exists_path_and D₀
    (FlavourLevels.holdsForGenericPath_and D₀ (hbot D₀ hg₀ or₀) hJ) hJ₀
  rwa [h₀' d d₂ hd hd₂, ← h' d₁ d₂ hd₁ hd₂]

include deg in
/-- **Exactly one correction term**, when absolute gradings exist and agree. -/
theorem existsUnique_isCorrectionTerm (hinf : HasRationalTowers o t)
    (heq : HaveEqualBottoms o t)
    (hagree : ∀ deg deg' : DegreeFamily, IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
      ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ x ∈ D.spinGenerators t, deg D x = deg' D x) :
    ∃ d : ℚ, (∀ d', IsCorrectionTerm o t d' ↔ d' = d) ∧
      ∀ (deg' : {deg : DegreeFamily // IsAbsoluteGrading deg}) (D : AnalyticDiagram o),
        0 < D.genus → ∀ or : D.Orientations, D.HoldsForGenericPath fun J =>
          IsRationalTowerAt or J t ∧ IsBottomIn deg' or J t d := by
  obtain ⟨d, hd⟩ := exists_bottom hY deg hinf heq
  have hall : ∀ (deg' : {deg : DegreeFamily // IsAbsoluteGrading deg}) (D : AnalyticDiagram o),
      0 < D.genus → ∀ or : D.Orientations, D.HoldsForGenericPath fun J =>
        IsRationalTowerAt or J t ∧ IsBottomIn deg' or J t d := fun deg' D hg or =>
    AnalyticDiagram.holdsForGenericPath_mono (hd D hg or) fun J hJ =>
      ⟨hJ.1, hJ.2.congr (hagree _ _ deg.2 deg'.2 D hg)⟩
  refine ⟨d, fun d' => ⟨fun h => ?_, ?_⟩, hall⟩
  · obtain ⟨⟨D, hD⟩, h⟩ := ((CorrectionTerm.isCorrectionTerm_iff_forall hY).1 h).2 deg
    obtain ⟨or⟩ := D.nonempty_orientations
    obtain ⟨J, h', hQ, h⟩ := FlavourLevels.exists_path_and D (h D hD or) (hall deg D hD.1 or)
    exact isBottomIn_unique hY deg hQ h' h
  · rintro rfl
    have : ConnectedSpace Y := hY.2.2.2.2.1
    obtain ⟨D, hg, hadm⟩ := RationalGrading.exists_diagram o hY
    exact (CorrectionTerm.isCorrectionTerm_iff_forall hY).2 ⟨⟨deg.1, deg.2⟩, fun deg' =>
      ⟨⟨D, hg, hadm _ t⟩, fun D hD or =>
        AnalyticDiagram.holdsForGenericPath_mono (hall deg' D hD.1 or) fun _ h => h.2⟩⟩

/-- **One bottom is enough**: when gradings agree, the bottom in one grading, one diagram and one
system of orientations is the correction term. -/
theorem isCorrectionTerm_of_bottom (hinf : HasRationalTowers o t)
    (heq : HaveEqualBottoms o t)
    (hagree : ∀ deg deg' : DegreeFamily, IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
      ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ x ∈ D.spinGenerators t, deg D x = deg' D x)
    {D : AnalyticDiagram o} (hg : 0 < D.genus) {or : D.Orientations} {d : ℚ}
    (hd : D.HoldsForGenericPath fun J => IsBottomIn deg or J t d) : IsCorrectionTerm o t d := by
  obtain ⟨d₀, hiff, hall⟩ := existsUnique_isCorrectionTerm hY deg hinf heq hagree
  obtain ⟨J, h, hQ, h₀⟩ := FlavourLevels.exists_path_and D hd (hall deg D hg or)
  exact (hiff d).2 (isBottomIn_unique hY deg hQ h h₀)

end FurtherProofs.DInvariant.FloerTheory

end
