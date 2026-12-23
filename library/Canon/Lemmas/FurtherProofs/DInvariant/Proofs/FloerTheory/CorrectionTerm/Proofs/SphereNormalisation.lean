import Canon.Lemmas.FloerTheory.CorrectionTerm.SingleGenerator
import Canon.Lemmas.FloerTheory.CorrectionTermTests.SphereOrientation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.DegreeAgreement
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.IntegralBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Proofs.SphereValue

/-!
# The three-sphere over the integers

The standard diagram of the three-sphere has one generator, so its `HF⁺` over `ℤ` is the tower
with its bottom in the degree of the generator, and the normalisation of an absolute grading,
stated modulo two, puts the generator in degree zero.  With an isomorphism of `HF⁺` with that of
the standard diagram, every diagram of the sphere has the tower with bottom in degree zero.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.HasSphereInvariance`: `HF⁺` over `ℤ` is one module for the
  diagrams of the sphere.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.isCorrectionTerm_iff_of_diffeomorph`: the
  correction term is carried.
* `FurtherProofs.DInvariant.FloerTheory.sphere_normalisation`: the tower with its bottom in degree
  zero. -/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set Metric HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory

namespace CorrectionTerm

open _root_.FloerTheory.CorrectionTerm (IsBottomIn)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}
  {t : Manifold.VectorFieldClass (𝓡 3) Y} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}

/-- The correction term of the carried structure. -/
theorem isCorrectionTerm_of_diffeomorph (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : IsCarriedBy Φ t t') {d : ℚ}
    (h : IsCorrectionTerm o t d) : IsCorrectionTerm o' t' d := by
  have hY' := isRationalHomologySphere_of_homeomorph Φ.toHomeomorph hY
  obtain ⟨hdeg, h⟩ := (isCorrectionTerm_iff_forall hY).1 h
  refine (isCorrectionTerm_iff_forall hY').2 ⟨hdeg, fun deg => ⟨?_, fun D ⟨hg, hadm⟩ or => ?_⟩⟩
  · obtain ⟨⟨D, hg, hadm⟩, -⟩ := h deg
    exact ⟨pushforwardDiagram D Φ hΦ, hg, isAdmissibleFor_pushforwardDiagram hadm Φ hΦ hs⟩
  · have hΨ := hΦ.diffeomorph_symm
    refine AnalyticDiagram.holdsForGenericPath_mono ((h deg).2 (pushforwardDiagram D Φ.symm hΨ)
      ⟨hg, isAdmissibleFor_pushforwardDiagram hadm Φ.symm hΨ hs.symm⟩ or) fun J hJ => ?_
    simp only [IsBottomIn, IsTowerBottomIn, isLiftedGrading_iff] at hJ
    rw [spinGenerators_pushforwardDiagram D Φ.symm hΨ hs.symm] at hJ
    obtain ⟨⟨-, -, -, hgen⟩, M, a, hMa, hd⟩ := hJ
    exact ⟨⟨hY', hg, hadm, hgen⟩, M, a, ⟨hMa.1, fun x hx =>
      (deg_pushforwardDiagram hY' deg.2 D hg Φ.symm hΨ hs.symm x hx).symm.trans (hMa.2.1 x hx),
      hasTorsionChernClass_of_isRationalHomologySphere o' hY' t'⟩, hd⟩

/-- **The correction term is carried by orientation preserving diffeomorphisms.** -/
theorem isCorrectionTerm_iff_of_diffeomorph (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : IsCarriedBy Φ t t') {d : ℚ} :
    IsCorrectionTerm o t d ↔ IsCorrectionTerm o' t' d :=
  ⟨isCorrectionTerm_of_diffeomorph hY Φ hΦ hs,
    isCorrectionTerm_of_diffeomorph (isRationalHomologySphere_of_homeomorph Φ.toHomeomorph hY)
      Φ.symm hΦ.diffeomorph_symm hs.symm⟩

end CorrectionTerm

/-- Diagrams of positive genus of the three-sphere and structures carried to one another have
isomorphic plus homology over `ℤ` for generic paths and all systems of orientations. -/
def HasSphereInvariance : Prop :=
  ∀ (o o' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (Φ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (s s' : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
    o.Preserves o' Φ → IsCarriedBy Φ s s' →
    ∀ (D : AnalyticDiagram o) (D' : AnalyticDiagram o'), 0 < D.genus → 0 < D'.genus →
      ∀ (or : D.Orientations) (or' : D'.Orientations),
        D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
          Nonempty (plusHomology or J (D.spinGenerators s) ≃ₗ[ℤ[X]]
            plusHomology or' J' (D'.spinGenerators s'))

/-- An absolute grading puts the one generator of a structure of a diagram of the sphere in
degree zero. -/
theorem deg_eq_zero_of_unique {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    [Unique (D.spinGenerators s)] :
    deg D (default : D.spinGenerators s).1 = 0 := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  obtain ⟨M, a, hM⟩ :=
    hdeg.lifts D s hg (hasTorsionChernClass_of_isRationalHomologySphere o hS s)
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hS D hg (D.spinGenerators s)
  obtain ⟨J, hJ⟩ := FlavourLevels.exists_path D
    (hdeg.sphere D s hg (RationalGrading.isAdmissibleFor hS D .plus s))
  have hl : IsLeast {q | ∃ h, h ≠ 0 ∧ HasPlusDegree deg D s J q h}
      ((M (default : D.spinGenerators s).1 : ℚ) + a) := by
    convert isLeast_degrees_of_unique (GradedTower.isGradedBy_levelCount J hM.1 h0) a using 1
    ext q
    constructor
    · rintro ⟨h, hne, hq⟩
      obtain ⟨k, hk, rfl⟩ :=
        (hasPlusDegree_iff h0 (default : D.spinGenerators s).2 hM q h).1 hq
      exact ⟨k, h, hk, hne, rfl⟩
    · rintro ⟨k, g, hk, hne, rfl⟩
      exact ⟨g, hne, (hasPlusDegree_iff h0 (default : D.spinGenerators s).2 hM _ g).2 ⟨k, hk, rfl⟩⟩
  rw [hM.2 _ (default : D.spinGenerators s).2]
  exact hl.unique hJ

/-- **The normalisation on the three-sphere**, from the invariance of `HF⁺` over `ℤ`, the towers of
`HF^∞` and the agreement of bottoms and gradings. -/
theorem sphere_normalisation (hinv : HasSphereInvariance)
    (hinf : ∀ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) t,
        HasRationalTowers o t)
    (heq : ∀ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) t,
        HaveEqualBottoms o t)
    (hagree : ∀ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (t : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (deg deg' : DegreeFamily), IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
      ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ x ∈ D.spinGenerators t, deg D x = deg' D x)
    (deg : DegreeFamily)
    (o₀ : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (D : AnalyticDiagram o₀)
    (t₀ : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hdeg : IsAbsoluteGrading deg) (hg : 0 < D.genus)
    (or : D.Orientations) :
    D.HoldsForGenericPath fun J =>
      Nonempty (plusHomology or J (D.spinGenerators t₀) ≃ₗ[ℤ[X]]
        ℤ[T;T⁻¹] ⧸ Submodule.span ℤ[X] {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹])}) ∧
      ∃ (M : D.Generator → ℤ) (hM : D.IsRelativeGrading (D.spinGenerators t₀) M ∧
          D.gradingIndeterminacy (D.spinGenerators t₀) = 0) (a : ℚ),
        IsLiftedGrading deg D t₀ M a ∧
        IsLeast {q : ℚ | ∃ (k : ℤ) (g : plusHomology or J (D.spinGenerators t₀)),
          g ∈ plusPiece or J (D.spinGenerators t₀) ⟨M, hM⟩ k ∧ g ≠ 0 ∧ q = k + a} 0 := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  obtain ⟨Φ, hΦ⟩ := CorrectionTermTests.exists_preserves_sphereOrientation o₀
  obtain ⟨s, hs⟩ := exists_isCarriedBy Φ t₀
  obtain ⟨D₁, hD₁, _⟩ := exists_diagram_threeSphere
  have hg₁ : 0 < D₁.genus := by omega
  obtain ⟨or₁⟩ := D₁.nonempty_orientations
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  obtain ⟨x₁, hx₁⟩ := SpinClass.spinGenerators_nonempty D₁ hS hg₁ s
  let : Unique (D₁.spinGenerators s) :=
    { default := ⟨x₁, hx₁⟩, uniq := fun u => Subtype.ext (Subsingleton.elim _ _) }
  obtain ⟨d₀, hd₀, hall₀⟩ :=
    existsUnique_isCorrectionTerm hS ⟨deg, hdeg⟩ (hinf o₀ t₀) (heq o₀ t₀) (hagree o₀ t₀)
  obtain ⟨d₁, hd₁, hall₁⟩ := existsUnique_isCorrectionTerm hS ⟨deg, hdeg⟩
    (hinf (Manifold.sphereOrientation 3) s) (heq _ s) (hagree _ s)
  obtain ⟨M₁, a₁, hM₁⟩ := hdeg.lifts D₁ s hg₁
    (hasTorsionChernClass_of_isRationalHomologySphere _ hS s)
  have h₁ : ∀ J₁ : D₁.StructurePath, GradedTower.IsGradedBy
      (integralCoefficients or₁ J₁ (D₁.spinGenerators s)) fun x => M₁ x := fun J₁ =>
    GradedTower.isGradedBy_integralCoefficients or₁ J₁ hM₁.1
      (RationalGrading.gradingIndeterminacy_eq_zero hS D₁ hg₁ _)
  have hzero : d₁ = 0 := by
    obtain ⟨J₁, e, hJ₁⟩ := FlavourLevels.exists_path D₁ (hall₁ ⟨deg, hdeg⟩ D₁ hg₁ or₁)
    have hbot : CorrectionTerm.IsBottomIn ⟨deg, hdeg⟩ or₁ J₁ s 0 := by
      refine ⟨hJ₁.1, ⟨M₁, hM₁.1, RationalGrading.gradingIndeterminacy_eq_zero hS D₁ hg₁ _⟩, a₁, hM₁,
        ?_⟩
      have h := isLevelTowerBottom_of_unique (h₁ J₁) a₁
      rwa [← hM₁.2 _ (default : D₁.spinGenerators s).2, deg_eq_zero_of_unique hdeg D₁ hg₁ s] at h
    exact isBottomIn_unique hS ⟨deg, hdeg⟩ e hJ₁ hbot
  have hd : d₀ = 0 := by
    rw [← hzero]
    exact ((hd₀ d₁).1 ((CorrectionTerm.isCorrectionTerm_iff_of_diffeomorph hS Φ hΦ hs).2
        ((hd₁ d₁).2 rfl))).symm
  refine AnalyticDiagram.holdsForGenericPath_mono (FlavourLevels.holdsForGenericPath_and D
    (hall₀ ⟨deg, hdeg⟩ D hg or) (hinv o₀ _ Φ t₀ s hΦ hs D D₁ hg hg₁ or or₁))
    fun J ⟨⟨_, hb⟩, hiso⟩ => ?_
  obtain ⟨J₁, ⟨φ⟩⟩ := FlavourLevels.exists_path D₁ hiso
  obtain ⟨e₁⟩ := exists_linearEquiv_tower (h₁ J₁)
  obtain ⟨M, a, hM⟩ :=
    hdeg.lifts D t₀ hg (hasTorsionChernClass_of_isRationalHomologySphere o₀ hS t₀)
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hS D hg (D.spinGenerators t₀)
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  refine ⟨⟨φ.trans e₁⟩, M, ⟨hM.1, h0⟩, a, hM, ?_⟩
  rw [← hd]
  exact isLeast_degrees_of_tower (GradedTower.isGradedBy_integralCoefficients or J hM.1 h0)
    (φ.trans e₁) (isLevelTowerBottom_of_isBottomIn hM hb)

end FurtherProofs.DInvariant.FloerTheory

end
