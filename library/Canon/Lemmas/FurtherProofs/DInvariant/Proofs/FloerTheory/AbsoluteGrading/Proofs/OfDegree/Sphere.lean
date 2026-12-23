import Canon.Lemmas.FloerTheory.CorrectionTerm.SingleGenerator
import Canon.Lemmas.FloerTheory.CorrectionTermTests.SphereOrientation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Invariant.Proofs.Clause
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Proofs.SphereValue

/-!
# The bottom of the three-sphere

A family of degrees that is a degree kept by the moves and that puts the generator of a genus one
diagram with one generator in degree zero puts the bottom of `HF⁺(S³)` in degree zero: by
invariance every diagram has the degrees of the standard one.

## Main definitions

* `FloerTheory.AbsoluteGrading.HasSingleGeneratorValue δ`: the value at one generator in genus one.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.holdsForGenericPath_hasPlusBottomZero`: the
  bottom is in degree zero. -/

open scoped Manifold ContDiff Polynomial

open Set Metric Function HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory _root_.FloerTheory.AbsoluteGrading

/-- The generator of a diagram of genus one with one basepoint and one generator has degree
zero, if it has torsion. -/
def HasSingleGeneratorValue (δ : PointedDegree) : Prop :=
  ∀ E : PointedDiagram, E.k = 1 → E.d = 1 → Subsingleton E.Generator →
    ∀ x, IsTorsionAt E x → δ E x = 0

/-- **The bottom of `HF⁺(S³)` is in degree zero.** -/
theorem holdsForGenericPath_hasPlusBottomZero {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (hval : HasSingleGeneratorValue δ) {deg : DegreeFamily}
    (hdeg : ∀ {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1),
      ∀ x, IsTorsionAt (pointed D hd) x → deg D x = δ (pointed D hd) x)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hg : 0 < D.genus) (hD : D.IsAdmissibleFor .plus s) :
    D.HoldsForGenericPath fun J : D.StructurePath => HasPlusBottomZero deg D s J := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  obtain ⟨Φ, hΦ⟩ := CorrectionTermTests.exists_preserves_sphereOrientation o
  obtain ⟨s₁, hs₁⟩ := exists_isCarriedBy Φ s
  obtain ⟨D₁, hD₁, _⟩ := exists_diagram_threeSphere
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd₁ : 0 < D₁.genus + 1 - 1 := by omega
  obtain ⟨x₁, hx₁⟩ := SpinClass.spinGenerators_nonempty D₁ hS (by omega) s₁
  have ht₁ := hasTorsionChernClass_of_isRationalHomologySphere (Manifold.sphereOrientation 3) hS s₁
  have hgr := isGradedSet_spinGenerators ht₁ D₁ hd₁
  obtain ⟨M, a, hM⟩ := exists_isLiftedGrading_of_isGradedSet hδ ht₁ (hdeg D₁ hd₁) hgr
  have h0 := gradingIndeterminacy_eq_zero_of_isGradedSet hgr
  let _ : Unique (D₁.spinGenerators s₁) :=
    { default := ⟨x₁, hx₁⟩, uniq := fun u => Subtype.ext (Subsingleton.elim _ _) }
  have hzero : (M x₁ : ℚ) + a = 0 := by
    rw [← hM.2 x₁ hx₁, hdeg D₁ hd₁ x₁ (hgr.isTorsionAt hx₁)]
    exact hval (pointed D₁ hd₁) rfl (show D₁.genus + 1 - 1 = 1 by omega) ‹_› x₁
      (hgr.isTorsionAt hx₁)
  refine AnalyticDiagram.holdsForGenericPath_mono
    (holdsForGenericPath_exists_equiv_hasPlusDegree_iff hδ hΦ hs₁
      (hasTorsionChernClass_of_isRationalHomologySphere _ hS s) D D₁ hd hd₁ (hdeg D hd)
      (hdeg D₁ hd₁) hD (RationalGrading.isAdmissibleFor hS D₁ .plus s₁)) fun J hJ => ?_
  obtain ⟨J₁, φ, hφ⟩ := FlavourLevels.exists_path D₁ hJ
  have hleast := isLeast_degrees_of_unique (GradedTower.isGradedBy_levelCount J₁ hM.1 h0) a
  unfold HasPlusBottomZero
  convert hleast using 1
  · ext q
    constructor
    · rintro ⟨h, hne, hq⟩
      obtain ⟨k, hk, hqk⟩ := (hasPlusDegree_iff h0 hx₁ hM q (φ h)).1 ((hφ q h hne).1 hq)
      exact ⟨k, φ h, hk, fun e => hne (φ.map_eq_zero_iff.1 e), hqk⟩
    · rintro ⟨k, g, hk, hne, rfl⟩
      have hne' : φ.symm g ≠ 0 := fun e => hne (φ.symm.map_eq_zero_iff.1 e)
      refine ⟨φ.symm g, hne', (hφ _ _ hne').2 ?_⟩
      exact (congrArg (HasPlusDegree deg D₁ s₁ J₁ _) (φ.apply_symm_apply g)).mpr
        ((hasPlusDegree_iff h0 hx₁ hM _ g).2 ⟨k, hk, rfl⟩)
  · exact hzero.symm

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
