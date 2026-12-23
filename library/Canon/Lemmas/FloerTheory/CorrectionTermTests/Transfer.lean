/-
Lemmas only: the correction term over the field with two elements is read alike on all diagrams.
-/
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Choice
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.HeegaardFloer.PlusDegree
import Canon.Lemmas.HeegaardFloer.TowerImage
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Transfer.Basic

/-!
# One reading on all diagrams

An absolute grading is a grading of `HF⁺`: between two diagrams some isomorphism keeps the
degrees.  It carries the bottom of the tower modulo two, as the image of `π` consists of the
classes that all powers of `U` divide.  So the number read on one diagram is read on every other
one whose relative grading is by the integers, also across orientation preserving
diffeomorphisms.  No indeterminacy is asked of the first diagram: a non-zero class of one degree
has only one degree on the second, so the first has none.

## Main results

* `FloerTheory.CorrectionTermTests.readsModTwo_of_degreeEquiv`: the number read is carried.
* `FloerTheory.CorrectionTermTests.holdsForGenericPath_readsModTwo_of_diffeomorph`: the same for
  generic paths.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.CorrectionTermTests

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}

/-- The number `d` is read at `J` over the field with two elements, in a lift of `deg`. -/
abbrev ReadsModTwo (deg : DegreeFamily) (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (J : D.StructurePath) (d : ℚ) : Prop :=
  ∃ (M : D.Generator → ℤ) (a : ℚ), IsLiftedGrading deg D t M a ∧
    IsTowerBottomModTwo
      (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
      (fun x => M x) a d

/-- **An isomorphism of `HF⁺` that keeps the degrees carries the reading**, to a diagram whose
relative grading is by the integers. -/
theorem readsModTwo_of_degreeEquiv {deg deg' : DegreeFamily} {D : AnalyticDiagram o}
    {D' : AnalyticDiagram o'} {J : D.StructurePath} {J' : D'.StructurePath} {d : ℚ}
    (hiso : HasDegreeEquiv deg D t J deg' D' t' J')
    (h0' : D'.gradingIndeterminacy (D'.spinGenerators t') = 0) {M' : D'.Generator → ℤ} {a' : ℚ}
    (hM' : IsLiftedGrading deg' D' t' M' a') (hd : ReadsModTwo deg D t J d) :
    ReadsModTwo deg' D' t' J' d := by
  obtain ⟨φ, hφ⟩ := hiso
  obtain ⟨M, a, hM, hb⟩ := hd
  obtain ⟨x₀, hx₀⟩ := (nonempty_of_levelTowerBottom hb).some
  obtain ⟨⟨k, g, hg, -, hne, -⟩, -⟩ := id hb
  have hg0 : g ≠ 0 := fun h => hne 1 one_ne_zero (by rw [h, smul_zero])
  have hφ0 : φ g ≠ 0 := fun h => hg0 (φ.map_eq_zero_iff.1 h)
  obtain ⟨y₀, hy₀⟩ : (D'.spinGenerators t').Nonempty := by
    by_contra hG
    exact hφ0 (@eq_zero_of_isEmpty _ _ _ _
      (isEmpty_coe_sort.2 (not_nonempty_iff_eq_empty.1 hG)) _ (φ g))
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  have H' := GradedTower.isGradedBy_levelCount J' hM'.1 h0'
  have h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0 := by
    set δ := D.gradingIndeterminacy (D.spinGenerators t) with hδ
    have hdeg : ∀ j : ℤ, ∃ k' : ℤ, φ g ∈ levelPlusPiece
        (fun x y : D'.spinGenerators t' => levelCount SymmetricProductSpace.mk (range ∘ D'.lower)
          (range ∘ D'.upper) D'.basepoint J' (x.1 : D'.SymProduct) (y.1 : D'.SymProduct))
        (fun x => M' x) k' ∧ (k : ℚ) + j * δ + a = k' + a' := fun j => by
      refine (hasPlusDegree_iff h0' hy₀ hM' _ _).1 ((hφ _ g).1
        ⟨M, a, k + j * δ, hM, ?_, by push_cast; ring⟩)
      refine AddSubgroup.closure_mono ?_ hg
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨v, Finsupp.supported_mono (fun p (hp : levelDegree _ p = k) => ?_) hv, rfl⟩
      simp only [levelResidue, mem_ofPred_eq, hp, ← hδ, Int.add_mul_emod_self_right]
    obtain ⟨k₁, hk₁, e₁⟩ := hdeg 0
    obtain ⟨k₂, hk₂, e₂⟩ := hdeg 1
    by_contra hne0
    have hk : k₁ ≠ k₂ := fun e => hne0 (by
      have : (δ : ℚ) = 0 := by rw [e] at e₁; push_cast at e₁ e₂; linarith
      exact_mod_cast this)
    exact hφ0 (AddSubgroup.disjoint_def.1 ((GradedTower.isInternal_piece H'
      Flavour.plus).addSubgroup_iSupIndep.pairwiseDisjoint hk) hk₁ hk₂)
  exact ⟨M', a', hM', (GradedTower.isLevelTowerBottom_iff_of_equiv
    (GradedTower.isGradedBy_levelCount J hM.1 h0) H' φ
    (fun g q => ((hasPlusDegree_iff h0 hx₀ hM q g).symm.trans (hφ q g)).trans
      (hasPlusDegree_iff h0' hy₀ hM' q (φ g))) d).1 hb⟩

variable [ConnectedSpace Y] [ConnectedSpace Y']

/-- **Every other diagram reads the same number** for generic paths, also across an orientation
preserving diffeomorphism that carries the structure. -/
theorem holdsForGenericPath_readsModTwo_of_diffeomorph {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (hs : IsCarriedBy Φ t t') (htt : HasTorsionChernClass o t)
    (htt' : HasTorsionChernClass o' t') {D : AnalyticDiagram o}
    (hD : IsCorrectionTermDiagram D t) {D' : AnalyticDiagram o'} (hg' : 0 < D'.genus)
    (hadm' : D'.IsAdmissibleFor .plus t')
    (h0' : D'.gradingIndeterminacy (D'.spinGenerators t') = 0) {d : ℚ}
    (hd : D.HoldsForGenericPath fun J => ReadsModTwo deg D t J d) :
    D'.HoldsForGenericPath fun J' => ReadsModTwo deg D' t' J' d := by
  obtain ⟨M', a', hM'⟩ := hdeg.lifts D' t' hg' htt'
  obtain ⟨J, hJ, hiso⟩ := FlavourLevels.exists_path_and D hd
    (hdeg.invariant Φ t t' D D' hΦ hs htt hD.1 hg' (isAdmissibleFor_plus_of_infinity hD.2) hadm')
  exact holdsForGenericPath_mono hiso fun J' h => readsModTwo_of_degreeEquiv h h0' hM' hJ

end FloerTheory.CorrectionTermTests

end
