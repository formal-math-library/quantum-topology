/-
Lemmas only: the bottom of the integral tower from the ungraded invariance of plus homology.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.IntegralBottom
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.SignedLevels
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.TowerBottoms
import Canon.Lemmas.FloerTheory.CorrectionTerm.TowerOffset
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.ConstantDomain
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.EquivalentHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.TorsorAlgebra
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.JoinedOfClass
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths

/-!
# The bottom of the integral tower is invariant

On rational homology spheres let a diffeomorphism carry a structure to another.  If for generic
paths the modules `HF⁺` over `ℤ[U]` are isomorphic, no degrees asked, and `HF^∞` is one rational
tower, then the bottom of the integral tower is the same on both sides in every
absolute grading: the bottom modulo two is, by the invariance clause of the grading, and the
offset of the two bottoms is intrinsic to the module.  All systems of orientations of such a
manifold are equivalent, so any two of them may be compared.

Route: this replaces the invariance of the integral absolute grading, Theorem 7.1 of Ozsváth and
Szabó's paper on absolute gradings, in the definition of the correction term.

## Main results

* `FloerTheory.CorrectionTerm.areEquivalent_of_isRationalHomologySphere`: one class of systems.
* `FloerTheory.CorrectionTerm.holdsForGenericPath_isBottomIn_congr`: the bottoms agree.
* `FloerTheory.CorrectionTerm.holdsForGenericPath_plusHomology_equiv_of_matching`: all systems.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.CorrectionTerm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

omit [CompactSpace Y] in
/-- **On a rational homology sphere any two systems of orientations are equivalent.** -/
theorem areEquivalent_of_isRationalHomologySphere
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (or or₂ : D.Orientations) (G : Set D.Generator) : D.AreEquivalent or or₂ G := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Nonempty D.Surface := ⟨D.basepoint⟩
  intro x _ φ J r b _ hJ hr hb
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
  have hper := Orientation.isPeriodicDomain_domain D hf
  have hb' : range (AnalyticBridge.pointed D hd).w = {D.basepoint} := range_const
  rw [← hb'] at hper
  have h1 := Orientation.hasSignRatio_one_of_constant_domain D hg or or₂ φ f (f D.basepoint) hf
    fun p hp => sub_eq_zero.1 (RationalGrading.periodic_null hY D hd _ hper p
      (fun h => hp (by simpa [curveUnion, Manifold3.circleSet] using h)))
  have h := h1 J r hJ hr b hb
  rw [Units.val_one, one_mul] at h
  exact h.symm

/-- **The bottoms at two paths agree**, given there the square zero and the reductions, one tower,
isomorphic plus homology and the invariance of the grading modulo two. -/
theorem isBottomIn_eq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y')
    {t : Manifold.VectorFieldClass (𝓡 3) Y} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (deg : {deg : DegreeFamily // IsAbsoluteGrading deg}) {D : AnalyticDiagram o}
    {D' : AnalyticDiagram o'} (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    {or : D.Orientations} {or' : D'.Orientations} {J : D.StructurePath} {J' : D'.StructurePath}
    (hJ : (∀ v, levelDifferential (integralCoefficients or J (D.spinGenerators t))
          Flavour.infinity.levels
          (levelDifferential (integralCoefficients or J (D.spinGenerators t))
            Flavour.infinity.levels v) = 0) ∧
      castTwo (integralCoefficients or J (D.spinGenerators t)) =
        fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
    (hJ' : (∀ v, levelDifferential (integralCoefficients or' J' (D'.spinGenerators t'))
          Flavour.infinity.levels
          (levelDifferential (integralCoefficients or' J' (D'.spinGenerators t'))
            Flavour.infinity.levels v) = 0) ∧
      castTwo (integralCoefficients or' J' (D'.spinGenerators t')) =
        fun x y : D'.spinGenerators t' => levelCount SymmetricProductSpace.mk (range ∘ D'.lower)
          (range ∘ D'.upper) D'.basepoint J' (x.1 : D'.SymProduct) (y.1 : D'.SymProduct))
    (hQ : IsRationalTowerAt or J t) (hQ' : IsRationalTowerAt or' J' t')
    (φ : plusHomology or J (D.spinGenerators t) ≃ₗ[ℤ[X]]
      plusHomology or' J' (D'.spinGenerators t'))
    (htwo : ∀ M : D.Generator → ℤ, D.IsRelativeGrading (D.spinGenerators t) M → ∀ a : ℚ,
      ∃! d, IsLevelTowerBottom (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
        (y.1 : D.SymProduct)) (fun x => M x) a d)
    (htwo' : ∀ M : D'.Generator → ℤ, D'.IsRelativeGrading (D'.spinGenerators t') M → ∀ a : ℚ,
      ∃! d, IsLevelTowerBottom (fun x y : D'.spinGenerators t' =>
        levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
        (x.1 : D'.SymProduct) (y.1 : D'.SymProduct)) (fun x => M x) a d)
    (hdeg : HasDegreeEquiv deg.1 D t J deg.1 D' t' J') {d d' : ℚ}
    (hd : IsBottomIn deg or J t d) (hd' : IsBottomIn deg or' J' t' d') : d = d' := by
  obtain ⟨-, ⟨M, hM, h0⟩, a, hMa, hbot⟩ := hd
  obtain ⟨-, ⟨M', hM', h0'⟩, a', hMa', hbot'⟩ := hd'
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  obtain ⟨d₂, hd₂, -⟩ := htwo M hM a
  obtain ⟨d₂', hd₂', -⟩ := htwo' M' hM' a'
  obtain rfl : d₂ = d₂' := HasTowerBottom.congr hY hY' hg hg' hdeg
      ⟨M, a, hMa, hd₂⟩ ⟨M', a', hMa', hd₂'⟩
  exact bottom_eq_of_equiv (GradedTower.isGradedBy_integralCoefficients or J hM h0)
    (GradedTower.isGradedBy_integralCoefficients or' J' hM' h0') hJ.1 hJ'.1 (hQ M hM) (hQ' M' hM') φ
    hbot hbot' (hJ.2.symm ▸ hd₂) (hJ'.2.symm ▸ hd₂')

/-- **The bottom of the integral tower is invariant.**  The two hypotheses on generic paths are
one rational tower in `HF^∞` and isomorphic `HF⁺`, over the integers and with no degrees. -/
theorem holdsForGenericPath_isBottomIn_congr [ConnectedSpace Y] [ConnectedSpace Y']
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y')
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) {t : Manifold.VectorFieldClass (𝓡 3) Y}
    {t' : Manifold.VectorFieldClass (𝓡 3) Y'} (hs : IsCarriedBy Φ t t')
    (deg : {deg : DegreeFamily // IsAbsoluteGrading deg}) (D : AnalyticDiagram o)
    (D' : AnalyticDiagram o') (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    (or : D.Orientations) (or' : D'.Orientations)
    (hinf : D.HoldsForGenericPath fun J => IsRationalTowerAt or J t)
    (hinf' : D'.HoldsForGenericPath fun J' => IsRationalTowerAt or' J' t')
    (hiso : D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
      Nonempty (plusHomology or J (D.spinGenerators t) ≃ₗ[ℤ[X]]
        plusHomology or' J' (D'.spinGenerators t'))) :
    D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
      ∀ d d' : ℚ, IsBottomIn deg or J t d → IsBottomIn deg or' J' t' d' → d = d' := by
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  have hinv := deg.2.invariant Φ t t' D D' hΦ hs htt hg hg'
    (RationalGrading.isAdmissibleFor hY D .plus t) (RationalGrading.isAdmissibleFor hY' D' .plus t')
  have hone := holdsForGenericPath_existsUnique_bottom hY D hg t
  have hone' := holdsForGenericPath_existsUnique_bottom hY' D' hg' t'
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticDiagram.holdsForGenericPath_and (holdsForGenericPath_signedLevels hY hg t) hone)
    (AnalyticDiagram.holdsForGenericPath_and hinf
      (AnalyticDiagram.holdsForGenericPath_and hiso hinv))) fun J ⟨⟨hJ, h2⟩, ⟨hQ, hiso, hdeg⟩⟩ => ?_
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticDiagram.holdsForGenericPath_and (holdsForGenericPath_signedLevels hY' hg' t') hone')
    (AnalyticDiagram.holdsForGenericPath_and hinf'
      (AnalyticDiagram.holdsForGenericPath_and hiso hdeg)))
    fun J' ⟨⟨hJ', h2'⟩, ⟨hQ', ⟨φ⟩, hdeg⟩⟩ d d' hd hd' => ?_
  exact isBottomIn_eq hY hY' deg hg hg' (hJ or) (hJ' or') hQ hQ' φ h2 h2' hdeg hd hd'

omit [CompactSpace Y] in
/-- **One matching serves all systems.**  An isomorphism of `HF⁺` for one matching of the systems
of two rational homology spheres gives one for every pair of systems. -/
theorem holdsForGenericPath_plusHomology_equiv_of_matching
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y')
    {t : Manifold.VectorFieldClass (𝓡 3) Y} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} (hg' : 0 < D'.genus)
    (m : D.Orientations → D'.Orientations)
    (hm : D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' => ∀ or : D.Orientations,
      Nonempty (plusHomology or J (D.spinGenerators t) ≃ₗ[ℤ[X]]
        plusHomology (m or) J' (D'.spinGenerators t')))
    (or : D.Orientations) (or' : D'.Orientations) :
    D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
      Nonempty (plusHomology or J (D.spinGenerators t) ≃ₗ[ℤ[X]]
        plusHomology or' J' (D'.spinGenerators t')) := by
  refine AnalyticDiagram.holdsForGenericPath_mono hm fun J hJ =>
    AnalyticDiagram.holdsForGenericPath_mono hJ fun J' h => ?_
  obtain ⟨φ⟩ := h or
  obtain ⟨ψ⟩ := Orientation.nonempty_integralHomology_equiv_of_areEquivalent D'
    (fun x y φ => Orientation.exists_framed_operator D' hg' φ)
    (fun a b x y φ => Orientation.exists_hasSignRatio_of_analyticDiagram D' hg' a b φ)
    (fun a b x y z φ φ' ε ε' h h' =>
      Orientation.hasSignRatio_juxtapose_of_analyticDiagram D' hg' a b h h')
    (fun a b x φ f c => Orientation.hasSignRatio_one_of_constant_domain D' hg' a b φ f c)
    (fun x hx y hy => SpinClass.joined_of_mem_spinGenerators D' hx hy)
    (areEquivalent_of_isRationalHomologySphere hY' D' hg' (m or) or' _) J' .plus
  exact ⟨φ.trans ψ⟩

end FloerTheory.CorrectionTerm

end
