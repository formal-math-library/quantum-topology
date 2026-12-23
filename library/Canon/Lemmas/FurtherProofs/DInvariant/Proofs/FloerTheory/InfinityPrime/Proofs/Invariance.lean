import Canon.Lemmas.FloerTheory.InfinityIntegral.PrimeDimensions
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.BottomInvariance
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.FromSteps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.IndependentPaths

/-!
# The folded dimensions modulo all primes

On a rational homology sphere, granted the matchings of the steps between stages at the infinity
flavour, two diagrams have one `HF^∞` over `ℤ[U]` for any systems of orientations.  So the
dimension of the folded homology of a structure modulo a prime is one number, and a generic path
serves all primes at once, as the isomorphism over the integers does.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_sets_integralHomology_equiv`: one
  homology, any flavour.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_classDimensions`: one number for each
  prime.
-/

open scoped Manifold ContDiff Polynomial

open Set Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FloerAnalysis.GradedTower

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **One homology over the integers** for two diagrams of a rational homology sphere and any
systems of orientations, on one generic set of paths for each diagram. -/
theorem exists_sets_integralHomology_equiv (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {f : Flavour}
    (hstep : ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } f t A B →
        HaveMatchedHomologies A B f t)
    {D D' : AnalyticDiagram o} (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    (or : D.Orientations) (or' : D'.Orientations) :
    ∃ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
      D.HoldsForGenericPath P ∧ D'.HoldsForGenericPath P' ∧ ∀ J J', P J → P' J' →
        Nonempty (D.integralHomology or J f (D.spinGenerators t) ≃ₗ[ℤ[X]]
          D'.integralHomology or' J' f (D'.spinGenerators t)) := by
  have hadm := fun E : AnalyticDiagram o => RationalGrading.isAdmissibleFor hY E f t
  refine AnalyticDiagram.exists_sets_of_nested
    (fun J J₀ K K' ⟨a⟩ ⟨b⟩ ⟨c⟩ => ⟨a.trans (b.symm.trans c)⟩) ?_
  obtain ⟨-, -, ⟨m, -, hiso⟩, -⟩ := exists_linearEquiv_homology_of_stageSteps hstep
    (Diffeomorph.refl (𝓡 3) Y ∞) o.preserves_diffeomorph_refl (CorrectionTerm.isCarriedBy_refl t)
        hg hg'
    (hadm D) (hadm D')
  obtain ⟨-, -, -, hequiv⟩ := exists_linearEquiv_homology_of_stageSteps hstep
    (Diffeomorph.refl (𝓡 3) Y ∞) o.preserves_diffeomorph_refl (CorrectionTerm.isCarriedBy_refl t)
        hg' hg'
    (hadm D') (hadm D')
  have hself := hequiv (m or) or'
    (CorrectionTerm.areEquivalent_of_isRationalHomologySphere hY D' hg' (m or) or' _)
  refine AnalyticDiagram.holdsForGenericPath_mono hiso fun J hJ => ?_
  obtain ⟨J₁, ⟨-, ha⟩, hJ₁⟩ := FlavourLevels.exists_path_and D' hJ hself
  obtain ⟨a⟩ := ha or
  exact AnalyticDiagram.holdsForGenericPath_mono hJ₁ fun J' ⟨b⟩ => ⟨a.trans b⟩

/-- **One number for each prime**: at generic paths of every diagram the cycles of the folded
complex of a structure modulo `q` exceed the boundaries by a number of `q` alone, and one path
serves all primes. -/
theorem exists_classDimensions (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hstep : ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } .infinity t A B →
        HaveMatchedHomologies A B .infinity t) :
    ∃ n : ℕ → ℤ, ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations,
      D.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime →
        (finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y k =>
            (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q))) : ℤ) =
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y k =>
            (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q))) + n q := by
  obtain ⟨D₀, hg₀, -⟩ := exists_analyticDiagram_genus_pos o
  obtain ⟨or₀⟩ := D₀.nonempty_orientations
  obtain ⟨P₀, Q₀, hP₀, hQ₀, h₀⟩ := exists_sets_integralHomology_equiv hY hstep hg₀ hg₀ or₀ or₀
  obtain ⟨J₀, ⟨hJ₀P, hJ₀Q⟩, hJ₀⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and
      (AnalyticDiagram.holdsForGenericPath_and hP₀ hQ₀)
      (CorrectionTerm.holdsForGenericPath_signedLevels hY hg₀ t))
  refine ⟨fun q => (finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y k =>
      (integralCoefficients or₀ J₀ (D₀.spinGenerators t) x y k : ZMod q))) : ℤ) -
    finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y k =>
      (integralCoefficients or₀ J₀ (D₀.spinGenerators t) x y k : ZMod q))), fun D hg or => ?_⟩
  obtain ⟨P, P', hP, hP', h⟩ := exists_sets_integralHomology_equiv hY hstep hg₀ hg or₀ or
  obtain ⟨J₁, hJ₁P, hJ₁Q⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hP hQ₀)
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and hP'
    (CorrectionTerm.holdsForGenericPath_signedLevels hY hg t)) fun J ⟨hJP, hJ⟩ q hq => ?_
  have : Fact q.Prime := ⟨hq⟩
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D₀.Generator := AnalyticBridge.finite_generator D₀
  obtain ⟨e₀⟩ := h₀ J₀ J₁ hJ₀P hJ₁Q
  obtain ⟨e⟩ := h J₁ J hJ₁P hJP
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  obtain ⟨M₀, hM₀⟩ := RationalGrading.exists_isRelativeGrading hY D₀ hg₀
  have := finrank_folded_modulo_of_equiv
    (isGradedBy_integralCoefficients or₀ J₀ (hM₀ _)
      (RationalGrading.gradingIndeterminacy_eq_zero hY D₀ hg₀ _))
    (isGradedBy_integralCoefficients or J (hM _)
      (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _))
    (hJ₀ or₀).1 (hJ or).1 (e₀.trans e) q
  linear_combination (norm := (push_cast; ring)) -(congrArg (Nat.cast : ℕ → ℤ) this)

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
