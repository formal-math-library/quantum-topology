/-
The sandwich of correction terms for an involution up to homotopy of the complex at a vertex.
-/
import Canon.Lemmas.HeegaardFloer.Proofs.InvolutiveSandwichVertex
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.VertexInfinity

/-!
# Involutions up to homotopy over a rational homology sphere

At a graded vertex over a rational homology sphere the localised homology of `CF⁻` is one tower.  So
every chain map of degree zero whose square is homotopic to the identity has a localised cone of
rank two, and correction terms `d̲ ≤ d ≤ d̄`.

## Main results

* `FurtherProofs.FloerNaturality.exists_correctionTerms`: the ranks and the correction terms.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open HeegaardFloer FloerAnalysis FloerAnalysis.FloerVertex
open KnotFloer (IsHomogeneous)
open FurtherProofs.DInvariant

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass}

private abbrev Λ := Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))

/-- A chain map of degree zero at a graded vertex whose square is homotopic to the identity is a
homotopy involution for an integral lift of the grading, and over a rational homology sphere the
infinity complex has one tower. -/
theorem exists_isHomotopyInvolution (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {deg : DegreeFamily} {n : FloerVertex X Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c)
    {ι : Module.End (ZMod 2) (n.diagram.spinGenerators s × Flavour.minus.levels →₀ ZMod 2)}
    (hι : n.HasDegree deg n 0 ι) (hh : n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id)
    (hc : IsEquivariantChainMap n.chainU n.chainDifferential n.chainU n.chainDifferential ι) :
    ∃ M : n.diagram.spinGenerators s → ℤ, gr = levelResidue 0 M ∧
      GradedTower.IsGradedBy (vertexCounts n) M ∧
      levelDifferential (vertexCounts n) Flavour.infinity.levels ∘ₗ
        levelDifferential (vertexCounts n) Flavour.infinity.levels = 0 ∧
      Nonempty (levelHomology (vertexCounts n) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] Λ) ∧
      Involutive.IsHomotopyInvolution n.chainU n.chainDifferential (levelResidue 0 M) ι := by
  obtain ⟨hsq, he⟩ := InvolutiveCobordism.hasInfinityTower_of_mem (s := s)
    FloerTheory.MirrorDegree.haveInfinityTowers hY n.mem_generic
  obtain ⟨e⟩ : Nonempty (levelHomology (vertexCounts n) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]]
    (ZMod 2)[T;T⁻¹]) := he
  obtain ⟨M, hM, rfl⟩ := h.exists_isLiftedGrading
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have H := GradedTower.isGradedBy_levelCount n.path hM.1
    (RationalGrading.gradingIndeterminacy_eq_zero' hY n.diagram _)
  have hι' : IsHomogeneous (levelDegree fun x : n.diagram.spinGenerators s => M x)
      (levelDegree fun x : n.diagram.spinGenerators s => M x) 0 ι := fun p q hq => by
    have := hι p q hq
    rw [hM.2 _ p.1.2, hM.2 _ q.1.2] at this
    simp only [levelDegree]
    exact_mod_cast (by push_cast; linarith : (((M q.1 : ℤ) + 2 * (q.2 : ℤ) : ℤ) : ℚ) =
      (((M p.1 : ℤ) + 2 * (p.2 : ℤ) + 0 : ℤ) : ℚ))
  have hδgr : IsHomogeneous (levelDegree fun x : n.diagram.spinGenerators s => M x)
      (levelDegree fun x : n.diagram.spinGenerators s => M x) (-1) n.chainDifferential :=
    fun p q hq => by
      have := H.lowersByOne Flavour.minus.levels p q (Finsupp.mem_support_iff.1 hq)
      omega
  obtain ⟨-, -, K, hKU, hK⟩ := hh
  obtain ⟨e'⟩ := InvolutiveCone.nonempty_equiv_localization
  refine ⟨fun x => M x, (InvolutiveCone.levelResidue_zero _).symm, H, LinearMap.ext hsq,
    ⟨e.trans e'⟩, ?_⟩
  rw [InvolutiveCone.levelResidue_zero]
  exact Involutive.LocalMap.isHomotopyInvolution_of_homotopy
    (InvolutiveCone.isHomogeneous_U (G := n.diagram.spinGenerators s) fun x => M x) hδgr hc.1 hc.2
    hι' hKU <| LinearMap.ext fun v => (ZModModule.sub_eq_add ((ι * ι) v) v).symm.trans
      (LinearMap.congr_fun hK v)

/-- **The sandwich for an involution up to homotopy**: over a rational homology sphere the localised
cone has rank two, and `d̲ ≤ d ≤ d̄`. -/
theorem exists_correctionTerms (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {deg : DegreeFamily} {n : FloerVertex X Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c)
    {ι : Module.End (ZMod 2) (n.diagram.spinGenerators s × Flavour.minus.levels →₀ ZMod 2)}
    (hι : n.HasDegree deg n 0 ι) (hh : n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id)
    (hc : IsEquivariantChainMap n.chainU n.chainDifferential n.chainU n.chainDifferential ι) :
    (Module.Free Λ (Involutive.Localized n.chainU n.chainDifferential ι) ∧
      Module.finrank Λ (Involutive.Localized n.chainU n.chainDifferential ι) = 2 ∧
      Module.Free Λ ↥(Involutive.qLocalized n.chainU n.chainDifferential ι) ∧
      Module.finrank Λ ↥(Involutive.qLocalized n.chainU n.chainDifferential ι) = 1 ∧
      Module.Free Λ (Involutive.Localized n.chainU n.chainDifferential ι ⧸
        Involutive.qLocalized n.chainU n.chainDifferential ι) ∧
      Module.finrank Λ (Involutive.Localized n.chainU n.chainDifferential ι ⧸
        Involutive.qLocalized n.chainU n.chainDifferential ι) = 1) ∧
    ∃ dl d du : ℚ,
      Involutive.IsLowerCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) dl ∧
      HeegaardFloer.IsCorrectionTerm n.chainU n.chainDifferential gr (c + 2) d ∧
      Involutive.IsUpperCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) du ∧
      dl ≤ d ∧ d ≤ du := by
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  obtain ⟨M, rfl, H, hsq, he, hinv⟩ := exists_isHomotopyInvolution hY h hι hh hc
  exact InvolutiveCone.sandwich_levels hsq H he hinv (c + 2)

end FurtherProofs.FloerNaturality

end
