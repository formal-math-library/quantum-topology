/-
The signature of the trace of a surgery is the signature of the linking matrix.
-/
import Canon.Knot.SurgerySignature
import Canon.Lemmas.FurtherTheory.RhoInvariant.OrdinarySignature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.MatrixSignature
import Canon.Lemmas.Kirby.OrientedTube
import Canon.Lemmas.Kirby.TraceSignature.Classes
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SignaturePointValue
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle

/-!
# The signature of the trace of a surgery

The ball with 2-handles attached along a framed link `L` of the 3-sphere has one signature, and it
is that of the linking matrix of `L`: in terms of the values of relative classes on the discs across
the components, the intersection form is the linking matrix.

## Main results

* `Kirby.IsTwoHandlebody.isSignature_iff_eq_surgerySignature`: the signature of the trace.
-/

open Set Metric AlgebraicTopology QuadraticForm
open FurtherNotions FurtherNotions.QuadraticCorrection
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

section Form

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Trace (attachingMap T) ≃ₜ W}
  {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The values of the real relative classes of degree two on the discs across the tube. -/
def IsTwoHandlebodyData.crossMap (hW : IsTwoHandlebodyData oW T φ b η) :
    relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2 →ₗ[ℝ] Fin m → ℝ :=
  Submodule.liftQ _ (LinearMap.pi fun i => (Manifold.IntersectionForm.chainEval
      (singularChainPush 2 ((ballMap φ).comp (crossDisc T i 2)) discChain)).comp
        (Submodule.subtype _)) fun x hx => LinearMap.mem_ker.2 <| funext fun i =>
    (crossValue_eq_of_sub_mem (x' := 0) hW (by rwa [sub_zero]) i).trans
      (map_zero (Manifold.IntersectionForm.chainEval _))

/-- The intersection form is that of the linking matrix on the values on the discs across the
tube. -/
theorem IsTwoHandlebodyData.eq_comp_crossMap (hW : IsTwoHandlebodyData oW T φ b η)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {z : singularChain W (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oW z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2)}
    (hQ : ∀ x : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2, Q (Submodule.Quotient.mk x) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 x.1 x.1) z) :
    Q = (Matrix.toQuadraticForm' ((L.linkingMatrix fun i =>
      (T.corePair i).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ))).comp hW.crossMap := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [hQ, linearCombination_cochainCup_eq_sum hT hW hz x (mem_relativeCocycles_iff.1 x.2).2,
    QuadraticMap.comp_apply, show hW.crossMap (Submodule.Quotient.mk x) = crossValue φ x.1 from rfl]
  simp only [capValue_eq_sum hT hW, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec,
    Matrix.map_apply, zsmul_eq_mul]

end Form

/-- **The signature of the trace of a surgery.**  The ball with 2-handles attached along a framed
link of the 3-sphere has exactly one signature, which is that of the linking matrix of the link. -/
theorem IsTwoHandlebody.isSignature_iff_eq_surgerySignature {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {W : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
    {o : Manifold.Orientation (𝓡∂ 4) W} (h : IsTwoHandlebody L W o) {s : ℤ} :
    Manifold.IsSignature 1 o s ↔ s = L.surgerySignature := by
  have := h.1
  obtain ⟨T, hT, hlk, φ, g, η, hW⟩ := h.exists_preservesOrientation
  have := (SpinSurface.isHandleMaps hW).compactSpace
  have := (SpinSurface.isHandleMaps hW).t2Space
  have hfin : FiniteDimensional ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) (1 + 1)) := by
    have : SecondCountableTopology (EuclideanHalfSpace 4) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact FurtherTheory.Rho.finiteDimensional_relativeCohomology_boundary
      TopManifold.IsTopologicalManifold.of_chartedSpace 1
  have key : ∀ {z : singularChain W (2 + 2)} (_ : Manifold.IsFundamentalCycle o z)
      {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2)},
      (∀ x : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2, Q (Submodule.Quotient.mk x) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 x.1 x.1) z) →
      (sigPos Q : ℤ) - sigNeg Q = L.surgerySignature := fun hz Q hQ => by
    rw [hW.eq_comp_crossMap hT hz hQ]
    refine (Goeritz.sig_comp_of_surjective _ _ fun a => ?_).trans ?_
    · obtain ⟨x, hx⟩ := hW.exists_relativeCocycle hT a
      exact ⟨Submodule.Quotient.mk x, hx⟩
    · rw [← FloerTheory.AbsoluteGrading.signature_eq_sig_toQuadraticForm'
        ((L.toLink.linkingMatrix_isSymm _).map _)]
      simp only [hlk]
      rfl
  rw [Manifold.isSignature_iff_exists_sigPos_sub_sigNeg]
  constructor
  · rintro ⟨z, Q, hz, hQ, rfl⟩
    exact key hz hQ
  · rintro rfl
    obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) o
    obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2) hz.2.1
    exact ⟨z, Q, hz, hQ, (key hz hQ).symm⟩

end Kirby

end
