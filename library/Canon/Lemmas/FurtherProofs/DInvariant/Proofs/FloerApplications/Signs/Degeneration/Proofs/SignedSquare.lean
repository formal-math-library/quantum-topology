import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedPairs
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Proofs.OrbitEndDiagram

/-!
# The signed square of a diagram with one basepoint

At a regular path of a diagram with one basepoint, admissible or not, discs of index two of one
class do not bubble unless the class covers the surface once from a generator to itself.  So over
every other class the orbits bound at the broken pairs only, and for every system of orientations
the products of their signs cancel.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.hasSignedPairs_of_isMinusRegular`: the
  cancelling signs.
-/

open scoped Manifold ContDiff ENNReal

open Set HeegaardFloer

open FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

open _root_.FarFloer.Signs.Degeneration

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J)
  (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
  (o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D))

include A hk hp hp' hJ hreg h𝒥

/-- **Cancelling signs at a regular path** of a diagram with one basepoint. -/
theorem hasSignedPairs_of_isMinusRegular : HasSignedPairs D.lower D.upper o J := by
  intro x z χ h2 hχ
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨U, V, hU, hV⟩ := D.exists_dual_circleMaps ⟨0, by omega⟩
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨G, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hS := A.squareInputs hp hp' hJ hreg hk hw
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have : Finite (MinusDifferential.BrokenPair D J χ) := by
    have := finite_composite (fun y => hS.finite x y) (fun y => hS.finite y z)
      (exponent D.lower D.upper w χ)
    exact Finite.of_injective
      (fun t : PairsOver D.lower D.upper J χ =>
        (⟨((pairsOverEquiv χ).symm t).1, (exponent_glue hS _).trans
          (congrArg (exponent D.lower D.upper w) ((pairsOverEquiv χ).symm t).2)⟩ :
          {t : Composable D.lower D.upper J x z //
            exponent D.lower D.upper w t.2.1.1.1 + exponent D.lower D.upper w t.2.2.1.1 =
              exponent D.lower D.upper w χ}))
      fun t t' h => (pairsOverEquiv χ).symm.injective (Subtype.ext (congrArg Subtype.val h :))
  have hreg' := fun a b u hu hne =>
    A.isRegularDisc_of_isMinusRegular (x := a) (y := b) (u := u) hJ hreg hu hne
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x z χ
  have he := T.isClosedEmbedding.isEmbedding
  exact finsum_diskSign_mul_diskSign_eq_zero A he h𝒥 o hp hp' hJ hreg' h2
    (fun u => A.hasChainSubseq_of_domain hp hp' hJ hreg hk
      (fun {_ _} T {_ _ _ _} hu hdom {_} hB {_} hP hbig =>
        A.exists_bubbled_chain_domain hJ T ⟨0, by omega⟩ hU hV hu hdom hB hP hbig) T
      (fun n => (u n).2) (fun _ => h2) (fun _ _ _ _ _ => Iff.rfl) (fun n => hB _ (u n).2)
      (Or.inr ⟨rfl, fun hh => hχ ⟨hh.1, hh.2 0⟩⟩))
    (eventually_isDirectedAt_of_isRegularDisc A he h𝒥 o hp hp' hJ hreg' h2)

end FurtherProofs.DInvariant.FarFloer.Signs.Degeneration
