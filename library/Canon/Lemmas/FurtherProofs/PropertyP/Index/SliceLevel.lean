/-
The levels of connections on the slices with a slice term.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OddPair
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TermGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TrivialSlices

/-!
# The levels of connections on the slices

The level of a connection on the slices of an end is the number of eigenvalues of the linearised
slice equation which cross zero on a path to this connection, less twice its Chern-Simons function.
It does not change under gauge transformations.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.HasNoKernel S ht hβ`: the operator on the slices at `β` with
  the term `S` has no kernel.
* `FurtherProofs.PropertyP.SliceTerm.level S ht K hβ`: the level of `β`.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.HasNoKernel.gaugeTransform`,
  `FurtherProofs.PropertyP.SliceTerm.level_gaugeTransform`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.SliceTerm

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame chernSimons)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {g : N → ℍ[ℝ]}
  {β β' : Fin 3 → N → ℍ[ℝ]} {S : SliceTerm f.isFrame q} {ht : IsTwist f.toFun q}
  {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))}

/-- The operator on the slices at the connection `β`, with the term `S`, has no kernel. -/
def HasNoKernel (S : SliceTerm f.isFrame q) (ht : IsTwist f.toFun q)
    (hβ : IsConnection (𝓡 3) q β) : Prop :=
  Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
    (sliceOperator ht f.isFrame) (connectionTerm ht f.isFrame hβ + S.operator hβ))

variable (S ht K) in
/-- **The level of a connection**: the flow on the slices from the operator with the term `K`, less
twice the Chern-Simons function. -/
def level (hβ : IsConnection (𝓡 3) q β) : ℝ :=
  boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame) K
    (connectionTerm ht f.isFrame hβ + S.operator hβ) - 2 * chernSimons f β

/-- Gauge transformations carry the operators on the slices along. -/
theorem HasNoKernel.gaugeTransform {hβ : IsConnection (𝓡 3) q β} (h : S.HasNoKernel ht hβ)
    (hg : g ∈ gaugeGroup (𝓡 3) q) (hβ' : IsConnection (𝓡 3) q β')
    (hββ' : β' = gaugeTransform f.toFun g β) : S.HasNoKernel ht hβ' := by
  obtain ⟨U, hU, hi⟩ := exists_intertwines_gaugeTransform ht ⟨hg.1, hg.2.1⟩
    (fun c x => .inl (hg.2.2 c x)) hβ' hβ hββ'
  have h1 := injective_perturbed_of_intertwines (intertwines_perturbed_add hi
    (operator_conjugation ht S hg hβ hβ' hββ' hU))
      (compactResolvent_sliceOperator ht f.isFrame).injective h
  exact fun u v huv => h1 (congrArg (· + 0) huv)

/-- **Gauge transformations do not change the level.** -/
theorem level_gaugeTransform [IsKleinFour G] (hK : K ∈ symmOps _) (hg : g ∈ gaugeGroup (𝓡 3) q)
    (hβ : IsConnection (𝓡 3) q β) (hβ' : IsConnection (𝓡 3) q β')
    (hββ' : β' = gaugeTransform f.toFun g β) : S.level ht K hβ' = S.level ht K hβ := by
  obtain ⟨a, b, p, p', hp⟩ := ht.exists_isOddPair
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have hs : ∀ {γ : Fin 3 → N → ℍ[ℝ]} (hγ : IsConnection (𝓡 3) q γ),
      connectionTerm ht f.isFrame hγ + S.operator hγ ∈ symmOps _ := fun hγ =>
    add_mem_symmOps (connectionTerm_mem_symmOps ht f.isFrame hγ) (operator_mem_symmOps ht hγ)
  have h1 := boundedFlow_add (compactResolvent_sliceOperator ht f.isFrame) hK (hs hβ) (hs hβ')
  have h2 := boundedFlow_gaugeTransform ht hp S hg hβ hβ' hββ'
  rw [level, level, ← h1]
  push_cast
  linarith

end FurtherProofs.PropertyP.SliceTerm
