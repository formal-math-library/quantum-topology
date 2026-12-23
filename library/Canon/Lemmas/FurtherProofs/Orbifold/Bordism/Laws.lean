/-
The laws of the comparison of data on a bordism over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Comparison
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ContinuationClass

/-!
# The laws of the comparison of data over orbifolds

Data with unique continuation from the ends of a four-orbifold are regular after small changes late
on the ends, and satisfy the boundary formula.  So they can be compared if they are joined by paths
in their own class.  This is so for the data whose terms depend on the slices of the ends.

## Main results

* `FurtherProofs.Orbifold.Bordism.comparisonLaws_of_isContinuationClass`: **these data can be
  compared**.
* `FurtherProofs.Orbifold.Bordism.Model.comparisonLaws`: sliced data.
-/

open scoped Manifold ContDiff
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {r : ι → ℕ} {r' : κ → ℕ} {R : ℝ}

/-- **The laws of the comparison** for data with unique continuation from the ends. -/
theorem comparisonLaws_of_isContinuationClass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T}
    {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F}
    {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} (σ : SignSystem W Q r r') {ν : ℕ}
    (hM : HasIndexStep ν I M) (hν : 1 < ν)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (h𝒟 : W.IsContinuationClass 𝒟 R) (hQ : Q.IsPathClosed 𝒟) : ComparisonLaws σ 𝒟 where
  isPathClosed := hQ
  number_level_eq hP _ _ hφ hc hφc h1 h0 := IsCoherent.number_level_eq (σ.isCoherent hP)
    hP.toIsCylindrical hM hν hW hφ hc hφc h1 h0
  exists_isRegularTo hP _ _ hU hUc hV hUV _ hk hr := by
    have := OrbifoldSpace.sigmaCompactSpace_quotient I M
    obtain ⟨P, hP, -, ⟨K, hKU, hK, hKP⟩, h⟩ := hP.exists_isRegularTo h𝒟
      (fun U hU => hW U (isClopenOnStrata hU)) (fun e => (Sum.elim N N' e).isRegular)
        (fun e => (Sum.elim N N' e).exists_detects) hU hUc hV hUV hk hr
    exact ⟨_, hP.comp (f := fun l => (l, ((0 : ℕ) + 1 : ℝ)⁻¹)) (by fun_prop), ⟨K, hKU, hK,
      fun l hl => hKP l hl _⟩, h 0⟩

/-- **The laws of the comparison** for sliced data on a bordism. -/
theorem Model.comparisonLaws {X : Bordism N N'} {m : X.Model} {Q : Perturbation m.bundle}
    (hQ : m.ends.IsLate Q.toFun R) (σ : SignSystem m.ends Q r r') :
    ComparisonLaws σ (m.ends.slicedData R) :=
  comparisonLaws_of_isContinuationClass σ X.isLocallyDouble.hasIndexStep (by norm_num)
    (fun _ => m.exists_time_pos) (QuaternionBundle.Ends.isContinuationClass_slicedData
      fun _ h => m.exists_time_pos (isClopenOnStrata h))
    (QuaternionBundle.Ends.isPathClosed_slicedData hQ)

end FurtherProofs.Orbifold.Bordism
