/-
The laws of the comparison of data on a bordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Boundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.ContinuationClass

/-!
# The laws of the comparison of data

Data with unique continuation from the ends of a four-manifold are regular after small changes late
on the ends, and satisfy the boundary formula.  So they can be compared if they are joined by paths
in their own class.  This is so for the data whose terms depend on the slices of the ends.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.comparisonLaws_of_isContinuationClass`: **these data can be
  compared**.
* `FurtherProofs.InstantonKnot.Bordism.Model.comparisonLaws`: sliced data.
-/

open scoped Manifold ContDiff
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ}
  {r' : κ → ℕ} {R : ℝ} (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
include ho₀

/-- **The laws of the comparison** for data with unique continuation from the ends. -/
theorem comparisonLaws_of_isContinuationClass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F}
    {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} (σ : SignSystem W Q o₀ r r')
    (hE : finrank ℝ E = 4) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (h𝒟 : W.IsContinuationClass 𝒟 R) (hQ : Q.IsPathClosed 𝒟) : ComparisonLaws σ 𝒟 where
  isPathClosed := hQ
  number_level_eq hP _ _ hφ hc hφc h1 h0 := IsCoherent.number_level_eq (σ.isCoherent hP)
    hP.toIsCylindrical ho₀ hE hM hφ hc hφc h1 h0
  exists_isRegularTo hP _ _ hU hUc hV hUV _ hk hr := by
    obtain ⟨P, hP, -, ⟨K, hKU, hK, hKP⟩, h⟩ := hP.exists_isRegularTo h𝒟 hM
      (fun e => (Sum.elim N N' e).isRegular) (fun e => (Sum.elim N N' e).exists_detects) hU hUc hV
        hUV hk hr
    exact ⟨_, hP.comp (f := fun l => (l, ((0 : ℕ) + 1 : ℝ)⁻¹)) (by fun_prop), ⟨K, hKU, hK,
      fun l hl => hKP l hl _⟩, h 0⟩

/-- **The laws of the comparison** for sliced data on a bordism. -/
theorem Model.comparisonLaws {X : Bordism N N'} {m : X.Model} {Q : Perturbation m.bundle}
    (hQ : m.ends.IsLate Q.toFun R) (σ : SignSystem m.ends Q o₀ r r') :
    ComparisonLaws σ (m.ends.slicedData R) :=
  comparisonLaws_of_isContinuationClass ho₀ σ (by simp) (fun _ => m.exists_time_pos)
    (QuaternionBundle.Ends.isContinuationClass_slicedData fun _ => m.exists_time_pos)
    (QuaternionBundle.Ends.isPathClosed_slicedData hQ)

end FurtherProofs.InstantonKnot.Bordism
