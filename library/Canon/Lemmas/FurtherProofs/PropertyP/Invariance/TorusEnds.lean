/-
The signed count of solutions along a regular path on a framed four-manifold with torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BoundedZeros
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.PathCount
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Gap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.TorusEnds

/-!
# Signed counts on manifolds with torus ends

On a manifold with torus ends, on which the perturbations vanish far out, all solutions have a gap,
and zeros of the equation with gauge fixing are smooth and bounded.  So the number of solutions does
not change along a regular path of equations, if the solutions are compact modulo gauge
transformations.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.exists_hasGap`: the gap of solutions.
* `FurtherProofs.PropertyP.SolutionSpace.exists_isSmoothJet`: zeros are smooth and bounded.
* `FurtherProofs.PropertyP.IsEndSystem.solutionCount_eq`: the numbers agree.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {A₀ : Fin 4 → M → ℍ[ℝ]} [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {ν : Type*} [Finite ν] {τ : M → ℝ} {Φ : ν → TorusEnd e G} (hτ : IsEndSystem τ Φ)

namespace SolutionSpace

section Family

variable {Λ : Type*} {P : Λ → Perturbation (I := I) e q} (z : SolutionSpace he P A₀)

include hτ in
/-- **Solutions on a manifold with torus ends have a gap.** -/
theorem exists_hasGap [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] [Nonempty ν]
    (ht : IsTwist e q) (hq : HasNoInvariants q) {R : ℝ}
    (hR : ∀ t, (P t).support ⊆ {x | τ x ≤ R}) : ∃ C, HasGap (I := I) e q z.form C :=
  hτ.exists_hasGap_of_integrable ht hq z.isSolution.isConnection z.isSolution.integrable
    ⟨R, fun x hx i => by
      have h := z.isSolution.selfDualCurvature_add i x
      rwa [(P z.time).eq_zero i fun hx' => hx.not_ge (hR _ hx'), add_zero] at h⟩

end Family

variable {κ : Type*} [Fintype κ] {Q : κ → Perturbation (I := I) e q}
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  {C : ℝ≥0} (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

omit [Finite ν] in
include hτ in
/-- **Zeros of the equation with time are smooth and bounded.** -/
theorem exists_isSmoothJet (hE : finrank ℝ E = 4) (ht : IsTwist e q) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Λ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
    (hP : IsPerturbationPath P Q c) (z : SolutionSpace he P A₀) {s : Λ}
    {J : TwistedJets (twistForm q) imaginaryForms he}
    (h : z.equation hP hN hA₀ ht hC hd (s, J) = 0) :
    ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K := by
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ he
  obtain ⟨w, hw⟩ := z.exists_isSmoothJet_of_equation_eq_zero hP hN hA₀ ht hC hd h hE
    (hτ.isExhaustion he) hS
  exact ⟨w, hw, z.exists_norm_le_of_equation_eq_zero hP hN hA₀ ht hC hd hw h
    (hτ.hasTranslations he) hτ.contMDiff.continuous hτ.isCompact_le⟩

end SolutionSpace

include hτ in
/-- **The number of solutions on a manifold with torus ends** does not change along a regular path
of equations, if the solutions are compact modulo gauge transformations. -/
theorem IsEndSystem.solutionCount_eq [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    [Nonempty ν] (hE : finrank ℝ E = 4) [ht : Fact (IsTwist e q)] (hq : HasNoInvariants q)
    {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) {P : ℝ → Perturbation (I := I) e q} {κ : Type*}
    [Fintype κ] {Q : κ → Perturbation (I := I) e q} {c : κ → ℝ → ℝ} (hP : IsPerturbationPath P Q c)
    (hdom : ∀ t, (P t).HasCompactDomain) {R : ℝ} (hR : ∀ t, (P t).support ⊆ {x | τ x ≤ R})
    (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    {C : ℝ≥0} (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hreg : ∀ z : SolutionSpace he P A₀,
      Invariance.IsRegular (z.linearisation hP hN hA₀ ht.out hC hd))
    {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → SolutionSpace he P A₀, (∀ n, (y n).time ∈ Icc a b) →
      ∃ (z : SolutionSpace he P A₀) (φ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z : SolutionSpace he P A₀, z.time = a ∨ z.time = b →
      IsRegularSolution he (P z.time) z.form) :
    solutionCount (P a) A₀ ht.out hs = solutionCount (P b) A₀ ht.out hs := by
  have hτ' := hτ.isExhaustion he
  obtain ⟨D, hD⟩ := hτ.exists_frameVolume_le he
  obtain ⟨χ, hχ⟩ := hτ'.exists_isSlowCutoff hτ.smul hD
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ he
  exact SolutionSpace.solutionCount_eq hP hN hA₀ hC hd hτ' hχ hS hs hdom
    (fun z => z.exists_hasGap hτ ht.out hq hR) (fun z => ⟨1, one_pos, fun s J _ _ h =>
      z.exists_isSmoothJet hτ hN hA₀ hC hd hE ht.out hP h⟩) hreg hab hcompact hend

end FurtherProofs.PropertyP
