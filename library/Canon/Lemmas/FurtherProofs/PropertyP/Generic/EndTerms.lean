/-
The terms on a torus end after a given time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndDetection
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.TorusEnds

/-!
# The terms on a torus end after a given time

On a manifold with torus ends the terms on one end after a given time detect the cokernel of the
linearised equation at all solutions, and finitely many of them may be added to the perturbation.

## Main definition

* `FurtherProofs.PropertyP.TorusEnd.terms Φ q T₀`: the terms on the end `Φ` after the time `T₀`.

## Main results

* `FurtherProofs.PropertyP.Slicing.exists_isSlicedBy_addTerms`: finitely many terms.
* `FurtherProofs.PropertyP.SolutionSpace.eq_zero_of_terms`: the terms detect the cokernel.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Function Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ} {r : ℝ}

variable (q) in
/-- The terms on a torus end after the time `T₀`. -/
def TorusEnd.terms (Φ : TorusEnd e G) (T₀ : ℝ) : Set (FiniteTerm I e q) :=
  {R | ∃ a b, T₀ ≤ a ∧ R.1.IsTorusTerm Φ (Icc a b)}

/-- **Finitely many terms** on a torus end may be added to perturbations along slices. -/
theorem Slicing.exists_isSlicedBy_addTerms (S : Slicing G he τ r) {κ : Type} {Φ : κ → TorusEnd e G}
    (hτ : IsTorusTime τ Φ) {k : κ} (hr : 0 ≤ r) {T₀ : ℝ} (hT : r < T₀)
    {F : Finset (FiniteTerm I e q)} (hF : ↑F ⊆ (Φ k).terms q T₀) :
    ∃ (r' : ℝ) (S' : Slicing G he τ r'), r ≤ r' ∧ ∀ P : Perturbation (I := I) e q, P.IsSlicedBy S →
      ∀ w : F → ℝ, (P.addTerms (fun m => m.1.1) w).IsSlicedBy S' := by
  classical
  have hF' : ∀ m ∈ F, ∃ a b, T₀ ≤ a ∧ m.1.IsTorusTerm (Φ k) (Icc a b) := fun m hm => hF hm
  choose! a b ha hR using hF'
  obtain ⟨B, hB⟩ := (F.image b).bddAbove
  have hB' : ∀ m ∈ F, b m ≤ B := fun m hm => hB (Finset.mem_coe.2 (Finset.mem_image_of_mem b hm))
  exact ⟨_, S.withEnds hτ hr hT B, le_max_left _ _, fun P hP w =>
    (hP.withEnds hτ hr hT).addTerms (fun m => (hR m.1 m.2).isSlicedBy hτ hr hT
      (Icc_subset_Icc (ha m.1 m.2) (hB' _ m.2))) w⟩

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] {A₀ : Fin 4 → M → ℍ[ℝ]} {κ ν : Type*}
  [Fintype κ] {Q : κ → Perturbation (I := I) e q} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {P : Λ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}

/-- **The terms on a torus end detect the cokernel** of the linearised equation at all solutions. -/
theorem SolutionSpace.eq_zero_of_terms [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    [Finite ν] {Φ : ν → TorusEnd e G} (hτ : IsEndSystem τ Φ) (hq : HasNoInvariants q) (k : ν)
    (hP : IsPerturbationPath P Q c) (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) {C : ℝ≥0} (ht : IsTwist e q) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {ρ : Λ → ℝ} (T₀ : ℝ)
    (z : SolutionSpace he P A₀) {S : Slicing G he τ r} (hS : (P z.time).IsSlicedBy S)
    (h0 : ρ z.time = 0 → Surjective (z.linearisation hP hN hA₀ ht hC hd))
    {v : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hv : ∀ x, ⟪v, z.linearisation hP hN hA₀ ht hC hd x⟫ = 0)
    (hR : ∀ R ∈ (Φ k).terms q T₀,
      ρ z.time * ⟪v, perturbationForm z.isSolution.isConnection R.2⟫ = 0) : v = 0 := by
  by_cases hρ : ρ z.time = 0
  · obtain ⟨x, rfl⟩ := h0 hρ v
    exact inner_self_eq_zero.1 (hv x)
  have : Nonempty ν := ⟨k⟩
  have hz := z.isSolution.isConnection
  obtain ⟨C₁, hC₁⟩ := hτ.exists_hasGap_of_integrable ht hq hz z.isSolution.integrable
    ⟨r, fun x hx i => by
      have h := z.isSolution.selfDualCurvature_add i x
      rwa [(P z.time).eq_zero i fun hx' => hx.not_ge (hS.le_of_mem x hx'), add_zero] at h⟩
  have hm := z.memLp_deformationPotential hN hA₀
  obtain ⟨K, hK⟩ := z.exists_norm_form_le hA₀
  have h1 : ∀ J, ⟪v, sliceDeriv (P z.time) ht hz hm hC hd 0 J⟫ = 0 := fun J => by
    have h2 : z.linearisation hP hN hA₀ ht hC hd (0, J) =
        sliceDeriv (P z.time) ht hz hm hC hd 0 J := by simp [linearisation, pathDeriv]
    rw [← h2]
    exact hv (0, J)
  obtain ⟨N, hN'⟩ := hN
  exact hτ.toIsTorusTime.eq_zero_of_terms hq k (hτ.isExhaustion he) hN' hK hC₁ z.isSolution hS h1
    fun R hR' => (mul_eq_zero.1 (hR R hR')).resolve_left hρ

end FurtherProofs.PropertyP
