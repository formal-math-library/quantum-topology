/-
Numbers of solutions with insertions on framed four-manifolds with torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TorusSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionSpace

/-!
# Solutions with insertions on manifolds with torus ends

On a manifold with torus ends, the solutions with insertions of the equations of a path are compact
modulo gauge transformations, if there are no solutions at which the conditions cost more than the
loss of charge.

## Main results

* `FurtherProofs.PropertyP.IsEndSystem.exists_tendsto_smul_insertions`: compactness.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] {ν : Type*} [Finite ν] [Nonempty ν]
  {τ : M → ℝ} {Ψ : ν → TorusEnd e G} (hτ : IsEndSystem τ Ψ) [ht : Fact (IsTwist e q)]
  (hq : HasNoInvariants q) {A₀ : Fin 4 → M → ℍ[ℝ]} {κ Λ : Type*} [Fintype κ]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Λ → Perturbation (I := I) e q}
  {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ} (hP : IsPerturbationPath P Q c)
  (hdom : ∀ t, (P t).HasCompactDomain) {R : ℝ} (hPR : ∀ t, (P t).support ⊆ {x | τ x ≤ R})
  (hQR : ∀ m, (Q m).support ⊆ {x | τ x ≤ R})
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ' Φ} {m : ℕ} {F : ι → κ' → Set M} {W : Λ → ι → κ' → M → ℝ}
  {φ : Λ → ι → M → Φ} (hC : C.IsFamily m F W φ)

include hτ hq hP hdom hPR hQR

/-- **Compactness of the solutions with insertions on a manifold with torus ends.** -/
theorem IsEndSystem.exists_tendsto_smul_insertions {K : Set Λ} (hK : IsCompact K)
    {L T : ι → Set M} (hL : ∀ i, IsCompact (L i)) (hLC : ∀ i, L i ⊆ C.domain i)
    (hφ : ∀ t ∈ K, ∀ i, ∀ x ∈ C.domain i, φ t i x = 0 → x ∈ L i)
    (hT : ∀ i k, ∀ x ∈ L i, x ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x) ∈ T i)
    (hTG : ∀ x, {i | ∃ g : G, g • x ∈ T i}.ncard < Nat.card G)
    (hno : ∀ t ∈ K, ∀ (B : Fin 4 → M → ℍ[ℝ]) (J : Finset ι) (x : ι → M), IsSolution he (P t) B →
      (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) →
        (∀ i ∈ J, x i ∈ C.domain i ∧ (C.vary (W t) (φ t)).value q B x i = 0) →
          ∀ z : SolutionSpace he P A₀, charge he z.form + J.card ≤ charge he B + Fintype.card ι)
    (y : ℕ → InsertionSpace he P A₀ hC) (hy : ∀ n, (y n).solution.time ∈ K) :
    ∃ (z : InsertionSpace he P A₀ hC) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
      StrictMono ψ ∧ Tendsto (fun n => g n • y (ψ n)) atTop (𝓝 z) := by
  have hx : ∀ n i, (y n).point i ∈ L i := fun n i => hφ _ (hy n) i _ ((y n).mem_domain i)
    (congrArg Prod.snd (congrFun (y n).value_eq_zero i))
  obtain ⟨z, x', ψ, g, hz, hψ, h⟩ | ⟨t, htK, -, B, J, x', -, -, hB, hb, hJ, h⟩ :=
    hτ.exists_tendsto_or_charge_add_lt hq hP hdom hPR hQR hK hC hL hT hTG
      (fun n => (y n).solution) hy (fun n => (y n).point) hx fun n => (y n).value_eq_zero
  · have h1 : ∀ i, x' i ∈ L i := fun i => (hL i).isClosed.mem_of_tendsto
      (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp h) i) (.of_forall fun n => hx _ i)
    exact ⟨⟨z, x', fun i => hLC i (h1 i), hz⟩, ψ, g, hψ,
      InsertionSpace.isInducing.tendsto_nhds_iff.2 h⟩
  · linarith [h 0, hno t htK B J x' hB hb (fun i hi => ⟨hLC i (hJ i hi).1, (hJ i hi).2⟩)
      (y 0).solution]

end FurtherProofs.PropertyP
