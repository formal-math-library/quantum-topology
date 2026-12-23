/-
Compactness of the solutions on framed four-manifolds with torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EndTube
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InsertionSequence
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietTorusEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.TorusEnds

/-!
# Solutions on manifolds with torus ends

On a manifold with torus ends, the solutions of the equations of a path of perturbations in one
class are compact modulo gauge transformations, if there are no solutions of smaller charge.  So
their number does not change along a regular path.  With insertions, a sequence of solutions has a
convergent subsequence or a limit which loses more charge than conditions.

## Main results

* `FurtherProofs.PropertyP.IsEndSystem.exists_tendsto_smul`: compactness.
* `FurtherProofs.PropertyP.IsEndSystem.exists_isClose_or_charge_add_lt`,
  `FurtherProofs.PropertyP.IsEndSystem.exists_tendsto_or_charge_add_lt`: compactness with
  insertions, for all solutions and for those of one class.
* `FurtherProofs.PropertyP.IsEndSystem.solutionCount_eq_of_charge_le`: the numbers agree.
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
  {τ : M → ℝ} {Φ : ν → TorusEnd e G} (hτ : IsEndSystem τ Φ) [ht : Fact (IsTwist e q)]
  {A₀ : Fin 4 → M → ℍ[ℝ]} {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

include hτ

omit [Fintype G] [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] [Nonempty ν] in
/-- Manifolds with torus ends have bounded geometry. -/
private theorem IsEndSystem.exists_bounds (he : IsLocalFrameOn I E₄ ∞ e univ) :
    ∃ (χ : ℕ → M → ℝ) (N : ℝ) (C : ℝ≥0), IsSlowCutoff e G χ ∧
      (∀ x i j k, |structureFunction he i j k x| ≤ N) ∧ IsSobolevPiece I e univ C := by
  obtain ⟨D, hD⟩ := hτ.exists_frameVolume_le he
  obtain ⟨χ, hχ⟩ := (hτ.isExhaustion he).exists_isSlowCutoff hτ.smul hD
  obtain ⟨C, hC⟩ := hτ.exists_isSobolevPiece_univ he
  obtain ⟨N, hN⟩ := (hτ.hasTranslations he).exists_structureFunction_le he (hτ.isCompact_le 1)
  exact ⟨χ, N, C, hχ, hN, hC⟩

section Sequences

variable (hq : HasNoInvariants q) {P : Λ → Perturbation (I := I) e q}
  {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ} (hP : IsPerturbationPath P Q c)
  (hdom : ∀ t, (P t).HasCompactDomain) {R : ℝ} (hPR : ∀ t, (P t).support ⊆ {x | τ x ≤ R})
  (hQR : ∀ m, (Q m).support ⊆ {x | τ x ≤ R}) {K : Set Λ} (hK : IsCompact K)

include hq hP hdom hPR hQR hK

/-- **Compactness of the solutions on a manifold with torus ends.** -/
theorem IsEndSystem.exists_tendsto_smul (hno : ∀ t ∈ K, ∀ B, IsSolution he (P t) B →
      ∀ z : SolutionSpace he P A₀, charge he z.form ≤ charge he B)
    (y : ℕ → SolutionSpace he P A₀) (hy : ∀ n, (y n).time ∈ K) :
    ∃ (z : SolutionSpace he P A₀) (φ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z) := by
  obtain ⟨χ, N, C, hχ, hN, hC⟩ := hτ.exists_bounds he
  have := isLocallyFiniteMeasure_frameVolume he
  exact SolutionSpace.exists_tendsto_smul hχ (hτ.isExhaustion he) hN hC hP hK (fun t _ =>
    ((measure_mono (hPR t)).trans_lt (hτ.isCompact_le R).measure_lt_top).ne) hQR (fun t _ =>
      hτ.exists_hasQuietEnds he ht.out hq (hdom t) (hPR t)) hτ.smul
    (fun x => hτ.hasOuterExtension he ht.out (Classical.arbitrary ν) x) hno y hy

/-- **Compactness with insertions on a manifold with torus ends**: convergence, or a limit which
loses more charge than conditions. -/
theorem IsEndSystem.exists_isClose_or_charge_add_lt {ι κ' Φ : Type*} [Finite ι] [Fintype κ']
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Insertions e G ι κ' Φ} {m : ℕ}
    {F : ι → κ' → Set M} {W : Λ → ι → κ' → M → ℝ} {φ : Λ → ι → M → Φ} (hC : C.IsFamily m F W φ)
    {L T : ι → Set M} (hL : ∀ i, IsCompact (L i))
    (hT : ∀ i k, ∀ x ∈ L i, x ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x) ∈ T i)
    (hTG : ∀ x, {i | ∃ g : G, g • x ∈ T i}.ncard < Nat.card G) {s : ℕ → Λ} (hs : ∀ n, s n ∈ K)
    {A : ℕ → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, IsSolution he (P (s n)) (A n)) {a : ℝ}
    (ha : ∀ n, charge he (A n) ≤ a) {J : Finset ι} {x : ℕ → ι → M} (hx : ∀ n, ∀ i ∈ J, x n i ∈ L i)
    (h0 : ∀ n, ∀ i ∈ J, (C.vary (W (s n)) (φ (s n))).value q (A n) (x n) i = 0) :
    ∃ (ψ : ℕ → ℕ) (t : Λ) (x' : ι → M) (B : Fin 4 → M → ℍ[ℝ]), StrictMono ψ ∧ t ∈ K ∧
      Tendsto (s ∘ ψ) atTop (𝓝 t) ∧ (∀ i ∈ J, Tendsto (fun n => x (ψ n) i) atTop (𝓝 (x' i))) ∧
      IsSolution he (P t) B ∧ (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) ∧
      (((∀ i ∈ J, (C.vary (W t) (φ t)).value q B x' i = 0) ∧ ∃ g : ℕ → M → ℍ[ℝ], ∀ n,
        g n ∈ gaugeGroup I q ∧ ∃ L, IsClose e L (gaugeTransform e (g n) (A (ψ n))) B (2⁻¹ ^ n)) ∨
      ∃ J' ⊆ J, (∀ i ∈ J', (C.vary (W t) (φ t)).value q B x' i = 0) ∧
        charge he B + J.card < a + J'.card) := by
  obtain ⟨χ, N, C, hχ, hN, hC₁⟩ := hτ.exists_bounds he
  have := isLocallyFiniteMeasure_frameVolume he
  exact hP.exists_isClose_or_charge_add_lt ht.out hχ (hτ.isExhaustion he) hN hC₁ hK
    (fun t _ => ((measure_mono (hPR t)).trans_lt (hτ.isCompact_le R).measure_lt_top).ne) hQR
    (fun t _ => hτ.exists_hasQuietEnds he ht.out hq (hdom t) (hPR t)) hτ.smul
    (fun x => hτ.hasOuterExtension he ht.out (Classical.arbitrary ν) x) hC hL hT hTG hs hA ha hx h0

/-- **Compactness with insertions on a manifold with torus ends** for the solutions of one class:
convergence, or a limit which loses more charge than conditions. -/
theorem IsEndSystem.exists_tendsto_or_charge_add_lt {ι κ' Φ : Type*} [Fintype ι] [Fintype κ']
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Insertions e G ι κ' Φ} {m : ℕ}
    {F : ι → κ' → Set M} {W : Λ → ι → κ' → M → ℝ} {φ : Λ → ι → M → Φ} (hC : C.IsFamily m F W φ)
    {L T : ι → Set M} (hL : ∀ i, IsCompact (L i))
    (hT : ∀ i k, ∀ x ∈ L i, x ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x) ∈ T i)
    (hTG : ∀ x, {i | ∃ g : G, g • x ∈ T i}.ncard < Nat.card G) (y : ℕ → SolutionSpace he P A₀)
    (hy : ∀ n, (y n).time ∈ K) (x : ℕ → ι → M) (hx : ∀ n i, x n i ∈ L i)
    (h0 : ∀ n, (C.vary (W (y n).time) (φ (y n).time)).value q (y n).form (x n) = 0) :
    (∃ (z : SolutionSpace he P A₀) (x' : ι → M) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
      (C.vary (W z.time) (φ z.time)).value q z.form x' = 0 ∧ StrictMono ψ ∧
      Tendsto (fun n => (g n • y (ψ n), x (ψ n))) atTop (𝓝 (z, x'))) ∨
    ∃ t ∈ K, ∃ (ψ : ℕ → ℕ) (B : Fin 4 → M → ℍ[ℝ]) (J : Finset ι) (x' : ι → M), StrictMono ψ ∧
      Tendsto (fun n => (y (ψ n)).time) atTop (𝓝 t) ∧ IsSolution he (P t) B ∧
      (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) ∧
      (∀ i ∈ J, x' i ∈ L i ∧ (C.vary (W t) (φ t)).value q B x' i = 0) ∧
      ∀ n, charge he B + Fintype.card ι < charge he (y n).form + J.card := by
  obtain ⟨χ, N, C, hχ, hN, hC₁⟩ := hτ.exists_bounds he
  have := isLocallyFiniteMeasure_frameVolume he
  exact SolutionSpace.exists_tendsto_or_charge_add_lt hχ (hτ.isExhaustion he) hN hC₁ hP hK
    (fun t _ => ((measure_mono (hPR t)).trans_lt (hτ.isCompact_le R).measure_lt_top).ne) hQR
    (fun t _ => hτ.exists_hasQuietEnds he ht.out hq (hdom t) (hPR t)) hτ.smul
    (fun x => hτ.hasOuterExtension he ht.out (Classical.arbitrary ν) x) hC hL hT hTG y hy x hx h0

end Sequences

/-- **The number of solutions on a manifold with torus ends** does not change along a regular path
of equations without solutions of smaller charge. -/
theorem IsEndSystem.solutionCount_eq_of_charge_le (hq : HasNoInvariants q) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) {P : ℝ → Perturbation (I := I) e q}
    {Q : κ → Perturbation (I := I) e q} {c : κ → ℝ → ℝ} (hP : IsPerturbationPath P Q c)
    (hdom : ∀ t, (P t).HasCompactDomain) {R : ℝ} (hPR : ∀ t, (P t).support ⊆ {x | τ x ≤ R})
    (hQR : ∀ m, (Q m).support ⊆ {x | τ x ≤ R})
    (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    {C : ℝ≥0} (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hreg : ∀ z : SolutionSpace he P A₀,
      Invariance.IsRegular (z.linearisation hP hN hA₀ ht.out hC hd))
    {a b : ℝ} (hab : a < b) (hno : ∀ t ∈ Icc a b, ∀ B, IsSolution he (P t) B →
      ∀ z : SolutionSpace he P A₀, charge he z.form ≤ charge he B)
    (hend : ∀ z : SolutionSpace he P A₀, z.time = a ∨ z.time = b →
      IsRegularSolution he (P z.time) z.form) :
    solutionCount (P a) A₀ ht.out hs = solutionCount (P b) A₀ ht.out hs :=
  hτ.solutionCount_eq (by simp) hq hs hP hdom hPR hN hA₀ hC hd hreg hab
    (hτ.exists_tendsto_smul hq hP hdom hPR hQR isCompact_Icc hno) hend

end FurtherProofs.PropertyP
