/-
The number of solutions with insertions along a path on a manifold with torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TorusInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TransversePath

/-!
# Numbers of solutions with insertions on manifolds with torus ends

On a manifold with torus ends, the number of solutions with insertions does not change along a path
of equations and conditions, if the solutions with insertions are transverse, and if there are no
solutions at which the conditions cost more than the loss of charge.

## Main results

* `FurtherProofs.PropertyP.IsEndSystem.insertionCount_eq`: the numbers agree.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module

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
  (hq : HasNoInvariants q) {A₀ : Fin 4 → M → ℍ[ℝ]} {κ : Type*} [Fintype κ]
  {P : ℝ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → ℝ → ℝ}
  {hP : IsPerturbationPath P Q c} {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N}
  {hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K} {C₁ : ℝ≥0} {hC₁ : IsEmbedded he q C₁}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ' Φ} {F : ι → κ' → Set M}
  {W : ℝ → ι → κ' → M → ℝ} {φ : ℝ → ι → M → Φ}

include hτ hq

/-- **The number of solutions with insertions on a manifold with torus ends** does not change
between two times of a path of equations and conditions, if the solutions are transverse between
them and regular at the ends, and if no solutions meet conditions which cost more than the loss of
charge. -/
theorem IsEndSystem.insertionCount_eq
    (h : IsFredholmFamily hP hN hA₀ ht.out hC₁ hd (Fintype.card ι * finrank ℝ Φ))
    (hc : ∀ m, ContDiff ℝ 2 (c m)) (hC : C.IsFamily 2 F W φ) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) (hdom : ∀ t, (P t).HasCompactDomain) {R : ℝ}
    (hPR : ∀ t, (P t).support ⊆ {x | τ x ≤ R}) (hQR : ∀ m, (Q m).support ⊆ {x | τ x ≤ R})
    (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
    (hCd : ∀ i, IsOpen (C.domain i) ∧ C.domain i ⊆ C.region i) {a b : ℝ} (hab : a ≤ b)
    {L T : ι → Set M} (hL : ∀ i, IsCompact (L i)) (hLC : ∀ i, L i ⊆ C.domain i)
    (hφ : ∀ t ∈ Icc a b, ∀ i, ∀ x ∈ C.domain i, φ t i x = 0 → x ∈ L i)
    (hT : ∀ i k, ∀ x ∈ L i, x ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x) ∈ T i)
    (hTG : ∀ x, {i | ∃ g : G, g • x ∈ T i}.ncard < Nat.card G)
    (hno : ∀ t ∈ Icc a b, ∀ (B : Fin 4 → M → ℍ[ℝ]) (J : Finset ι) (x : ι → M),
      IsSolution he (P t) B → (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) → (∀ i ∈ J, x i ∈ C.domain i ∧
        (C.vary (W t) (φ t)).value q B x i = 0) → ∀ z : SolutionSpace he P A₀,
          charge he z.form + J.card ≤ charge he B + Fintype.card ι)
    (hreg : ∀ (z : SolutionSpace he P A₀) x, z.time ∈ Icc a b → z.Meets C W φ x →
      z.IsTransverse hP hN hA₀ hC₁ hd C W φ (.id ℝ ℝ) x)
    (hadm : ∀ t, t = a ∨ t = b → (C.vary (W t) (φ t)).IsAdmissible (P t))
    (hend : ∀ (z : SolutionSpace he P A₀) x, z.time = a ∨ z.time = b → z.Meets C W φ x →
      IsRegularInsertion he (P z.time) (C.vary (W z.time) (φ z.time)) z.form x) :
    insertionCount (P a) (C.vary (W a) (φ a)) A₀ ht.out hs =
      insertionCount (P b) (C.vary (W b) (φ b)) A₀ ht.out hs := by
  obtain ⟨D, hD⟩ := hτ.exists_frameVolume_le he
  obtain ⟨χ, hχ⟩ := (hτ.isExhaustion he).exists_isSlowCutoff hτ.smul hD
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ he
  refine h.insertionCount_eq hc hC (hτ.isExhaustion he) hχ hS hs hdom hCP hCd hab hreg
    (fun z x hz hx => ?_) hadm hend
  obtain ⟨z', ψ, g, hψ, h1⟩ := hτ.exists_tendsto_smul_insertions hq hP hdom hPR hQR hC isCompact_Icc
    hL hLC hφ hT hTG hno (fun n => ⟨z n, x n, (hx n).1, (hx n).2⟩) hz
  exact ⟨z'.solution, z'.point, ψ, g, ⟨z'.mem_domain, z'.value_eq_zero⟩, hψ,
    InsertionSpace.isInducing.tendsto_nhds_iff.1 h1⟩

end FurtherProofs.PropertyP
