/-
Chains of discs over the bigon in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlainChains
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalFormula

/-!
# Chains of discs over the bigon in the total space

In the total space of the discs with poles the discs over translates of the bigon, with one pole
whose residue is not small or without pole, converge up to breaking.

## Main results

* `SeidelSmith.HasChains.union`: sequences of discs of two kinds.
* `SymplecticKhovanov.IsPoleTarget.exists_hasChains`: the discs over translates of the bigon.
-/

open Set Function Filter HeegaardFloer FloerAnalysis EmbeddedKahler SeidelSmith
open Manifold.IsChartExtension (restrictPath)
open Metric (closedBall)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- Discs of two kinds converge up to breaking if those of each kind do. -/
theorem HasChains.union {d : ℕ} {X W : Type*} [TopologicalSpace X] [MetricSpace W]
    [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {e : X → W} {x z : X} {S S' : Set C(closedBall (0 : ℂ) 1, X)}
    (h : HasChains Tα Tβ J e x z S) (h' : HasChains Tα Tβ J e x z S') :
    HasChains Tα Tβ J e x z (S ∪ S') := by
  intro u hu
  obtain ⟨S₀, h₀, k, hk, hkS⟩ : ∃ S₀, HasChains Tα Tβ J e x z S₀ ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, u (k n) ∈ S₀ :=
    (frequently_or_distrib.1 (Eventually.of_forall hu).frequently).elim
      (fun hS => ⟨S, h, extraction_of_frequently_atTop hS⟩)
      fun hS => ⟨S', h', extraction_of_frequently_atTop hS⟩
  obtain ⟨i, hi, hl⟩ := h₀ (u ∘ k) hkS
  exact ⟨k ∘ i, hk.comp hi, hl⟩

end SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SymplecticKhovanov

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [Nonempty M] [T2Space X] [SecondCountableTopology X]

/-- **The discs over translates of the bigon** with one pole on the segment and a residue at least
`δ`, and those without pole, converge up to breaking, if the discs have bounds in the planes. -/
theorem IsPoleTarget.exists_hasChains (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) {f : X × (Fin N → ℂ) → ℂ}
    (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) {K : Set M}
    {U : Set (X × (Fin N → ℂ))} (hU : U = {p | p.1 ∈ range i \ j '' K})
    {hι : IsKahlerEmbedding (d := 2 * n) ι} (hκ : IsKahlerEmbedding (d := 2 * n) κ) {s : ℝ}
    {C : Set (M × (Fin N → ℂ))} (hCK : ∀ p ∈ C, p.1 ∈ K)
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    (hJ : ∀ r, IsTamedStructure (planesEmbedding s N ι) C (J r))
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)} (hO : ∀ p ∈ O, p.1 ∈ Prod.map j id '' C)
    {hs : 0 < s} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))} {deg : M × (Fin N → ℂ) → ℤ}
    (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg)
    {Tα Tβ : Set ((X × (Fin N → ℂ)) × PlanePair)}
    (hα : Tα = restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
    (hβ : Tβ = movingSet (fun _ => id) (Prod.map j id '' V))
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsSuspension (fun r => (isChartExtension_prodMap (B := Fin N → ℂ)
      h.isChartExtension).extendPath (J r)) O A)
    (hAC : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
      (restrictPath (Prod.map (Prod.map j id) id) A)) (hKc : IsCompact K) {ρ : ℝ}
    (hρ : ∀ x y u, IsDiscBetween Tα Tβ A x y u → ∀ z k, ‖(u z).1.2 k‖ ≤ ρ) {c : ℂ} (hc : 1 ≤ ‖c‖)
    {g : X × (Fin N → ℂ) → ℂ} (hg : g = c • f) {τ δ s₀ s₁ : ℝ} (hδ : 0 < δ)
    (hhol : ∃ ε > 0, ∀ s ∈ Icc s₀ s₁, ∀ x y u, IsDiscBetween Tα Tβ A x y u → IsOverBigon 0 u →
      ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → dist z (s + τ * Complex.I) < ε →
        IsComplexAt (d := 2 * n + N + (1 + 1)) (stripForm u) (Complex.equivRealProdCLM z)) :
    ∃ (m : ℕ) (e : (X × (Fin N → ℂ)) × PlanePair → EuclideanSpace ℝ (Fin m)),
      Topology.IsEmbedding e ∧ ∀ x z, HasChains Tα Tβ A e x z
        ((movedSections U g τ (Icc s₀ s₁ ×ˢ Ici δ) ∪ movedPlainSections U g) ∩
          {u | IsDiscBetween Tα Tβ A x z u}) := by
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hc0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hc)
  obtain ⟨hcl, hcl'⟩ := hP.isClosed_image h.isChartExtension.isOpenEmbedding
  obtain ⟨m, e, T⟩ := h.exists_isStripTarget hι hκ (hjN.isStraightPair_image hP.isStraightPair)
    hcl hcl' (by
      rw [← image_inter hjN.isOpenEmbedding.injective]
      exact hP.finite_inter.image _)
  refine ⟨m, e, T.isClosedEmbedding.isEmbedding, fun x z => ?_⟩
  obtain ⟨B, hB, hVB⟩ := hP.exists_isCompact
  have key := (h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU hc0)
  subst hf hg hU hα hβ
  have h1 := h.hasChains hn hι hκ hY hZ hs hKc (fun ζ => ⟨(hJ _).1, (hJ _).2,
      fun s hs p hp => (hJ _).3 s hs p fun hp' => hp ⟨hCK p hp', mem_univ _⟩⟩) hA
    (fun p hp => by
      obtain ⟨q, hq, hqp⟩ := hO p hp
      exact ⟨q.1, hCK q hq, congrArg Prod.fst hqp⟩)
    hP.isStraightPair hP.isExactSubset_fst hP.isExactSubset_snd hcl hcl' (hP.isCompact.union hB)
    (fun p hp => .inl hp.1) (fun p hp => .inr (hVB p hp)) hρ T sdiff_subset
    (h.compl_range_subset K) isCompact_Icc hhol hδ (S := Icc s₀ s₁ ×ˢ Ici δ)
    (fun p hp => ⟨hp.1, hp.2.out.trans (le_abs_self _)⟩) hc x z
  have h2 := hAC.hasChains hjN T.isClosedEmbedding.continuous x z
  exact fun u hu => h1.union h2 u fun k => (hu k).1.imp
    (fun hk => ⟨(hu k).2, hk.2, hk.1⟩) fun hk => ⟨(hu k).2, fun ζ => by
      obtain ⟨q, hq⟩ := not_not.1 (mt (key _).2 (hk.2 ζ))
      exact ⟨(q, (u k ζ).1.2), Prod.ext hq rfl⟩⟩

end SymplecticKhovanov
