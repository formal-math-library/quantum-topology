/-
The discs over the bigon with one pole converge up to breaking.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BoundedChains
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleBounds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionBreaking
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalTaming

/-!
# Chains of discs over the bigon with one pole

The discs over translates of the bigon with one pole over a given segment, whose residue is not
small, have common bounds up to translation.  So they converge up to breaking.

## Main results

* `SymplecticKhovanov.IsPoleTarget.hasChains`: compactness up to breaking.
-/

open EmbeddedKahler Filter FloerAnalysis Function HeegaardFloer Metric FurtherProofs.SeidelSmith
open SeidelSmith Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FloerAnalysis

/-- Maps that are shifted in time converge to the same chain. -/
theorem IsChainLimit.comp_shift {W : Type*} [PseudoMetricSpace W] {f g : ℕ → ℝ × ℝ → W} {m : ℕ}
    {p : Fin (m + 1) → W} {v : Fin m → ℝ × ℝ → W} {c : ℕ → Fin m → ℝ} {θ : ℕ → ℝ}
    (h : IsChainLimit f m p v c)
    (hg : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g n (z.1, z.2 + θ n) = f n z) :
    IsChainLimit g m p v fun n i => c n i + θ n where
  gap i j hij := (h.gap i j hij).congr fun n => by ring
  tendsto i R ε hε := (h.tendsto i R ε hε).mono fun n hn z hz => by
    have h1 := hg n (z.1, z.2 + c n i) ⟨hz.1, mem_univ _⟩
    rw [← add_assoc, h1]
    exact hn z hz
  end_bot := h.end_bot
  end_top := h.end_top
  neck ε hε := by
    obtain ⟨R, hR⟩ := h.neck ε hε
    refine ⟨R, hR.mono fun n hn j z hz h1 h2 => ?_⟩
    have h3 := hg n (z.1, z.2 - θ n) ⟨hz.1, mem_univ _⟩
    rw [sub_add_cancel] at h3
    rw [show g n z = _ from h3]
    exact hn j _ ⟨hz.1, mem_univ _⟩ (fun i hi => by linarith [h1 i hi]) fun i hi => by
      linarith [h2 i hi]

end FloerAnalysis

namespace SeidelSmith

/-- Only the zeros of the function in the set matter for residues. -/
theorem HasResidue.congr_set {X : Type*} {O O' : Set X} {f : X → ℂ} {v : ℝ × ℝ → X} {a r : ℂ}
    (h : HasResidue O f v a r) (hO : ∀ x, x ∈ O ∧ f x = 0 ↔ x ∈ O' ∧ f x = 0) :
    HasResidue O' f v a r :=
  ⟨h.re_mem, fun z hz => (hO _).symm.trans (h.eq_zero_iff z hz), h.ne_zero, h.hasDerivAt⟩

/-- Compactness up to breaking holds for the translates of discs. -/
theorem HasChains.of_translate {d : ℕ} {X W : Type*} [TopologicalSpace X] [MetricSpace W]
    [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {e : X → W} {x z : X} {S S' : Set C(closedBall (0 : ℂ) 1, X)}
    (h : HasChains Tα Tβ J e x z S) (hS : ∀ u ∈ S', ∃ t, translate t u ∈ S) :
    HasChains Tα Tβ J e x z S' := by
  intro u hu
  choose t ht using fun n => hS (u n) (hu n)
  obtain ⟨j, hj, l, q, v, c, hq, hq', hv, hlim⟩ := h _ ht
  refine ⟨j, hj, l, q, v, _, hq, hq', hv, hlim.comp_shift (θ := fun n => t (j n)) fun n z hz => ?_⟩
  rw [Continuation.stripForm_translate _ _ hz]

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [T2Space X] [SecondCountableTopology X] [Nonempty M]
  {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}

/-- **The discs over the bigon with one pole** converge up to breaking, if the residues are not
small and the discs are holomorphic for multiplication by `i` near the poles. -/
theorem IsPoleTarget.hasChains (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) {s : ℝ} (hs : 0 < s)
    {C : Set M} (hC : IsCompact C)
    {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    (hJ : ∀ ζ, IsTamedStructure (planesEmbedding s N ι) (C ×ˢ univ) (J ζ))
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsSheared (fun ζ => (isChartExtension_prodMap h.isChartExtension).extendPath (J ζ)) O A)
    (hO : ∀ p ∈ O, p.1.1 ∈ j '' C)
    {L V : Set (M × (Fin N → ℂ))} (hT : IsStraightPair (d := 2 * n + N) L V)
    (hL : IsExactSubset (d := 2 * n + N) (planesEmbedding s N ι) L)
    (hV : IsExactSubset (d := 2 * n + N) (planesEmbedding s N ι) V)
    (hLc : IsClosed (Prod.map j id '' L)) (hVc : IsClosed (Prod.map j id '' V))
    {K : Set M} (hK : IsCompact K) (hLK : ∀ p ∈ L, p.1 ∈ K) (hVK : ∀ p ∈ V, p.1 ∈ K) {ρ : ℝ}
    (hρ : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u → ∀ z k, ‖(u z).1.2 k‖ ≤ ρ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : (X × (Fin N → ℂ)) × PlanePair → W}
    (T : IsStripTarget (E := Fin (2 * n + N + (1 + 1)) → ℂ)
      (movingSet (fun _ => id) (Prod.map j id '' V)) (restingSet (Prod.map j id '' L)) e)
    {O' : Set X} (hOi : O' ⊆ range i) (hOj : (range j)ᶜ ⊆ O') {Q : Set ℝ} (hQ : IsCompact Q) {τ : ℝ}
    (hhol : ∃ ε > 0, ∀ s ∈ Q, ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u → IsOverBigon 0 u →
        ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → dist z (s + τ * Complex.I) < ε →
          IsComplexAt (d := 2 * n + N + (1 + 1)) (stripForm u) (Complex.equivRealProdCLM z))
    {δ : ℝ} (hδ : 0 < δ) {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, p.1 ∈ Q ∧ δ ≤ |p.2|) {c : ℂ}
    (hc : 1 ≤ ‖c‖) (x z : (X × (Fin N → ℂ)) × PlanePair) :
    HasChains (restingSet (Prod.map j id '' L)) (movingSet (fun _ => id) (Prod.map j id '' V)) A e
      x z {u | IsDiscBetween (restingSet (Prod.map j id '' L))
          (movingSet (fun _ => id) (Prod.map j id '' V)) A x z u ∧ (∃ θ, IsOverBigon θ u) ∧
        u ∈ poleDiscs {p | p.1.1 ∈ O'}
          (c • fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1.1) bigonPlace τ S} := by
  have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have hj' := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hji : (range j)ᶜ ⊆ range i := fun x hx =>
    (h.range_union_range.ge (mem_univ x)).resolve_left hx
  have hU := h.setOf_ne_zero hn hY hZ
  have hX := h.hasPoleCoordinates hn hι hκ hY hZ
  obtain ⟨ℓ, hΦ⟩ := hX.totalSpace (h.isPoleFunction hn hκ hY hZ h.isLocalDiffeomorph.isOpen_range
    subset_rfl hji fun _ _ _ _ => rfl).1.contMDiffOn.continuousOn N
  set S₀ : Set ℂ := (fun s : ℝ => (s + τ * Complex.I : ℂ)) '' Q
  have hS₀ : IsCompact S₀ := hQ.image (by fun_prop)
  obtain ⟨ε, hε, hhol⟩ := hhol
  obtain ⟨R, hdisc⟩ := exists_isPoleDisc h.isChartExtension hA hC hO
    (fun ζ => (hJ ζ).eq_complexStructure) hρ hX hU hK hLK hVK
  have hJt := hA.isTamedPath_extendPath hj' fun ζ => (hJ ζ).isTamedPath hι'
    (hL.inducedForm_eq_zero hι' hT.flattened_fst) (hV.inducedForm_eq_zero hι' hT.flattened_snd)
  obtain ⟨K₁, hK₁, A₁, hA₁, C₁, hb⟩ := hΦ.exists_isBoundedStrip
    (W' := SuspensionSpace (PlaneSpace (Slice n) N) × (ℝ × ℝ) × ℝ × ℝ) hS₀
    (isStraightPair_planes (hj'.isStraightPair_image hT)) T hJt (fun K hK hKU =>
      hA.exists_isExactTaming_image hj' (fun ζ => (hJ ζ).pos) hι' hT hL hV hLc hVc hK
        fun p hp => by
          obtain ⟨m, hm⟩ := hU.subset (hKU hp)
          exact ⟨(m, p.1.2), Prod.ext hm rfl⟩) R hε hδ
  refine HasChains.of_translate (S := {u | IsDiscBetween (restingSet (Prod.map j id '' L))
    (movingSet (fun _ => id) (Prod.map j id '' V)) A x z u ∧ IsOverBigon 0 u ∧ u ∈ poleDiscs
      {p | p.1.1 ∈ O'} (c • fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1.1) bigonPlace τ
        S}) (fun u hu => ?_) ?_
  · have key : ∀ k, (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u k) z ∈ K₁) ∧
        IsBoundedStrip _ _ e A A₁ C₁ (stripForm (u k)) := fun k => by
      obtain ⟨h1, h2, a, s, r, hsr, hr, hg⟩ := hu k
      have has : (s + τ * Complex.I : ℂ) = a := by simpa using (h2.pole_eq hr hg).symm
      have hr' := hr.of_const_smul (norm_pos_iff.1 (one_pos.trans_le hc))
      refine hb a ⟨s, (hS _ hsr).1, has⟩ (c * r) x z (u k) h1 (hdisc h1 h2 (hr'.congr_set fun p =>
        (h.mem_and_eq_zero_iff hn hY hZ hOi hOj p.1.1).trans (h.mem_and_eq_zero_iff hn hY hZ
          subset_rfl hji p.1.1).symm) (has ▸ hhol s (hS _ hsr).1 x z (u k) h1 h2)) ?_
      rw [norm_mul, Complex.norm_real]
      exact (hS _ hsr).2.trans (le_mul_of_one_le_left (abs_nonneg _) hc)
    exact exists_chain_of_isBoundedStrip (isStraightPair_planes (hj'.isStraightPair_image hT)) T
      hJt hK₁ hA₁ (fun k => (hu k).1) (fun k => (key k).1) fun k => (key k).2
  · rintro u ⟨hu, ⟨θ, hθ⟩, hp⟩
    exact ⟨-θ, hu.translate hJt.1 _, by simpa using hθ.translate (-θ), translate_mem_poleDiscs hp _⟩

end SymplecticKhovanov
