/-
The function and the flow of a neck, for a given submanifold over the planes.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EvenBelow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EvenLagrangian
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ThinSet

/-!
# The flow of a neck

On a neck the fibres are pushed along the flow of a function.  On a submanifold over the planes all
critical points of this function but one lie above a given set of dimension one.  At this one the
first row does not vanish.  Far out the flow turns the planes.

## Main definitions

* `SymplecticKhovanov.IsNeckFlow μ ι s V G S H P k C R F Y q₀ m δ`: the function `H` and its
  flow `F`.

## Main results

* `SymplecticKhovanov.IsEvenLagrangian.exists_isNeckFlow`: they exist.
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov Function FurtherProofs.SeidelSmith
open SeidelSmith Set
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

/-- A compact set below a finite one is below it by a constant. -/
theorem exists_forall_add_lt {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {G T : Set X} (hG : IsCompact G) (hT : T.Finite) (h : ∀ y ∈ G, ∀ p ∈ T, f y < f p) :
    ∃ m δ : ℝ, 0 < δ ∧ (∀ y ∈ G, f y ≤ m) ∧ ∀ p ∈ T, m + δ < f p := by
  obtain ⟨m, hm, hmT⟩ : ∃ m : ℝ, (∀ y ∈ G, f y ≤ m) ∧ ∀ p ∈ T, m < f p := by
    rcases G.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨b, hb⟩ := (hT.image f).bddBelow
      exact ⟨b - 1, by simp, fun p hp => (sub_one_lt b).trans_le (hb (mem_image_of_mem f hp))⟩
    · obtain ⟨y, hy, hmax⟩ := hG.exists_isMaxOn hne hf.continuousOn
      exact ⟨f y, hmax, h y hy⟩
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p ∈ T, m + δ < f p := (eventually_all_finite hT).2 fun p hp =>
    (Continuous.tendsto' (by fun_prop) 0 m (add_zero m) |>.eventually_lt_const
      (hmT p hp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, h2, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨m, δ, hδ, hm, h2⟩

variable {n N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] {ι : M → Slice n} {μ : Fin (2 * n) → ℂ} {s : ℝ}

/-- The flow `F` of the function `H` on the product of the fibre with the planes, with the velocity
`Y`, turns the planes far out and does not move in them at the points of `S`.  On the submanifold
`V` the function has the critical points `P`, with the indices `k`.  One of them is `q₀`, at which
the first row does not vanish; the values at the others are larger than `m + δ`, those on `G` at
most `m`. -/
structure IsNeckFlow (μ : Fin (2 * n) → ℂ) (ι : M → Slice n) (s : ℝ) (V G : Set (M × (Fin N → ℂ)))
    (S : Set ℂ) (H : PlaneSpace (Slice n) N → ℝ) (P : Set (PlaneSpace (Slice n) N))
    (k : PlaneSpace (Slice n) N → ℕ) (C : Set M) (R : ℝ)
    (F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)) (Y : M × (Fin N → ℂ) → Fin (2 * n + N) → ℂ)
    (q₀ : M × (Fin N → ℂ)) (m δ : ℝ) : Prop where
  isMorseOn : IsMorseOn (planesEmbedding s N ι '' V) H P k
  isCompact : IsCompact C
  isTurningFlow : IsTurningFlow (d := 2 * n) (planesEmbedding s N ι) C S R F
  exists_isLevelFlow : ∃ Φ, IsLevelFlow (fun p => fibreEquation n (μ, p.fst))
    (overPlanes (range ι) N) H Φ ∧
      ∀ t p, planesEmbedding s N ι (F t p) = Φ (t, planesEmbedding s N ι p)
  hasMFDerivAt : ∀ t p, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (2 * n + N) → ℂ) (fun t => F t p) t
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Y (F t p)))
  mem : planesEmbedding s N ι q₀ ∈ P
  norm_lt : ∀ p, planesEmbedding s N ι p ∈ P → ∀ k, ‖p.2 k‖ < R
  rootValue_ne_zero : ∀ k, rootValue μ (ι q₀.1) k 0 ≠ 0
  eq_zero : k (planesEmbedding s N ι q₀) = 0
  pos : 0 < δ
  le : ∀ p ∈ G, H (planesEmbedding s N ι p) ≤ m
  lt : ∀ p, planesEmbedding s N ι p ∈ P → p ≠ q₀ → m + δ < H (planesEmbedding s N ι p)

/-- **The function and the flow of a neck.** -/
theorem IsEvenLagrangian.exists_isNeckFlow (hn : n ≠ 0) (hμ : Injective μ)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hY : range ι = fibre n μ) (hs : 0 < s)
    {V : Set (M × (Fin N → ℂ))} {e : ℂ} {r : ℝ}
    (h : IsEvenLagrangian (range ι) (fibreVolume n) (planesEmbedding s N ι '' V) e r)
    {G : Set (M × (Fin N → ℂ))} (hG : IsCompact G) (hGV : G ⊆ V)
    {γ : ℕ → ℝ → PlaneSpace (Slice n) N} (hγ : ∀ j, ContDiff ℝ 1 (γ j))
    (hGγ : ∀ p ∈ G, planesEmbedding s N ι p ∈ ⋃ j, range (γ j)) {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ p ∈ V, ∀ k, 2 * ρ < dist (p.2 k) c) (R₀ : ℝ) :
    ∃ (H : PlaneSpace (Slice n) N → ℝ) (P : Set (PlaneSpace (Slice n) N))
      (k : PlaneSpace (Slice n) N → ℕ) (C : Set M) (R : ℝ)
      (F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)) (Y : M × (Fin N → ℂ) → Fin (2 * n + N) → ℂ)
      (q₀ : M × (Fin N → ℂ)) (m δ : ℝ), R₀ ≤ R ∧
        IsNeckFlow μ ι s V G (Metric.ball c ρ) H P k C R F Y q₀ m δ := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  set κ : M × (Fin N → ℂ) → PlaneSpace (Slice n) N := planesEmbedding s N ι with hκ_def
  have hκ : IsKahlerEmbedding (d := 2 * n + N) κ := isKahlerEmbedding_planesEmbedding hs hι
  obtain ⟨θ, hθ⟩ := h.exists_isGradedLagrangian
  have hκc : Continuous κ := hκ.1.isEmbedding.continuous
  have hthin := subset_closure_diff_rootValue hn1 hμ (hY ▸ hθ.1) hθ.2.2.2.2
  obtain ⟨f, P, k, hf, -, ⟨_, he, heB, he0, heu⟩, hlt, R₁, hR₁⟩ := h.hasEvenFunction.exists_below
    hθ.2.1 (by lia) h.isClosed h.isBounded h.isConical (image_mono hGV) (hG.image hκc) hγ
      (image_subset_iff.2 hGγ) hthin
  obtain ⟨q₀, hq₀, rfl⟩ := hf.subset he
  have hfin : {p | κ p ∈ P}.Finite := hf.finite.preimage hκ.1.isEmbedding.injective.injOn
  obtain ⟨R₂, hR₂⟩ := (hfin.image fun p => ‖p.2‖).bddAbove
  obtain ⟨R, hR0, hRc, hRs, hR⟩ : ∃ R, R₀ ≤ R ∧ ‖c‖ + 2 * ρ < R ∧ R₁ < s * R ∧ R₂ < R :=
    ((eventually_ge_atTop R₀).and ((eventually_gt_atTop _).and (((tendsto_id.const_mul_atTop
      hs).eventually_gt_atTop R₁).and (eventually_gt_atTop R₂)))).exists
  have hreg : IsRegularFibre (fun y => fibreEquation n (μ, y)) (range ι) :=
    hY ▸ isRegularFibre_fibre hn1 hμ
  obtain ⟨H, Φ, C, F, hH, hHf, hC, hΦ, hF, hFΦ⟩ :=
    exists_isTurningFlow hreg hι hs hf.contDiff hR₁ hρ hRc hRs h.isBounded
  obtain ⟨Y, -, hYF⟩ := hF.exists_velocity
  have hHV : ∀ y ∈ κ '' V, H =ᶠ[𝓝 y] f := by
    rintro _ ⟨p, hp, rfl⟩
    refine hHf _ (mem_image_of_mem _ (mem_image_of_mem _ hp)) fun k => ?_
    change _ < dist (s • p.2 k) (s • c)
    rw [dist_smul₀, Real.norm_of_nonneg hs.le]
    exact mul_lt_mul_of_pos_left (hc p hp k) hs
  have hHP : IsMorseOn (κ '' V) H P k := hf.congr hH hHV
  obtain ⟨m, δ, hδ, hm, hmT⟩ := exists_forall_add_lt hH.continuous (hG.image hκc)
    (hf.finite.subset (sdiff_subset (t := {κ q₀}))) fun y hy p hp => by
      rw [(hHV y (image_mono hGV hy)).self_of_nhds, (hHV p (hf.subset hp.1)).self_of_nhds]
      exact hlt y hy p hp.1 fun h => hp.2 (heu p hp.1 h)
  refine ⟨H, P, k, C, R, F, Y, q₀, m, δ, hR0, hHP, hC, hF, ⟨Φ, hΦ, hFΦ⟩, hYF, he, fun p hp k => ?_,
    fun k hk => heB ⟨k, hk⟩, he0, hδ, fun p hp => hm _ (mem_image_of_mem κ hp), fun p hp h => ?_⟩
  · exact ((norm_le_pi_norm p.2 k).trans (hR₂ (mem_image_of_mem _ hp))).trans_lt hR
  · exact hmT _ ⟨hp, fun h' => h (hκ.1.isEmbedding.injective h')⟩

end SymplecticKhovanov
