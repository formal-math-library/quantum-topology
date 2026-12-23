/-
The values of holomorphic discs at a point of the strip.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Compactness
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterChains

/-!
# Compact sets of values of discs

The discs along which the degree falls by at most `N` and whose values satisfy a closed condition
have limits of the same kind, so their values at a fixed point of the strip form a compact set.  A
sequence of discs with a dot may lose the dot, which moves away with another member of the limit
chain; then the degree falls by two less along the limit.

## Main results

* `SeidelSmith.IsConfinedPair.exists_two_limits`: limits of discs seen from two moving times.
* `SeidelSmith.IsConfinedPair.isCompact_values`: the values of discs at a point are compact.
* `SeidelSmith.IsConfinedPair.isCompact_dottedValues`: the same for discs with a dot.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The common points are constant discs. -/
private theorem isDiscBetween_point {q : X} (hq : q ∈ Tα ∩ Tβ) :
    IsDiscBetween Tα Tβ J q q (ContinuousMap.const _ q) :=
  ⟨hq, hq, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hq.1, fun _ _ _ => hq.2⟩,
    PlaneModel.isHolomorphicDisk_constDisk _ _⟩

namespace IsConfinedPair

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {deg : X → ℤ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : Set X} {e : X → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {D : Set ((ℝ × ℝ) × X)} {N : ℤ}
  (hL : IsConfinedPair Tα Tβ J e θ gα gβ K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hreg : HasRegularDiscs p Tα Tβ J deg)
include hL

/-- The limit of a chain seen from the times `τ`: a member of the chain, or one of its points. -/
private theorem exists_limit_of_chain {m : ℕ} {q : Fin (m + 1) → X} (hq : ∀ i, q i ∈ Tα ∩ Tβ)
    {v : Fin m → C(closedBall (0 : ℂ) 1, X)} {c : ℕ → Fin m → ℝ}
    (hv : ∀ i, IsDiscBetween Tα Tβ J (q i.castSucc) (q i.succ) (v i))
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hlim : IsChainLimit (fun n z => e (stripForm (u n) z)) m (e ∘ q)
      (fun i z => e (stripForm (v i) z)) c) (τ : ℕ → ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (a b : X) (w : C(closedBall (0 : ℂ) 1, X)),
      IsDiscBetween Tα Tβ J a b w ∧ (∀ z ∈ HeegaardFloer.strip, Tendsto
        (fun n => stripForm (u (ψ n)) (z.1, z.2 + τ (ψ n))) atTop (𝓝 (stripForm w z))) ∧
      ((∃ k t, a = q k.castSucc ∧ b = q k.succ ∧ w = translate (-t) (v k) ∧
        Tendsto (fun n => c (ψ n) k - τ (ψ n)) atTop (𝓝 t)) ∨ a = b) := by
  have he := hL.isClosedEmbedding
  obtain ⟨ψ, hψ, ⟨k, a, ha⟩ | ⟨j, hj⟩⟩ := (hlim.translate τ).exists_subseq_tendsto
  · refine ⟨ψ, hψ, _, _, translate (-a) (v k), (hv k).translate hL.tamedPath.1 _, fun z hz => ?_,
      Or.inl ⟨k, a, rfl, rfl, rfl, ha⟩⟩
    refine he.isInducing.tendsto_nhds_iff.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [((hlim.translate τ).comp_strictMono hψ).eventually_dist_lt k ha
      (he.continuous.comp_continuousOn (StripDisc.continuousOn_stripForm _)) |z.2| hε] with n hn
    rw [Continuation.stripForm_translate _ _ hz, ← sub_eq_add_neg]
    exact hn z ⟨hz.1, abs_le.1 le_rfl⟩
  · refine ⟨ψ, hψ, _, _, _, isDiscBetween_point (hq j), fun z hz => ?_, Or.inr rfl⟩
    rw [← GLUB.apply_stripPointIn _ ⟨z.1, hz.1⟩]
    exact he.isInducing.tendsto_nhds_iff.2 (hj z hz)

/-- A sequence of pairs of common points has a constant subsequence. -/
private theorem exists_subseq_const {x y : ℕ → X} (hx : ∀ n, x n ∈ Tα ∩ Tβ)
    (hy : ∀ n, y n ∈ Tα ∩ Tβ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a b, ∀ n, x (ψ n) = a ∧ y (ψ n) = b := by
  have hfin := hL.finite_inter.prod hL.finite_inter
  have h1 : ∃ a ∈ (Tα ∩ Tβ) ×ˢ (Tα ∩ Tβ), ∃ᶠ n in atTop, (x n, y n) = a := by
    by_contra! h2
    obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 h2).exists
    exact hn (x n, y n) ⟨hx n, hy n⟩ rfl
  obtain ⟨a, -, ha⟩ := h1
  obtain ⟨ψ, hψ, h3⟩ := extraction_of_frequently_atTop ha
  exact ⟨ψ, hψ, a.1, a.2, fun n => ⟨congrArg Prod.fst (h3 n), congrArg Prod.snd (h3 n)⟩⟩

include hp hp' hreg

/-- **Limits of discs.**  A sequence of discs whose degree falls by at most `N` has a subsequence
that converges to such a disc, and seen from the times `τ` to another one; if the times do not
converge, the falls of the degree along the two limits add up to at most `N`. -/
theorem exists_two_limits [FiniteDimensional ℝ W] {x y : ℕ → X} {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ n, IsDiscBetween Tα Tβ J (x n) (y n) (u n)) (hN : ∀ n, deg (x n) - deg (y n) ≤ N)
    (τ : ℕ → ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (a b a' b' : X) (v w : C(closedBall (0 : ℂ) 1, X)),
      IsDiscBetween Tα Tβ J a b v ∧ IsDiscBetween Tα Tβ J a' b' w ∧ deg a - deg b ≤ N ∧
      (∀ z ∈ HeegaardFloer.strip,
        Tendsto (fun n => stripForm (u (ψ n)) z) atTop (𝓝 (stripForm v z))) ∧
      (∀ z ∈ HeegaardFloer.strip, Tendsto (fun n => stripForm (u (ψ n)) (z.1, z.2 + τ (ψ n))) atTop
        (𝓝 (stripForm w z))) ∧
      ((∃ t, Tendsto (fun n => τ (ψ n)) atTop (𝓝 t) ∧
        ∀ z ∈ HeegaardFloer.strip, stripForm w z = stripForm v (z.1, z.2 + t)) ∨
          deg a - deg b + (deg a' - deg b') ≤ N) := by
  have : T2Space X := hL.isClosedEmbedding.isEmbedding.t2Space
  obtain ⟨φ, hφ, x₀, y₀, h0⟩ := hL.exists_subseq_const (fun n => (hu n).left_mem)
    fun n => (hu n).right_mem
  obtain ⟨j, hj, m, q, v, c, hx, hy, hv, hlim⟩ := hL.exists_chain (u := u ∘ φ) (x := x₀) (y := y₀)
    fun n => (h0 n).1 ▸ (h0 n).2 ▸ hu (φ n)
  have hlt := fun i => hL.straight.degree_lt hL.tamedPath hp hp' hreg (hv i).1 (hv i).2
  have hanti : Antitone (deg ∘ q) := Fin.antitone_iff_succ_le.2 fun i => (hlt i).le
  have hq : ∀ i, q i ∈ Tα ∩ Tβ := fun i => by
    induction i using Fin.cases with
    | zero => exact hx ▸ (h0 0).1 ▸ (hu _).left_mem
    | succ i => exact (hv i).1.right_mem
  have hN' : deg (q 0) - deg (q (Fin.last m)) ≤ N := by
    rw [hx, hy, ← (h0 0).1, ← (h0 0).2]
    exact hN _
  have hmem : ∀ k : Fin m, deg (q k.castSucc) - deg (q k.succ) ≤ N := fun k => by
    have h1 := hanti (Fin.zero_le k.castSucc)
    have h2 := hanti (Fin.le_last k.succ)
    simp only [Function.comp_apply] at h1 h2
    omega
  have hN0 : 0 ≤ N := by
    have h1 := hanti (Fin.zero_le (Fin.last m))
    simp only [Function.comp_apply] at h1
    omega
  obtain ⟨ψ, hψ, a, b, w, hw, hval, hcase⟩ :=
    hL.exists_limit_of_chain hq (fun i => (hv i).1) hlim fun _ => 0
  obtain ⟨χ, hχ, a', b', w', hw', hval', hcase'⟩ :=
    hL.exists_limit_of_chain hq (fun i => (hv i).1) (hlim.comp_strictMono hψ)
      fun n => τ (φ (j (ψ n)))
  refine ⟨φ ∘ j ∘ ψ ∘ χ, hφ.comp (hj.comp (hψ.comp hχ)), a, b, a', b', w, w', hw, hw', ?_,
    fun z hz => by simpa [Function.comp_def] using (hval z hz).comp hχ.tendsto_atTop, hval', ?_⟩
  · obtain ⟨k, t, rfl, rfl, -, -⟩ | rfl := hcase
    · exact hmem k
    · simpa using hN0
  · obtain ⟨k, t, rfl, rfl, rfl, ht⟩ | rfl := hcase
    · obtain ⟨k', t', rfl, rfl, rfl, ht'⟩ | rfl := hcase'
      · rcases eq_or_ne k k' with rfl | hk
        · refine Or.inl ⟨t - t', ?_, fun z hz => ?_⟩
          · have h1 := (ht.comp hχ.tendsto_atTop).sub ht'
            simpa [Function.comp_def] using h1
          · have h1 : (z.1, z.2 + (t - t')) ∈ HeegaardFloer.strip := ⟨hz.1, mem_univ _⟩
            rw [Continuation.stripForm_translate _ _ hz, Continuation.stripForm_translate _ _ h1]
            congr 2
            ring
        · right
          rcases lt_or_gt_of_ne hk with hk | hk
          · have h1 := hanti (Fin.zero_le k.castSucc)
            have h2 := hanti (Fin.le_last k'.succ)
            have h3 := hanti (Fin.succ_le_castSucc_iff.2 hk)
            simp only [Function.comp_apply] at h1 h2 h3
            omega
          · have h1 := hanti (Fin.zero_le k'.castSucc)
            have h2 := hanti (Fin.le_last k.succ)
            have h3 := hanti (Fin.succ_le_castSucc_iff.2 hk)
            simp only [Function.comp_apply] at h1 h2 h3
            omega
      · right
        simpa using hmem k
    · right
      obtain ⟨k', t', rfl, rfl, rfl, ht'⟩ | rfl := hcase'
      · simpa using hmem k'
      · simpa using hN0

/-- **Values of discs.**  The values at a point of the strip of the discs whose degree falls by at
most `N` and whose values lie in a closed set form a compact set. -/
theorem isCompact_values [FiniteDimensional ℝ W] (hD : IsClosed D) {b : ℝ × ℝ}
    (hb : b ∈ HeegaardFloer.strip) :
    IsCompact {m | ∃ x y u, IsDiscBetween Tα Tβ J x y u ∧ deg x - deg y ≤ N ∧
      (∀ z ∈ HeegaardFloer.strip, (z, stripForm u z) ∈ D) ∧ stripForm u b = m} := by
  have := hL.isClosedEmbedding.isEmbedding.metrizableSpace
  let := TopologicalSpace.metrizableSpaceMetric X
  refine IsSeqCompact.isCompact fun m hm => ?_
  choose x y u hu hN huD hub using hm
  obtain ⟨ψ, hψ, x', y', -, -, v, -, hv, -, hN', hlim, -⟩ :=
    hL.exists_two_limits hp hp' hreg hu hN fun _ => 0
  refine ⟨_, ⟨x', y', v, hv, hN', fun z hz => ?_, rfl⟩, ψ, hψ, ?_⟩
  · exact hD.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds (hlim z hz))
      (.of_forall fun n => huD _ z hz)
  · simpa only [Function.comp_def, hub] using hlim b hb

/-- **Values of discs with a dot.**  The same for the discs with a value in `h.fibre c` on the
middle line, together with the discs without this condition whose degree falls by two less. -/
theorem isCompact_dottedValues [FiniteDimensional ℝ W] (hD : IsClosed D) {b : ℝ × ℝ}
    (hb : b ∈ HeegaardFloer.strip) (h : PointCondition d X) {c : ℂ} (hc : IsClosed (h.fibre c))
    (hr : h.IsRegularValue p Tα Tβ J c) :
    IsCompact {m | ∃ x y u, IsDiscBetween Tα Tβ J x y u ∧
      (∀ z ∈ HeegaardFloer.strip, (z, stripForm u z) ∈ D) ∧ stripForm u b = m ∧
      (deg x - deg y ≤ N ∧ (∃ s, stripForm u (1 / 2, s) ∈ h.fibre c) ∨ deg x - deg y ≤ N - 2)} := by
  have := hL.isClosedEmbedding.isEmbedding.metrizableSpace
  let := TopologicalSpace.metrizableSpaceMetric X
  refine IsSeqCompact.isCompact fun m hm => ?_
  choose x y u hu huD hub hN using hm
  rcases frequently_or_distrib.1 (Frequently.of_forall (f := atTop) hN) with h0 | h0
  · obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop h0
    choose hN s hs using h1
    obtain ⟨ψ, hψ, x', y', x'', y'', v, w, hv, hw, hN', hlim, hlim', hcase⟩ :=
      hL.exists_two_limits hp hp' hreg (fun n => hu (φ n)) hN s
    have hwc : stripForm w PointCondition.centre ∈ h.fibre c :=
      hc.mem_of_tendsto (hlim' _ PointCondition.centre_mem) (.of_forall fun n => by
        simpa [PointCondition.centre] using hs (ψ n))
    refine ⟨_, ⟨x', y', v, hv, fun z hz => ?_, rfl, ?_⟩, φ ∘ ψ, hφ.comp hψ, ?_⟩
    · exact hD.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds (hlim z hz))
        (.of_forall fun n => huD _ z hz)
    · obtain ⟨t, -, ht⟩ | hcase := hcase
      · rw [ht _ PointCondition.centre_mem] at hwc
        exact Or.inl ⟨hN', _, hwc⟩
      · have := hL.add_two_le hreg h hr hw hwc
        exact Or.inr (by omega)
    · simpa only [Function.comp_def, hub] using hlim b hb
  · obtain ⟨φ, hφ, hN⟩ := extraction_of_frequently_atTop h0
    obtain ⟨ψ, hψ, x', y', -, -, v, -, hv, -, hN', hlim, -⟩ :=
      hL.exists_two_limits hp hp' hreg (fun n => hu (φ n)) hN fun _ => 0
    refine ⟨_, ⟨x', y', v, hv, fun z hz => ?_, rfl, Or.inr hN'⟩, φ ∘ ψ, hφ.comp hψ, ?_⟩
    · exact hD.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds (hlim z hz))
        (.of_forall fun n => huD _ z hz)
    · simpa only [Function.comp_def, hub] using hlim b hb

end IsConfinedPair

end SeidelSmith
