/-
Hollow balls in the lower sides of nodes.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.LowRegions
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.OneMinimum
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.Separated
import Canon.Lemmas.Kirby.DottedConnected

/-!
# The lower side of a node is a hollow ball

On a connected closed four-manifold the cut of a node of a Morse function is the lower level of a
handle order, and below it lies a low region: a hollow ball with as many holes as the node has
zeros of index one less those of index zero, plus one.

## Main results

* `HandleCalculus.Cerf.IsFieldNode.exists_isHandleOrder`: the handle order of a node;
* `HandleCalculus.Cerf.IsFieldNode.exists_hollowBall`, `IsNodeOf.exists_hollowBall`: the low
  region.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}

/-- On a connected closed four-manifold a node of a Morse function is the lower level of a handle
order, with as many saddles of index one as the node has zeros of index one less those of index
zero, plus one. -/
theorem IsFieldNode.exists_isHandleOrder (hN : IsFieldNode X φ N) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) :
    ∃ (g : M → ℝ) (Y : M → EuclideanSpace ℝ (Fin 4)) (ψ : ℝ → M → M) (b : ℝ),
      IsHandleOrder g Y ψ 0 b ∧ (∀ x, g x < 0 ↔ N.cut x < 0) ∧ (∀ x, g x = 0 ↔ N.cut x = 0) ∧
      (∀ x, N.cut x = 0 → ∃ a : ℝ, 0 < a ∧ differential (𝓡 4) 𝓘(ℝ, ℝ) g x =
        a • differential (𝓡 4) 𝓘(ℝ, ℝ) N.cut x) ∧
      {q | IsLinearZero Y q 1}.ncard + {p | IsLinearZero X p 0}.ncard =
        {p | IsLinearZero X p 1}.ncard + 1 := by
  obtain ⟨g₁, b, hg₁, hb, hinj₁, hneg₁, hzero₁, hd₁, hc₁, hi₁⟩ := exists_morse_separated hf hX hN
  -- the minima
  obtain ⟨g₂, hg₂, hc₂, hup₂, hsub₂, hone₂, hsum₂⟩ := exists_one_minimum_below hg₁ hinj₁ (c := 0)
    (fun p hp e => hN.isFlowCut.ne_zero_of_field_eq_zero ((hc₁ p).1 hp) ((hzero₁ p).1 e))
    (fun p hp => let ⟨_, i, hi, _, hlow, _⟩ := hi₁ p hp; ⟨i, hi, hlow⟩)
  have hkeep : ∀ p, IsCriticalPoint (𝓡 4) g₂ p →
      IsCriticalPoint (𝓡 4) g₁ p ∧ g₂ p = g₁ p ∧ g₂ =ᶠ[𝓝 p] g₁ := fun p hp =>
    ⟨(hc₂ p hp).1, (hc₂ p hp).2.eq_of_nhds, (hc₂ p hp).2⟩
  -- the maxima
  obtain ⟨g₃, hg₃, hc₃, hup₃, hsub₃, hone₃, -⟩ := exists_one_minimum_below hg₂.neg
    (fun u hu v hv e => hinj₁ (hkeep u (isCriticalPoint_neg_iff.1 hu)).1
      (hkeep v (isCriticalPoint_neg_iff.1 hv)).1 (by
        rw [← (hkeep u (isCriticalPoint_neg_iff.1 hu)).2.1,
          ← (hkeep v (isCriticalPoint_neg_iff.1 hv)).2.1]
        exact neg_injective e)) (c := -b)
    (fun p hp e => by
      obtain ⟨h1, h2, -⟩ := hkeep p (isCriticalPoint_neg_iff.1 hp)
      exact (hi₁ p h1).1 (by rw [← h2]; exact neg_injective e))
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hkeep p (isCriticalPoint_neg_iff.1 hp)
      obtain ⟨-, i, hi, -, -, hhigh⟩ := hi₁ p h1
      refine ⟨4 - i, ((hasMorseIndex_congr h3).2 hi).neg, ?_⟩
      have := hi.1
      rw [neg_lt_neg_iff, h2, hhigh]
      omega)
  set g : M → ℝ := fun x => -g₃ x
  have hg : IsMorseFunction (𝓡 4) g := hg₃.neg
  have hnear : ∀ z, g₂ z ≤ b → g =ᶠ[𝓝 z] g₂ := fun z hz =>
    (hup₃ z (neg_le_neg hz)).mono fun w hw => by simp only [g, hw, neg_neg]
  have hside : ∀ z, g z ≤ b ↔ g₂ z ≤ b := fun z => by
    rw [← not_lt, ← not_lt, not_iff_not, lt_neg, hsub₃ z, neg_lt_neg_iff]
  have hneg : ∀ x, g x < 0 ↔ N.cut x < 0 := fun x => by
    rw [← hneg₁, ← hsub₂ x]
    rcases le_or_gt (g₂ x) b with h | h
    · rw [(hnear x h).eq_of_nhds]
    · exact iff_of_false (fun h' => h.not_ge ((hside x).1 (by linarith)))
        (fun h' => by linarith)
  have hlevel : ∀ x, N.cut x = 0 → g =ᶠ[𝓝 x] g₁ := fun x hx => by
    have h0 : g₁ x = 0 := (hzero₁ x).2 hx
    have h2 := hup₂ x h0.ge
    exact (hnear x (by rw [h2.eq_of_nhds, h0]; exact hb.le)).trans h2
  have hgzero : ∀ x, g x = 0 ↔ N.cut x = 0 := fun x => by
    refine ⟨fun h => ?_, fun h => by rw [(hlevel x h).eq_of_nhds]; exact (hzero₁ x).2 h⟩
    have h2 : g₂ x = 0 := by
      rw [← (hnear x ((hside x).1 (by linarith))).eq_of_nhds, h]
    have h1 : 0 ≤ g₁ x := not_lt.1 fun hlt => ((hsub₂ x).2 hlt).ne h2
    rw [← hzero₁, ← (hup₂ x h1).eq_of_nhds, h2]
  -- the indices
  have hpt : ∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i, HasMorseIndex 4 g p i ∧
      HasMorseIndex 4 g₁ p i ∧ g p = g₁ p ∧ (g p < 0 ↔ i ≤ 1) ∧ (b < g p ↔ 3 ≤ i) := fun p hp => by
    obtain ⟨hp₂, he₃⟩ := hc₃ p (isCriticalPoint_neg_iff.1 hp)
    obtain ⟨h1, -, h3⟩ := hkeep p (isCriticalPoint_neg_iff.1 hp₂)
    obtain ⟨-, i, hi, -, hlow, hhigh⟩ := hi₁ p h1
    have he₂ : g =ᶠ[𝓝 p] g₂ := he₃.mono fun w hw => by simp only [g, hw, neg_neg]
    have he : g =ᶠ[𝓝 p] g₁ := he₂.trans h3
    refine ⟨i, (hasMorseIndex_congr he).2 hi, hi, he.eq_of_nhds, ?_, ?_⟩
    · rw [he.eq_of_nhds]; exact hlow
    · rw [he.eq_of_nhds]; exact hhigh
  have hginj : InjOn g {p | IsCriticalPoint (𝓡 4) g p} := fun u hu v hv e => by
    obtain ⟨i, -, -, hu', -⟩ := hpt u hu
    obtain ⟨j, -, -, hv', -⟩ := hpt v hv
    exact hinj₁ (hkeep u (isCriticalPoint_neg_iff.1 (hc₃ u (isCriticalPoint_neg_iff.1 hu)).1)).1
      (hkeep v (isCriticalPoint_neg_iff.1 (hc₃ v (isCriticalPoint_neg_iff.1 hv)).1)).1
      (hu'.symm.trans (e.trans hv'))
  obtain ⟨Y₀, hY₀⟩ := exists_isGradientLike_of_forall_isMorseChart hg fun p hp =>
    let ⟨i, hi, _⟩ := hpt p hp; ⟨i, hi.2⟩
  obtain ⟨Y, ψ, hY, hψ, -, -, hlow, hhigh⟩ :=
    hY₀.exists_branches_to_ends (n := 3) hg (by norm_num) isClosed_empty fun _ hx => hx.elim
  have hlin : ∀ {p i}, IsLinearZero Y p i → IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p i ∧
      (g p < 0 ↔ i ≤ 1) ∧ (b < g p ↔ 3 ≤ i) := fun {p i} h => by
    have hp := hY.isCriticalPoint_of_field_eq_zero h.field_eq_zero
    obtain ⟨j, hj, -, -, h1, h3⟩ := hpt p hp
    obtain rfl := ((hY.hasMorseIndex_iff hp).1 hj).unique h
    exact ⟨hp, hj, h1, h3⟩
  -- the critical points of index at most one are those of the second function
  have hlowset : ∀ i ≤ 1, {q | IsLinearZero Y q i} =
      {p | IsCriticalPoint (𝓡 4) g₂ p ∧ HasMorseIndex 4 g₂ p i} := fun i hi => by
    ext p
    refine ⟨fun hp => ?_, fun ⟨hp, hpi⟩ => ?_⟩
    · obtain ⟨hc, hm, -, -⟩ := hlin hp
      obtain ⟨hp₂, he₃⟩ := hc₃ p (isCriticalPoint_neg_iff.1 hc)
      have he₂ : g =ᶠ[𝓝 p] g₂ := he₃.mono fun w hw => by simp only [g, hw, neg_neg]
      exact ⟨isCriticalPoint_neg_iff.1 hp₂, (hasMorseIndex_congr he₂).1 hm⟩
    · obtain ⟨h1, h2, h3⟩ := hkeep p hp
      obtain ⟨-, j, hj, -, hlo, -⟩ := hi₁ p h1
      obtain rfl := hpi.unique ((hasMorseIndex_congr h3).2 hj)
      have hb2 : g₂ p ≤ b := by rw [h2]; linarith [hlo.2 hi]
      have hc := (isCriticalPoint_iff_of_eventuallyEq (hnear p hb2)).2 hp
      exact (hY.hasMorseIndex_iff hc).1 ((hasMorseIndex_congr (hnear p hb2)).2 hpi)
  have hsource : ∃! p, IsLinearZero Y p 0 := by
    obtain ⟨x, p, hp, -⟩ := (hY.dense_setOf_tendsto_atBot_zero hg hψ).nonempty
    exact ⟨p, hp, fun q hq => hone₂ ((hlowset 0 zero_le_one).le hq)
      ((hlowset 0 zero_le_one).le hp)⟩
  have hsink : ∃! p, IsLinearZero Y p 4 := by
    obtain ⟨x, p, hp, -⟩ :=
      (hY.neg.dense_setOf_tendsto_atBot_zero hg.neg hψ.reverse).nonempty
    have h4 : ∀ {q}, IsLinearZero Y q 4 →
        q ∈ {p | IsCriticalPoint (𝓡 4) g₃ p ∧ HasMorseIndex 4 g₃ p 0} := fun hq =>
      ⟨isCriticalPoint_neg_iff.1 (hlin hq).1, by simpa [g] using (hlin hq).2.1.neg⟩
    have hp4 : IsLinearZero Y p 4 := by simpa using hp.neg
    exact ⟨p, hp4, fun q hq => hone₃ (h4 hq) (h4 hp4)⟩
  refine ⟨g, Y, ψ, b,
    { isMorse := hg
      isGradientLike := hY
      isFlow := hψ
      lt := hb
      injOn_criticalPoints := hginj
      index_low := fun p i h hi => (hlin h).2.2.1.2 hi
      index_middle := fun p h => ?_
      index_high := fun p i h hi => (hlin h).2.2.2.2 hi
      existsUnique_source := hsource
      existsUnique_sink := hsink
      branch_low := hlow
      branch_high := hhigh },
    hneg, hgzero, fun x hx => ?_, ?_⟩
  · obtain ⟨hc, -, h1, h3⟩ := hlin h
    obtain ⟨j, -, -, he, -, -⟩ := hpt p hc
    have hp₁ := (hkeep p (isCriticalPoint_neg_iff.1 (hc₃ p (isCriticalPoint_neg_iff.1 hc)).1)).1
    refine ⟨lt_of_le_of_ne (not_lt.1 fun hlt => absurd (h1.1 hlt) (by norm_num)) fun e0 => ?_,
      lt_of_le_of_ne (not_lt.1 fun hlt => absurd (h3.1 hlt) (by norm_num)) fun eb => ?_⟩
    · exact hN.isFlowCut.ne_zero_of_field_eq_zero ((hc₁ p).1 hp₁) ((hgzero p).1 e0.symm)
    · exact (hi₁ p hp₁).1 (he.symm.trans eb)
  · obtain ⟨a, ha, hd⟩ := hd₁ x hx
    refine ⟨a, ha, ?_⟩
    rw [← hd]
    exact (hlevel x hx).mfderiv_eq
  · have hset : ∀ i, {p | IsLinearZero X p i} =
        {p | IsCriticalPoint (𝓡 4) g₁ p ∧ HasMorseIndex 4 g₁ p i} := fun i => Set.ext fun p => by
      refine ⟨fun hp => ?_, fun ⟨hp, hpi⟩ => ?_⟩
      · have hc := (hc₁ p).2 hp.field_eq_zero
        obtain ⟨-, j, hj, hj', -⟩ := hi₁ p hc
        obtain rfl := hj'.unique hp
        exact ⟨hc, hj⟩
      · obtain ⟨-, j, hj, hj', -⟩ := hi₁ p hp
        obtain rfl := hj.unique hpi
        exact hj'
    have hone : {q | IsLinearZero Y q 0}.ncard = 1 := by
      obtain ⟨p, hp, hu⟩ := hsource
      exact ncard_eq_one.2 ⟨p, eq_singleton_iff_unique_mem.2 ⟨hp, hu⟩⟩
    rw [hlowset 0 zero_le_one] at hone
    rw [hlowset 1 le_rfl, hset, hset]
    omega

/-- On a connected closed four-manifold the lower side of a node of a Morse function is a hollow
ball: a field that crosses the level upwards has a low region below it, with as many holes as the
node has zeros of index one less those of index zero, plus one. -/
theorem IsFieldNode.exists_hollowBall (hN : IsFieldNode X φ N) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (o : Manifold.Orientation (𝓡 4) M) :
    ∃ (g : M → ℝ) (Y : M → EuclideanSpace ℝ (Fin 4)) (ψ : ℝ → M → M) (b : ℝ) (k : ℕ)
      (c : Fin k → ℂ) (ε : ℝ) (Φ : EuclideanSpace ℝ (Fin 4) → M)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsHandleOrder g Y ψ 0 b ∧ (∀ x, g x < 0 ↔ N.cut x < 0) ∧ (∀ x, g x = 0 ↔ N.cut x = 0) ∧
      IsFlowCut Y N.cut ∧ Kirby.IsLowRegion o N.cut ψ 0 c ε Φ U ∧
      k + {p | IsLinearZero X p 0}.ncard = {p | IsLinearZero X p 1}.ncard + 1 := by
  obtain ⟨g₀, Y₀, ψ₀, b, h₀, hneg, hzero, hd, hk⟩ := hN.exists_isHandleOrder hf hX
  obtain ⟨c, ε, V, θ, z, hconf, hc, hV, hsub, hmem, hout, hin⟩ :=
    Kirby.exists_planarSystem {q | IsLinearZero Y₀ q 1}.ncard
  obtain ⟨g, Y, ψ, Φ, U, h, hiff, heq, hR⟩ := h₀.exists_isLowRegion_of_model hV hconf hc hsub
    (fun η _ => hmem η) (fun η _ p _ => hout η p) (fun p _ => hin p) rfl o
  have hgneg : ∀ x, g x < 0 ↔ N.cut x < 0 := fun x => (hiff x).trans (hneg x)
  have hgzero : ∀ x, g x = 0 ↔ N.cut x = 0 := fun x => by
    rw [← hzero]
    refine ⟨fun h0 => ?_, fun h0 => (heq x h0.ge).1.trans h0⟩
    rwa [← (heq x (not_lt.1 fun hlt => ((hiff x).2 hlt).ne h0)).1]
  refine ⟨g, Y, ψ, b, _, c, ε, Φ, U, h, hgneg, hgzero,
    ⟨hN.isFlowCut.contMDiff, fun x hx => ?_⟩,
    { hR with below := fun q hq => (hgneg _).1 (hR.below q hq)
              backward := fun η hη x hx => hR.backward η hη x ?_ }, hk⟩
  · obtain ⟨a, ha, hax⟩ := hd x hx
    have hx0 : g₀ x = 0 := (hzero x).2 hx
    have hpos := h₀.isGradientLike.2.1 x fun hcp => by
      have h0 : differential (𝓡 4) 𝓘(ℝ, ℝ) g₀ x (X x) = 0 := DFunLike.congr_fun hcp.2 (X x)
      rw [hax] at h0
      exact (mul_pos ha (hN.isFlowCut.pos x hx)).ne' h0
    rw [hax] at hpos
    rw [(heq x hx0.ge).2]
    exact pos_of_mul_pos_right hpos ha.le
  · rcases hx.lt_or_eq with h0 | h0
    exacts [((hgneg x).2 h0).le, ((hgzero x).2 h0).le]

/-- On a connected closed four-manifold the lower side of a node is a hollow ball. -/
theorem IsNodeOf.exists_hollowBall (hN : IsNodeOf f N) (hf : IsMorseFunction (𝓡 4) f)
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ (g : M → ℝ) (Y : M → EuclideanSpace ℝ (Fin 4)) (ψ : ℝ → M → M) (b : ℝ) (k : ℕ)
      (c : Fin k → ℂ) (ε : ℝ) (Φ : EuclideanSpace ℝ (Fin 4) → M)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsHandleOrder g Y ψ 0 b ∧ (∀ x, g x < 0 ↔ N.cut x < 0) ∧ (∀ x, g x = 0 ↔ N.cut x = 0) ∧
      IsFlowCut Y N.cut ∧ Kirby.IsLowRegion o N.cut ψ 0 c ε Φ U := by
  obtain ⟨X, φ, hX, hN'⟩ := hN
  obtain ⟨g, Y, ψ, b, k, c, ε, Φ, U, h₁, h₂, h₃, h₄, h₅, -⟩ := hN'.exists_hollowBall hf hX o
  exact ⟨g, Y, ψ, b, k, c, ε, Φ, U, h₁, h₂, h₃, h₄, h₅⟩

end HandleCalculus.Cerf

end
