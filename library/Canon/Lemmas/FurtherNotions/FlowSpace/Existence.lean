/-
The flow space of a hyperbolic group.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.InvariantMetric
import Canon.Lemmas.FurtherNotions.FlowSpace.OddShift

/-!
# The flow space

A hyperbolic group acts on the pairs of different boundary points with a real coordinate, which it
changes by the antisymmetric shift.  The action commutes with the translations of the coordinate and
with the exchange of the two points that changes the sign of the coordinate.  It is proper and
cocompact, and it preserves a proper metric, as this exchange does.

## Main results

* `FurtherNotions.FlowSpace.IsWeights.exists_space`
-/

open Set Filter Topology

universe v

namespace FurtherNotions.FlowSpace

variable {G Z : Type*} [MetricSpace Z] {ι κ : G → Z}

/-- The exchange of the two points, with the opposite coordinate. -/
def reversal (x : lines ι κ × ℝ) : lines ι κ × ℝ :=
  (⟨(x.1 : Z × Z).swap, swap_mem_lines x.1.2⟩, -x.2)

theorem reversal_reversal (x : lines ι κ × ℝ) : reversal (reversal x) = x :=
  Prod.ext rfl (neg_neg _)

theorem continuous_reversal : Continuous (reversal : lines ι κ × ℝ → lines ι κ × ℝ) :=
  Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (by fun_prop)

variable [Group G] [MulAction G Z] [ContinuousConstSMul G Z] [PseudoMetricSpace G]

namespace IsWeights

variable {ψ χ : ℝ → ℝ} {δ R₁ R₂ : ℝ}

/-- The action on the pairs with a coordinate. -/
@[implicit_reducible]
noncomputable def mulAction (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂) : MulAction G (lines ι κ × ℝ) where
  smul g x := (⟨g • x.1, h𝓌.twin.smul_mem_lines g x.1.2⟩,
    x.2 + oddShift ι ψ χ 1 g (g • (x.1 : Z × Z)))
  one_smul x := by
    refine Prod.ext (Subtype.ext (one_smul G _)) ?_
    change x.2 + oddShift ι ψ χ 1 1 _ = x.2
    simp [oddShift, shift, shiftTerm]
  mul_smul g h x := by
    refine Prod.ext (Subtype.ext (mul_smul g h _)) ?_
    change x.2 + oddShift ι ψ χ 1 (g * h) ((g * h) • (x.1 : Z × Z)) =
      x.2 + oddShift ι ψ χ 1 h (h • (x.1 : Z × Z)) + oddShift ι ψ χ 1 g (g • h • (x.1 : Z × Z))
    have h1 := h𝓌.twin.smul_mem_lines g (h𝓌.twin.smul_mem_lines h x.1.2)
    rw [← h𝓌.oddShift_add 1 g (g * h) (by rwa [mul_smul]), mul_smul,
      ← oddShift_mul h𝓌.twin.left_mul g 1 h, mul_one]
    ring

theorem smul_snd (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂) (g : G) (x : lines ι κ × ℝ) :
    let _ := h𝓌.mulAction
    (g⁻¹ • x).2 = x.2 - oddShift ι ψ χ 1 g x.1 := by
  change x.2 + oddShift ι ψ χ 1 g⁻¹ (g⁻¹ • (x.1 : Z × Z)) = _
  rw [← oddShift_mul h𝓌.twin.left_mul g 1 g⁻¹, mul_one, mul_inv_cancel, smul_inv_smul,
    oddShift_comm, sub_eq_add_neg]

theorem reversal_smul (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂) (g : G) (x : lines ι κ × ℝ) :
    let _ := h𝓌.mulAction
    reversal (g • x) = g • reversal x := by
  refine Prod.ext rfl ?_
  change -(x.2 + oddShift ι ψ χ 1 g (g • (x.1 : Z × Z))) =
    -x.2 + oddShift ι ψ χ 1 g (g • (x.1 : Z × Z)).swap
  rw [oddShift_swap, neg_add]

theorem continuousConstSMul (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂) :
    let _ := h𝓌.mulAction
    ContinuousConstSMul G (lines ι κ × ℝ) := by
  intro _
  refine ⟨fun g => Continuous.prodMk ?_ (continuous_snd.add ?_)⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact (h𝓌.continuousOn_oddShift 1 g).comp_continuous (by fun_prop)
      fun x => h𝓌.twin.smul_mem_lines g x.1.2

theorem exists_isCompact_cover [CompactSpace Z] (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂) :
    let _ := h𝓌.mulAction
    ∃ K : Set (lines ι κ × ℝ), IsCompact K ∧ (∀ x ∈ K, reversal x ∈ K) ∧
      ∀ x, ∃ g : G, g⁻¹ • x ∈ interior K := by
  intro _
  obtain ⟨ε, hε, T, hT⟩ := h𝓌.exists_oddShift_near
  refine ⟨{q : lines ι κ | ε / 2 ≤ dist q.1.1 q.1.2} ×ˢ Icc (-(T + 1)) (T + 1), ?_,
    fun x hx => ⟨hx.1.trans_eq (dist_comm _ _), neg_le_neg hx.2.2, neg_le.1 hx.2.1⟩, fun x => ?_⟩
  · refine IsCompact.prod (Subtype.isCompact_iff.2 ?_) isCompact_Icc
    have h1 : IsClosed {q : Z × Z | (q.1 ∈ boundary ι κ ∧ q.2 ∈ boundary ι κ) ∧
        ε / 2 ≤ dist q.1 q.2} := by
      have h2 : IsClosed (boundary ι κ) := isClosed_closure.inter isClosed_closure
      exact ((h2.preimage continuous_fst).inter (h2.preimage continuous_snd)).inter
        (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    convert! h1.isCompact
    ext q
    refine ⟨?_, fun ⟨⟨h3, h4⟩, h5⟩ => ⟨⟨q, h3, h4, ?_⟩, h5, rfl⟩⟩
    · rintro ⟨q, h3, rfl⟩
      exact ⟨⟨q.2.1, q.2.2.1⟩, h3⟩
    · exact dist_pos.1 (by linarith)
  · obtain ⟨g, h1, h2⟩ := hT _ x.1.2 x.2
    refine ⟨g, mem_interior.2 ⟨{q : lines ι κ | ε / 2 < dist q.1.1 q.1.2} ×ˢ
      Ioo (-(T + 1)) (T + 1), Set.prod_mono (ofPred_subset_ofPred.2 fun _ => le_of_lt)
        Ioo_subset_Icc_self,
      (isOpen_lt continuous_const (by fun_prop)).prod isOpen_Ioo, ?_, ?_⟩⟩
    · exact (half_lt_self hε).trans_le h1
    · rw [smul_snd]
      have := abs_le.1 h2
      constructor <;> linarith

omit [Group G] [MulAction G Z] [ContinuousConstSMul G Z] [PseudoMetricSpace G] in
theorem _root_.FurtherNotions.FlowSpace.exists_bounds {C : Set (lines ι κ × ℝ)} (hC : IsCompact C) :
    ∃ ε > 0, ∃ T, ∀ x ∈ C, ε ≤ dist x.1.1.1 x.1.1.2 ∧ |x.2| ≤ T := by
  obtain ⟨ε, hε, hεC⟩ := hC.exists_forall_le' (f := fun x => dist x.1.1.1 x.1.1.2)
    (by fun_prop) (a := 0) fun x _ => dist_pos.2 x.1.2.2.2
  obtain ⟨T, hT⟩ := hC.exists_bound_of_continuousOn (f := fun x => x.2) (by fun_prop)
  exact ⟨ε, hε, T, fun x hx => ⟨hεC x hx, hT x hx⟩⟩

theorem finite_setOf_smul_mem (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂) {C : Set (lines ι κ × ℝ)}
    (hC : IsCompact C) :
    let _ := h𝓌.mulAction
    {g : G | ∃ x ∈ C, g • x ∈ C}.Finite := by
  intro _
  obtain ⟨ε, hε, T, hT⟩ := exists_bounds hC
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_abs_oddShift hε
  refine (h𝓌.metric.finite (2 * T + β)).subset ?_
  rintro g ⟨x, hx, hgx⟩
  have h1 := hβ 1 g (g • x.1) (h𝓌.twin.smul_mem_lines g x.1.2)
    (by rw [inv_one, one_smul, one_smul]; exact (hT _ hgx).1) (by simpa using (hT _ hx).1)
  have h2 : |oddShift ι ψ χ 1 g (g • (x.1 : Z × Z))| ≤ 2 * T := by
    have h3 := abs_le.1 (hT _ hx).2
    have h4 := abs_le.1 (hT _ hgx).2
    have h5 : (g • x).2 = x.2 + oddShift ι ψ χ 1 g (g • (x.1 : Z × Z)) := rfl
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact h1.trans (by linarith)

/-- The group and the reversal preserve a proper metric that follows the metric of the group. -/
theorem exists_metric [CompactSpace Z] (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂) :
    let _ := h𝓌.mulAction
    ∃ m : MetricSpace (lines ι κ × ℝ),
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd ∧
      @ProperSpace _ m.toPseudoMetricSpace ∧
      (∀ (g : G) (x y : lines ι κ × ℝ), m.dist (g • x) (g • y) = m.dist x y) ∧
      (∀ x y : lines ι κ × ℝ, m.dist (reversal x) (reversal y) = m.dist x y) ∧
      (∃ L C, ∀ q s t, m.dist (q, s) (q, t) ≤ |s - t| + C ∧
        |s - t| ≤ L * m.dist (q, s) (q, t) + C) ∧
      ∃ K : Set (lines ι κ × ℝ), IsCompact K ∧ (∀ x, ∃ g : G, g⁻¹ • x ∈ K) ∧
        ∃ C, ∀ (g h : G) x y, x ∈ K → y ∈ K → |m.dist (g • x) (h • y) - dist g h| ≤ C := by
  intro _
  have := h𝓌.continuousConstSMul
  obtain ⟨K, hK, hKR, hKc⟩ := h𝓌.exists_isCompact_cover
  have hℓ : ∀ g : G, (⌈dist 1 g⌉₊ : ℝ) = dist 1 g := fun g => by
    obtain ⟨n, c, h0, hn, hc⟩ := h𝓌.metric.exists_segment 1 g
    rw [← h0, ← hn, hc 0 n.zero_le n le_rfl, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast,
      Nat.ceil_natCast]
  have hinv : ∀ g : G, dist 1 g⁻¹ = dist 1 g := fun g => by
    rw [← h𝓌.metric.dist_mul g, mul_one, mul_inv_cancel, dist_comm]
  have hmul : ∀ g h : G, ⌈dist 1 (g * h)⌉₊ ≤ ⌈dist 1 g⌉₊ + ⌈dist 1 h⌉₊ := fun g h => by
    have h1 := dist_triangle 1 g (g * h)
    have h2 := h𝓌.metric.dist_mul g 1 h
    rw [mul_one] at h2
    rw [h2, ← hℓ, ← hℓ g, ← hℓ h] at h1
    exact_mod_cast h1
  have hball : ∀ n : ℕ, {g : G | ⌈dist 1 g⌉₊ ≤ n}.Finite := fun n =>
    (h𝓌.metric.finite n).subset fun g hg => (hℓ g).symm.trans_le (Nat.cast_le.2 hg)
  obtain ⟨m₀, h1, h2, h3, c, h4⟩ := exists_invariant_metric (G := G) (X := lines ι κ × ℝ)
    (fun g => by rw [hinv]) hmul hball hK hKc fun C hC => h𝓌.finite_setOf_smul_mem hC
  obtain ⟨m, hm1, hm2, hm⟩ := exists_dist_eq_max h1 h2 continuous_reversal
  have h4 : ∀ (g h : G) x y, x ∈ K → y ∈ K → |m.dist (g • x) (h • y) - dist g h| ≤ c := by
    intro g h x y hx hy
    have hℓ' : (⌈dist 1 (g⁻¹ * h)⌉₊ : ℝ) = dist g h := by
      rw [hℓ, ← h𝓌.metric.dist_mul g, mul_one, mul_inv_cancel_left]
    have h5 := abs_le.1 (h4 g h x y hx hy)
    have h6 := abs_le.1 (h4 g h _ _ (hKR x hx) (hKR y hy))
    rw [hℓ'] at h5 h6
    rw [hm, h𝓌.reversal_smul, h𝓌.reversal_smul]
    exact abs_le.2 ⟨h5.1.trans (sub_le_sub_right (le_max_left _ _) _),
      sub_le_iff_le_add'.2 (max_le (by linarith) (by linarith))⟩
  refine ⟨m, hm1, hm2, fun g x y => ?_, fun x y => ?_, ?_, K, hK,
    fun x => (hKc x).imp fun g hg => interior_subset hg, c, h4⟩
  · rw [hm, hm, h𝓌.reversal_smul, h𝓌.reversal_smul, h3, h3]
  · rw [hm, hm, reversal_reversal, reversal_reversal, max_comm]
  obtain ⟨ε, hε, T, hT⟩ := exists_bounds hK
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_abs_oddShift hε
  obtain ⟨N, C, hN⟩ := h𝓌.exists_abs_oddShift_le hε
  have h5 : ∀ (q : lines ι κ) s t, ∃ g h, |m.dist (q, s) (q, t) - dist g h| ≤ c ∧
      dist g h ≤ |s - t| + 2 * T + β ∧ |s - t| ≤ N * dist g h + C + 2 * T := fun q s t => by
    obtain ⟨g, hg⟩ := hKc (q, s)
    obtain ⟨h, hh⟩ := hKc (q, t)
    have h6 := hT _ (interior_subset hg)
    have h7 := hT _ (interior_subset hh)
    refine ⟨g, h, ?_, ?_, ?_⟩
    · have := h4 g h _ _ (interior_subset hg) (interior_subset hh)
      rwa [smul_inv_smul, smul_inv_smul] at this
    all_goals
      rw [smul_snd] at h6 h7
      have h8 := abs_le.1 h6.2
      have h9 := abs_le.1 h7.2
      have h10 := h𝓌.oddShift_add 1 g h q.2
    · have h11 := hβ g h q q.2 h6.1 h7.1
      have h12 : |oddShift ι ψ χ g h q| ≤ |s - t| + 2 * T :=
        abs_le.2 ⟨by linarith [le_abs_self (s - t)], by linarith [neg_le_abs (s - t)]⟩
      linarith
    · have h11 := hN g h q q.2 h6.1 h7.1
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 h11]
  refine ⟨|N|, max (2 * T + β + c) (|N| * c + C + 2 * T), fun q s t => ?_⟩
  obtain ⟨g, h, h6, h7, h8⟩ := h5 q s t
  have h6 := abs_le.1 h6
  have h9 : N * dist g h ≤ |N| * (m.dist (q, s) (q, t) + c) :=
    mul_le_mul (le_abs_self N) (by linarith) dist_nonneg (abs_nonneg N)
  constructor
  · linarith [le_max_left (2 * T + β + c) (|N| * c + C + 2 * T)]
  · linarith [le_max_right (2 * T + β + c) (|N| * c + C + 2 * T)]

/-- The pairs with a coordinate are homeomorphic to a proper metric space on which the group acts by
isometries, properly and cocompactly.  The reversal is an isometry of it, too. -/
theorem exists_space {Z : Type v} [MetricSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
    [CompactSpace Z] {ι κ : G → Z} (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂) :
    ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X) (_ : MulAction G X)
      (_ : IsIsometricSMul G X) (e : X ≃ₜ lines ι κ × ℝ) (R : X ≃ᵢ X),
      (∀ x, e (R x) = reversal (e x)) ∧ (∀ (g : G) x, R (g • x) = g • R x) ∧
      (∀ (g : G) x, ((e (g • x)).1 : Z × Z) = g • ((e x).1 : Z × Z)) ∧
      (∀ (g : G) x, (e (g⁻¹ • x)).2 = (e x).2 - oddShift ι ψ χ 1 g (e x).1) ∧
      (∀ C : Set X, IsCompact C → {g : G | ∃ x ∈ C, g • x ∈ C}.Finite) ∧
      (∃ L C, ∀ x y, (e x).1 = (e y).1 → dist x y ≤ |(e x).2 - (e y).2| + C ∧
        |(e x).2 - (e y).2| ≤ L * dist x y + C) ∧
      ∃ K : Set X, IsCompact K ∧ (∀ x : X, ∃ g : G, g⁻¹ • x ∈ K) ∧
        ∃ C, ∀ (g h : G) (x y : X), x ∈ K → y ∈ K → |dist (g • x) (h • y) - dist g h| ≤ C := by
  let a := h𝓌.mulAction
  obtain ⟨m, hm, h1, h2, hR, ⟨L, C, h3⟩, K, hK, h4⟩ := h𝓌.exists_metric
  let m' := m.replaceTopology hm.symm
  have hm' : m' = m := m.replaceTopology_eq hm.symm
  let _ := m'.toPseudoMetricSpace
  let _ := m'.toPseudoMetricSpace.toPseudoEMetricSpace
  let R : lines ι κ × ℝ ≃ᵢ lines ι κ × ℝ :=
    ⟨⟨reversal, reversal, reversal_reversal, reversal_reversal⟩, .of_dist_eq hR⟩
  refine ⟨lines ι κ × ℝ, m', by rwa [hm'], a, ⟨fun g => .of_dist_eq (h2 g)⟩, .refl _, R,
    fun _ => rfl, fun g x => h𝓌.reversal_smul g x, fun _ _ => rfl, fun g x => h𝓌.smul_snd g x,
    fun C hC => h𝓌.finite_setOf_smul_mem hC, ?_, K, hK, h4⟩
  refine ⟨L, C, fun x y hxy => ?_⟩
  obtain ⟨q, s⟩ := x
  obtain ⟨q, t⟩ := y
  obtain rfl : _ = q := hxy
  exact h3 _ s t

end IsWeights

end FurtherNotions.FlowSpace
