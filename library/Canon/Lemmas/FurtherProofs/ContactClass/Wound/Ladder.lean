/-
Lemmas only: non-negative domains at the longitude that winds forth and back.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Generators
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Rungs

/-!
# The ladder

The domain of a disc or a triangle jumps across the wound longitude by a constant, changed by one
at the two generators that are the ends of its edge there.  So its values along a radius are known
up to three numbers.  If it is non-negative, most of them vanish when the value on one side of the
last turn of the returning longitude does: no disc leads from the returning to the falling
longitude, and in the last turn of the returning longitude the discs at the two sides are not the
same.

## Main definitions

* `FloerAnalysis.Surgery.IsPassed`: the passages before a point of the wound longitude.
* `FloerAnalysis.Surgery.WindingFrame.IsEdgeDomain`: non-negative functions with the jumps of an
  edge.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isEdgeDomain_of_isDomain`, `isEdgeDomain_of_isTriangleDomain`:
  domains of discs and triangles.
* `FloerAnalysis.Surgery.WindingFrame.IsEdgeDomain.exists_ladder`: the values along a radius.
* `FloerAnalysis.Surgery.WindingFrame.IsEdgeDomain.bumpPoint_ne_zero`: nothing leads from the
  returning to the falling longitude.
* `FloerAnalysis.Surgery.WindingFrame.IsEdgeDomain.eq_zero_of_bumpPoint_one`,
  `eq_zero_of_bumpPoint_zero`, `eq_zero_of_fall`: the last turn.
* `FloerAnalysis.Surgery.WindingFrame.IsEdgeDomain.bumpPoint_eq_zero_iff_return`,
  `bumpPoint_eq_zero_iff_fall`: the other turns.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- The point `u` of the wound longitude comes after the first `r` passages of its falling part,
and on the returning part after those with at least `s` full turns left. -/
def IsPassed (n : ℕ) (ε : ℝ) (u : Circle) (r s : ℕ) : Prop :=
  ∃ t ∈ Ico (0 : ℝ) (7 / 8), Circle.exp t = u ∧
    ∀ m < n, (fallHeight n (m + ε) ≤ t ↔ m < r) ∧ (returnHeight n (m + ε) ≤ t ↔ s ≤ m)

/-- The passages of an edge between two points of the band. -/
theorem exists_crossCount_eq {s₁ s₂ t₁ t₂ : ℝ} (h₁ : Circle.exp s₁ = Circle.exp t₁)
    (h₂ : Circle.exp s₂ = Circle.exp t₂) (ht₁ : t₁ ∈ Ico (0 : ℝ) (7 / 8))
    (ht₂ : t₂ ∈ Ico (0 : ℝ) (7 / 8)) : ∃ N : ℤ, ∀ θ ∈ Ioo 0 (2 * π),
      crossCount θ s₁ s₂ = N + (if θ ≤ t₂ then 1 else 0) - if θ ≤ t₁ then 1 else 0 := by
  obtain ⟨k₁, rfl⟩ := Circle.exp_eq_exp.1 h₁
  obtain ⟨k₂, rfl⟩ := Circle.exp_eq_exp.1 h₂
  refine ⟨k₂ - k₁, fun θ hθ => ?_⟩
  have hπ := Real.pi_gt_three
  have key : ∀ t ∈ Ico (0 : ℝ) (7 / 8), ∀ k : ℤ, crossCount θ 0 (t + k * (2 * π)) =
      k + (if θ ≤ t then 1 else 0) := fun t ht k => by
    rw [← crossCount_add θ 0 t, DomainDetermines.crossCount_add_int_mul, crossCount_zero_left
      (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      (abs_lt.2 ⟨by linarith [hθ.2, ht.1], by linarith [hθ.1, ht.2]⟩), if_neg hθ.1.not_ge]
    ring
  rw [← crossCount_add θ _ 0, crossCount_swap, key t₁ ht₁, key t₂ ht₂]
  ring

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  [RiemannSurface S]

omit [RiemannSurface S] in
/-- The turns of a crossing are past the passage after its full turns. -/
theorem IsGap.add_lt_turnsAt {ε : ℝ} (hε : F.IsGap ε) {i : Fin d} {u : Circle}
    (h : F.core F.μ u ∈ range (F.lower i)) (k : ℕ) : k + ε < F.turnsAt u k := by
  have hπ := Real.two_pi_pos
  have h1 : coreLevel F.s₀ u < F.s₀ - 2 * π * ε := by
    by_contra! hle
    exact hε.2 i _ ⟨hle, (coreLevel_mem F.s₀ u).2.le⟩ (F.core_self_mem_iff.1 h)
  have h2 := F.sub_turnsAt u k
  nlinarith

omit [RiemannSurface S] in
/-- **The passages at a generator of the falling longitude.** -/
theorem IsGap.isPassed_fallTuple {n k : ℕ} {ε : ℝ} (hε : F.IsGap ε) {σ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n) :
    IsPassed n ε (F.fallTuple n σ k F.μ) (k + 1) n := by
  obtain ⟨p, hp⟩ := hσ
  obtain ⟨h1, h2⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
  refine ⟨_, ⟨h1.1.le, by linarith [h1.2]⟩, by rw [fallTuple, update_self], fun m hm => ?_⟩
  obtain ⟨h3, h4⟩ := fallHeight_spec (add_mem_Ioo hε.1 hm)
  obtain ⟨h5, -⟩ := returnHeight_spec (add_mem_Ioo hε.1 hm)
  refine ⟨?_, iff_of_false (by linarith [h5.1, h1.2]) (by omega)⟩
  rw [← (strictMonoOn_bumpTurns (n := n) (by omega)).le_iff_le (Ioo_subset_Icc_self h3)
    (Ioo_subset_Icc_self h1), h4, h2, Nat.lt_succ_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h6 : (m : ℝ) < k + 1 := by linarith [(F.turnsAt_mem (hp F.μ) k).2, hε.1.1]
    have h7 : m < k + 1 := by exact_mod_cast h6
    omega
  · have h6 : (m : ℝ) ≤ k := by exact_mod_cast h
    linarith [hε.add_lt_turnsAt (hp F.μ) k]

omit [RiemannSurface S] in
/-- **The passages at a generator of the returning longitude.** -/
theorem IsGap.isPassed_returnTuple {n k : ℕ} {ε : ℝ} (hε : F.IsGap ε) {σ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n) :
    IsPassed n ε (F.returnTuple n σ k F.μ) n (k + 1) := by
  obtain ⟨p, hp⟩ := hσ
  obtain ⟨h1, h2⟩ := returnHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
  refine ⟨_, ⟨by linarith [h1.1], h1.2⟩, by rw [returnTuple, update_self], fun m hm => ?_⟩
  obtain ⟨h3, -⟩ := fallHeight_spec (add_mem_Ioo hε.1 hm)
  obtain ⟨h5, h6⟩ := returnHeight_spec (add_mem_Ioo hε.1 hm)
  refine ⟨iff_of_true (by linarith [h3.2, h1.1]) hm, ?_⟩
  rw [← (strictAntiOn_bumpTurns (n := n) (by omega)).le_iff_ge (Ioo_subset_Icc_self h1)
    (Ioo_subset_Icc_self h5), h6, h2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h7 : (k : ℝ) < m := by linarith [hε.add_lt_turnsAt (hp F.μ) k]
    have h8 : k < m := by exact_mod_cast h7
    omega
  · have h7 : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith [(F.turnsAt_mem (hp F.μ) k).2, hε.1.1]

/-- The distinguished point comes before all passages. -/
theorem isPassed_one {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (n : ℕ) : IsPassed n ε 1 0 n := by
  refine ⟨0, ⟨le_rfl, by norm_num⟩, Circle.exp_zero, fun m hm => ?_⟩
  obtain ⟨h3, -⟩ := fallHeight_spec (add_mem_Ioo hε hm)
  obtain ⟨h5, -⟩ := returnHeight_spec (add_mem_Ioo hε hm)
  exact ⟨iff_of_false h3.1.not_ge (by omega), iff_of_false (by linarith [h5.1]) (by omega)⟩

variable (F) in
/-- A non-negative function on the regions of the lower circles, the wound family and the cores
that jumps across the wound family by the passages of an edge from the points at `τ'` to those at
`τ`. -/
structure IsEdgeDomain (n : ℕ) (τ τ' : Fin d → Circle) (g : S → ℤ) : Prop where
  /-- It is constant on the regions. -/
  continuousOn : ContinuousOn g
    (circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)ᶜ
  /-- It is non-negative on them. -/
  nonneg : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core, 0 ≤ g p
  /-- It has the jumps of the edge. -/
  edge : HS.HasEdgeJumps g (F.wound (bumpShift n)) (circleSet F.lower ∪ circleSet F.core)
    (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ' j))
    (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ j))

/-- **The ladder.**  Along a radius of the wound longitude the values of such a function are given
by those at the foot of the falling and at the end of the returning part and by the jump of the
longitude outside the band. -/
theorem IsEdgeDomain.exists_ladder {n : ℕ} {τ τ' : Fin d → Circle} {g : S → ℤ}
    (hg : F.IsEdgeDomain n τ τ' g) (hn : 0 < n) {ε : ℝ} (hε : F.IsGap ε) {r s r' s' : ℕ}
    (hτ : IsPassed n ε (τ F.μ) r s) (hτ' : IsPassed n ε (τ' F.μ) r' s') :
    ∃ N a a' : ℤ, a = g (F.band F.μ (F.s₀ - 2 * π * ε, fallHeight n (rung ε 0))) ∧
      (∀ m ≤ n, 0 ≤ a - m * N - (min m r : ℕ) + (min m r' : ℕ)) ∧
      (∀ m ≤ n, 0 ≤ a' - m * N - (m - s : ℕ) + (m - s' : ℕ)) ∧
      a - n * N - (min n r : ℕ) + (min n r' : ℕ) = a' - n * N - (n - s : ℕ) + (n - s' : ℕ) ∧
      ∀ m < n, g (F.bumpPoint n m) =
        a' - (m + 1 : ℕ) * N - (m + 1 - s : ℕ) + (m + 1 - s' : ℕ) := by
  obtain ⟨θ, θ', hθ, hθ', hjump⟩ := hg.edge
  have hf := isShift_bumpShift n
  have hemb := isClosedEmbedding_mk_curves (F.isCurveFamily_wound hf)
  have e : Circle.exp (θ F.μ) = τ' F.μ :=
    congrFun (hemb.injective (a₁ := fun j => Circle.exp (θ j)) hθ) F.μ
  have e' : Circle.exp (θ' F.μ) = τ F.μ :=
    congrFun (hemb.injective (a₁ := fun j => Circle.exp (θ' j)) hθ') F.μ
  obtain ⟨t, ht, hte, h⟩ := hτ
  obtain ⟨t', ht', hte', h'⟩ := hτ'
  obtain ⟨N, hN⟩ := exists_crossCount_eq (e.trans hte'.symm) (e'.trans hte.symm) ht' ht
  have hoff : ∀ x ∈ Ioo (0 : ℝ) (7 / 8), ∀ m : ℕ, bumpTurns n x = m + ε →
      F.wound (bumpShift n) F.μ (Circle.exp x) ∉ circleSet F.lower ∪ circleSet F.core := by
    intro x hx m hm
    rw [F.wound_self_exp _ (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩), bumpShift, hm,
      show F.s₀ + -(2 * π * (m + ε)) = F.s₀ - 2 * π * ε + ((-m : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, (F.isBand _).periodic_int]
    exact hε.notMem hx.1 (by linarith [hx.2])
  have hpt : ∀ m, ∀ x ∈ Ioo (0 : ℝ) (7 / 8), bumpTurns n x = rung ε m →
      0 ≤ g (F.band F.μ (F.s₀ - 2 * π * ε, x)) := by
    intro m x hx hxm
    have hx1 : x < 1 := by linarith [hx.2]
    refine hg.nonneg _ ?_
    rintro ((h | h) | h)
    · exact hε.notMem hx.1 hx1 (Or.inl h)
    · obtain ⟨k, hk⟩ := exists_turns_of_mem_wound (abs_lt.2 ⟨by linarith [hx.1], hx1⟩) h
      obtain ⟨h1, h2⟩ := rung_mem hε.1 m
      rw [← hxm, hk] at h1 h2
      have h3 : ((m : ℤ) : ℝ) - 1 < k := by push_cast; linarith
      have h4 : (k : ℝ) < (m : ℤ) := by push_cast; linarith
      have h3' : (m : ℤ) - 1 < k := by exact_mod_cast h3
      have h4' : k < (m : ℤ) := by exact_mod_cast h4
      omega
    · exact hε.notMem hx.1 hx1 (Or.inr h)
  set A : ℕ → ℤ := fun m => g (F.band F.μ (F.s₀ - 2 * π * ε, fallHeight n (rung ε m)))
  set A' : ℕ → ℤ := fun m => g (F.band F.μ (F.s₀ - 2 * π * ε, returnHeight n (rung ε m)))
  have h1 : ∀ m ≤ n, A m = A 0 - m * N - (min m r : ℕ) + (min m r' : ℕ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hx, hv⟩ := fallHeight_spec (add_mem_Ioo hε.1 hm)
      have hx' := Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 7 / 8) hx
      have hs := hε.fall_step hg.continuousOn hm (hjump F.μ _ (hoff _ hx' m hv))
      rw [hN _ ⟨hx'.1, by linarith [hx'.2, Real.pi_gt_three]⟩] at hs
      simp only [(h m hm).1, (h' m hm).1] at hs
      change A (m + 1) = A m - _ at hs
      rw [hs, ih (by omega)]
      push_cast
      rw [add_mul, one_mul]
      split_ifs <;> omega
  have h2 : ∀ m ≤ n, A' m = A' 0 - m * N - (m - s : ℕ) + (m - s' : ℕ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hx, hv⟩ := returnHeight_spec (add_mem_Ioo hε.1 hm)
      have hx' := Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2) hx
      have hs := hε.return_step hg.continuousOn hm (hjump F.μ _ (hoff _ hx' m hv))
      rw [hN _ ⟨hx'.1, by linarith [hx'.2, Real.pi_gt_three]⟩] at hs
      simp only [(h m hm).2, (h' m hm).2] at hs
      change A' (m + 1) = A' m - _ at hs
      rw [hs, ih (by omega)]
      push_cast
      rw [add_mul, one_mul]
      split_ifs <;> omega
  refine ⟨N, A 0, A' 0, rfl, fun m hm => ?_, fun m hm => ?_, ?_, fun m hm => ?_⟩
  · obtain ⟨hx, hv⟩ := fallHeight_spec (rung_mem_Ioo hε.1 hn hm)
    rw [← h1 m hm]
    exact hpt m _ (Ioo_subset_Ioo_right (by norm_num) hx) hv
  · obtain ⟨hx, hv⟩ := returnHeight_spec (rung_mem_Ioo hε.1 hn hm)
    rw [← h2 m hm]
    exact hpt m _ (Ioo_subset_Ioo_left (by norm_num) hx) hv
  · rw [← h1 n le_rfl, ← h2 n le_rfl]
    exact hε.top_eq hg.continuousOn hn
  · rw [← h2 (m + 1) hm]
    exact hε.bumpPoint_eq hg.continuousOn hm

section Domains

variable {n : ℕ} {τ τ' : Fin d → Circle} {g : S → ℤ} {x y v : SymmetricProductSpace S d}
  (hx : x = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ j))
  (hy : y = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ' j))
include hx hy

/-- The domain of a class of discs, if it is non-negative. -/
theorem isEdgeDomain_of_isDomain [Nonempty S]
    {φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n))) x y}
    (hg : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ g)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), 0 ≤ g p) :
    F.IsEdgeDomain n τ τ' g := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  have hAc : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range
  have hWc : IsClosed (circleSet (F.wound (bumpShift n))) :=
    isClosed_iUnion_of_finite hw.isClosed_range
  obtain ⟨-, -, s, t, -, -, hs, ht, -, hj⟩ := exists_boundary_jumps F.isCurveFamily_lower hw hg
  exact ⟨(continuousOn_of_forall_connectedComponentIn (hAc.union hWc).isOpen_compl
    fun u hu v hv => hg.eq_of_mem_connectedComponentIn F.isCurveFamily_lower.isClosed_range
      hw.isClosed_range hu hv).mono fun p hp h => hp (Or.inl h),
    fun p hp => hpos p fun h => hp (Or.inl h),
    s, t, hs.trans hy, ht.trans hx, fun k θ h => hj k θ fun j hj =>
      h (Or.inl (mem_iUnion.2 ⟨j, hj⟩))⟩

/-- The domain of a triangle, if it is non-negative. -/
theorem isEdgeDomain_of_isTriangleDomain
    (hg : HS.IsTriangleDomain F.lower (F.wound (bumpShift n)) F.core x y v g)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core,
      0 ≤ g p) : F.IsEdgeDomain n τ τ' g := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  have hc := hg.const
  rw [regions_eq_compl] at hc
  refine ⟨continuousOn_of_forall_connectedComponentIn (((isClosed_iUnion_of_finite
    F.isCurveFamily_lower.isClosed_range).union (isClosed_iUnion_of_finite
      hw.isClosed_range)).union (isClosed_iUnion_of_finite
        F.isCurveFamily_core.isClosed_range)).isOpen_compl hc, hpos, ?_⟩
  obtain ⟨s, t, hs, ht, hj⟩ := hg.upper
  exact ⟨s, t, hs.trans hy, ht.trans hx, hj⟩

end Domains

section Lines

variable {n k k' : ℕ} {σ σ' : Fin d → Circle} {g : S → ℤ} (hn : 3 ≤ n)
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
  (hσ' : IsCrossingTuple (range ∘ F.lower) F.core σ')
include hn hσ

/-- **From the returning longitude to the falling one**, or to the distinguished point, such a
function is positive on both sides of the last turn. -/
theorem IsEdgeDomain.bumpPoint_ne_zero (hk : k + 1 < n) {τ' : Fin d → Circle} {r' : ℕ}
    (hg : F.IsEdgeDomain n (F.returnTuple n σ k) τ' g)
    (hτ' : ∀ ε, F.IsGap ε → IsPassed n ε (τ' F.μ) r' n) :
    g (F.bumpPoint n 0) ≠ 0 ∧ g (F.bumpPoint n 1) ≠ 0 := by
  obtain ⟨ε, hε⟩ := F.exists_isGap
  obtain ⟨N, -, a', -, -, h2, -, h4⟩ := hg.exists_ladder (by omega) hε
    (hε.isPassed_returnTuple hσ (by omega)) (hτ' ε hε)
  have p0 := h2 0 (by omega)
  have p1 := h2 1 (by omega)
  have p2 := h2 2 (by omega)
  have p3 := h2 3 (by omega)
  have p4 := h2 (k + 2) (by omega)
  rw [h4 0 (by omega), h4 1 (by omega)]
  constructor <;>
  · intro h
    obtain rfl : N = 0 := by omega
    rw [mul_zero] at p4
    omega

include hσ'

/-- **To the last turn of the returning longitude.**  If such a function vanishes before that turn,
it comes from that turn. -/
theorem IsEdgeDomain.eq_zero_of_bumpPoint_one (hk : k + 1 < n)
    (hg : F.IsEdgeDomain n (F.returnTuple n σ k) (F.returnTuple n σ' 0) g)
    (h0 : g (F.bumpPoint n 1) = 0) : k = 0 := by
  obtain ⟨ε, hε⟩ := F.exists_isGap
  obtain ⟨N, -, a', -, -, h2, -, h4⟩ := hg.exists_ladder (by omega) hε
    (hε.isPassed_returnTuple hσ (by omega)) (hε.isPassed_returnTuple hσ' (by omega))
  have p0 := h2 0 (by omega)
  have p3 := h2 3 (by omega)
  have p4 := h2 (k + 2) (by omega)
  rw [h4 1 (by omega)] at h0
  by_contra hk0
  obtain rfl : N = 1 := by omega
  rw [mul_one] at p4
  omega

/-- **From the last turn of the returning longitude.**  If such a function vanishes after that
turn, it goes to that turn. -/
theorem IsEdgeDomain.eq_zero_of_bumpPoint_zero (hk' : k' + 1 < n)
    (hg : F.IsEdgeDomain n (F.returnTuple n σ 0) (F.returnTuple n σ' k') g)
    (h0 : g (F.bumpPoint n 0) = 0) : k' = 0 := by
  obtain ⟨ε, hε⟩ := F.exists_isGap
  obtain ⟨N, -, a', -, -, h2, -, h4⟩ := hg.exists_ladder (by omega) hε
    (hε.isPassed_returnTuple hσ (by omega)) (hε.isPassed_returnTuple hσ' (by omega))
  have p0 := h2 0 (by omega)
  have p2 := h2 2 (by omega)
  rw [h4 0 (by omega)] at h0
  omega

/-- **From the first turn of the falling longitude.**  If such a function vanishes after the last
turn of the returning longitude, it goes to that turn. -/
theorem IsEdgeDomain.eq_zero_of_fall (hk' : k' + 1 < n)
    (hg : F.IsEdgeDomain n (F.fallTuple n σ 0) (F.returnTuple n σ' k') g)
    (h0 : g (F.bumpPoint n 0) = 0) : k' = 0 := by
  obtain ⟨ε, hε⟩ := F.exists_isGap
  obtain ⟨N, a, a', -, h1, h2, h3, h4⟩ := hg.exists_ladder (by omega) hε
    (hε.isPassed_fallTuple hσ (by omega)) (hε.isPassed_returnTuple hσ' (by omega))
  have q0 := h1 0 (by omega)
  have p0 := h2 0 (by omega)
  have p2 := h2 2 (by omega)
  rw [h4 0 (by omega)] at h0
  by_contra hk0
  obtain rfl : N = 0 := by omega
  rw [mul_zero] at h3
  omega

/-- **Between turns of the returning longitude** that are not the last one such a function vanishes
on one side of the last turn if on the other one. -/
theorem IsEdgeDomain.bumpPoint_eq_zero_iff_return (hk : k + 1 < n) (hk' : k' + 1 < n) (hk0 : 0 < k)
    (hk0' : 0 < k') (hg : F.IsEdgeDomain n (F.returnTuple n σ k) (F.returnTuple n σ' k') g) :
    g (F.bumpPoint n 1) = 0 ↔ g (F.bumpPoint n 0) = 0 := by
  obtain ⟨ε, hε⟩ := F.exists_isGap
  obtain ⟨N, -, a', -, -, h2, -, h4⟩ := hg.exists_ladder (by omega) hε
    (hε.isPassed_returnTuple hσ (by omega)) (hε.isPassed_returnTuple hσ' (by omega))
  have p0 := h2 0 (by omega)
  have p2 := h2 2 (by omega)
  have p3 := h2 3 (by omega)
  have p4 := h2 (k + 2) (by omega)
  rw [h4 0 (by omega), h4 1 (by omega)]
  refine ⟨fun h => ?_, fun h => by omega⟩
  by_contra h'
  obtain rfl : N = 1 := by omega
  rw [mul_one] at p4
  omega

/-- **Between turns of the falling longitude** likewise. -/
theorem IsEdgeDomain.bumpPoint_eq_zero_iff_fall (hk : k + 1 < n) (hk' : k' + 1 < n)
    (hg : F.IsEdgeDomain n (F.fallTuple n σ k) (F.fallTuple n σ' k') g) :
    g (F.bumpPoint n 1) = 0 ↔ g (F.bumpPoint n 0) = 0 := by
  obtain ⟨ε, hε⟩ := F.exists_isGap
  obtain ⟨N, -, a', -, -, h2, -, h4⟩ := hg.exists_ladder (by omega) hε
    (hε.isPassed_fallTuple hσ (by omega)) (hε.isPassed_fallTuple hσ' (by omega))
  have p0 := h2 0 (by omega)
  have p2 := h2 2 (by omega)
  have p3 := h2 3 (by omega)
  rw [h4 0 (by omega), h4 1 (by omega)]
  omega

end Lines

end WindingFrame

end FloerAnalysis.Surgery

end
