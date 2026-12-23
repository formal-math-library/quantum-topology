/-
The two regions between two circles that meet twice.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateCrossing
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The two regions between two circles that meet twice

Let two circles with heights cross in two points and let a function, constant near each point off
them, change by one or minus one across each.  If it takes the values one and minus one next to one
crossing, then these belong to opposite quarters there, the others carry zero, and the two
components of the complement at the opposite quarters lie each on one side of each circle, along
one of the two arcs of it.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsSided`: a height of a set with two connected sides at each point.
* `FloerTheory.AbsoluteGrading.HasUnitJump`: a function changes by one or minus one across a set.
* `FloerTheory.AbsoluteGrading.IsHeightCrossing`: two heights near a crossing.
* `FloerTheory.AbsoluteGrading.IsLensRegion`: a region between two arcs.

## Main results

* `FloerTheory.AbsoluteGrading.exists_isLensRegion`: the two regions.
-/

open scoped Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S]

/-- The function `g` is a height of `B`: near each point of `B` it vanishes on `B` alone and its
two sides are connected and come up to the point. -/
def IsSided (B : Set S) (g : S → ℝ) : Prop :=
  ∀ K, IsClosed K → ∀ x ∈ B, x ∉ K → ∃ N ∈ 𝓝 x, Disjoint N K ∧ (∀ y ∈ N, g y = 0 ↔ y ∈ B) ∧
    IsPreconnected (N ∩ {y | 0 < g y}) ∧ IsPreconnected (N ∩ {y | g y < 0}) ∧
    x ∈ closure (N ∩ {y | 0 < g y}) ∧ x ∈ closure (N ∩ {y | g y < 0})

/-- Off `C` the function `P` changes by one or minus one across `B`, whose height is `g`. -/
def HasUnitJump (B C : Set S) (g : S → ℝ) (P : S → ℤ) : Prop :=
  ∀ x ∈ B, x ∉ C → ∀ N ∈ 𝓝 x, ∀ p m : ℤ, (∀ y ∈ N, 0 < g y → P y = p) →
    (∀ y ∈ N, g y < 0 → P y = m) → (p - m).natAbs = 1

/-- In the open set `U` about the crossing `q` of the curves `γ` and `δ` the heights vanish on
these alone, the quarters are connected, and each curve passes through the zero of the other's
height with a speed. -/
structure IsHeightCrossing (γ δ : ℝ → S) (g h : S → ℝ) (q : S) (U : Set S) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- It contains the crossing. -/
  mem : q ∈ U
  /-- The first height is continuous. -/
  continuousOn_left : ContinuousOn g U
  /-- The second height is continuous. -/
  continuousOn_right : ContinuousOn h U
  /-- The first height vanishes on the first curve alone. -/
  left_eq_zero_iff : ∀ x ∈ U, g x = 0 ↔ x ∈ range γ
  /-- The second height vanishes on the second curve alone. -/
  right_eq_zero_iff : ∀ x ∈ U, h x = 0 ↔ x ∈ range δ
  /-- The quarters are connected. -/
  isPreconnected_quarter : ∀ σ τ : ℝ, σ ≠ 0 → τ ≠ 0 →
    IsPreconnected (U ∩ {x | 0 < σ * g x ∧ 0 < τ * h x})
  /-- The first curve passes the second with a speed. -/
  speed_left : ∃ a d, γ a = q ∧ d ≠ 0 ∧ HasDerivAt (fun s => h (γ s)) d a
  /-- The second curve passes the first with a speed. -/
  speed_right : ∃ c d, δ c = q ∧ d ≠ 0 ∧ HasDerivAt (fun s => g (δ s)) d c

/-- The open connected set `R` off the curves `γ` and `δ` lies between an arc of each, on the
positive side of both heights, and away from `W`. -/
structure IsLensRegion (R W : Set S) (γ δ : ℝ → S) (g h : S → ℝ) : Prop where
  /-- The region is open. -/
  isOpen : IsOpen R
  /-- The region is connected. -/
  isPreconnected : IsPreconnected R
  /-- The region is off the curves. -/
  subset_compl : R ⊆ (range γ ∪ range δ)ᶜ
  /-- The region is bounded by the curves. -/
  frontier_subset : frontier R ⊆ range γ ∪ range δ
  /-- The closure avoids the set left out. -/
  disjoint_closure : Disjoint (closure R) W
  /-- The arc of the first curve. -/
  exists_arc_left : ∃ a a', a < a' ∧ a' < a + 2 * π ∧ range γ ∩ range δ = {γ a, γ a'} ∧
    closure R ∩ range γ ⊆ γ '' Icc a a' ∧
    ∀ s ∈ Ioo a a', γ s ∉ range δ ∧ ∀ᶠ y in 𝓝 (γ s), y ∈ R ↔ 0 < g y
  /-- The arc of the second curve. -/
  exists_arc_right : ∃ c c', c < c' ∧ c' < c + 2 * π ∧ range δ ∩ range γ = {δ c, δ c'} ∧
    closure R ∩ range δ ⊆ δ '' Icc c c' ∧
    ∀ s ∈ Ioo c c', δ s ∉ range γ ∧ ∀ᶠ y in 𝓝 (δ s), y ∈ R ↔ 0 < h y
  /-- The region is on the positive side of the first curve. -/
  eventually_pos_left : ∀ x ∈ range γ, ∀ᶠ y in 𝓝 x, y ∈ R → 0 < g y
  /-- The region is on the positive side of the second curve. -/
  eventually_pos_right : ∀ x ∈ range δ, ∀ᶠ y in 𝓝 x, y ∈ R → 0 < h y

variable {B C R W : Set S} {γ δ : ℝ → S} {g h : S → ℝ} {P : S → ℤ} {q : S} {U : Set S}

theorem IsSided.neg (hB : IsSided B g) : IsSided B (-g) := fun K hK x hx hxK => by
  obtain ⟨N, hN, hd, h0, hp, hm, hcp, hcm⟩ := hB K hK x hx hxK
  refine ⟨N, hN, hd, fun y hy => by simpa using h0 y hy, ?_, ?_, ?_, ?_⟩ <;> simpa

theorem HasUnitJump.neg (hj : HasUnitJump B C g P) : HasUnitJump B C (-g) P :=
  fun x hx hxC N hN p m hp hm => by
    rw [← Int.natAbs_neg, neg_sub]
    exact hj x hx hxC N hN m p (fun y hy hg => hm y hy (by simpa using hg))
      fun y hy hg => hp y hy (by simpa using hg)

theorem IsHeightCrossing.swap (hU : IsHeightCrossing γ δ g h q U) :
    IsHeightCrossing δ γ h g q U where
  isOpen := hU.isOpen
  mem := hU.mem
  continuousOn_left := hU.continuousOn_right
  continuousOn_right := hU.continuousOn_left
  left_eq_zero_iff := hU.right_eq_zero_iff
  right_eq_zero_iff := hU.left_eq_zero_iff
  isPreconnected_quarter σ τ hσ hτ := by
    simpa only [and_comm] using hU.isPreconnected_quarter τ σ hτ hσ
  speed_left := hU.speed_right
  speed_right := hU.speed_left

theorem IsHeightCrossing.neg_left (hU : IsHeightCrossing γ δ g h q U) :
    IsHeightCrossing γ δ (-g) h q U where
  isOpen := hU.isOpen
  mem := hU.mem
  continuousOn_left := hU.continuousOn_left.neg
  continuousOn_right := hU.continuousOn_right
  left_eq_zero_iff x hx := by simpa using hU.left_eq_zero_iff x hx
  right_eq_zero_iff := hU.right_eq_zero_iff
  isPreconnected_quarter σ τ hσ hτ := by
    simpa using hU.isPreconnected_quarter (-σ) τ (neg_ne_zero.2 hσ) hτ
  speed_left := hU.speed_left
  speed_right := let ⟨c, d, hc, hd, hder⟩ := hU.speed_right
    ⟨c, -d, hc, neg_ne_zero.2 hd, hder.neg⟩

theorem IsHeightCrossing.neg_right (hU : IsHeightCrossing γ δ g h q U) :
    IsHeightCrossing γ δ g (-h) q U :=
  hU.swap.neg_left.swap

/-- A function constant near each point of an open set is constant on its connected parts. -/
theorem eq_of_isPreconnected {Q : Set S} (hQ : IsPreconnected Q)
    (hloc : ∀ x ∈ Q, ∀ᶠ y in 𝓝 x, P y = P x) {x y : S} (hx : x ∈ Q) (hy : y ∈ Q) : P x = P y :=
  hQ.constant (fun z hz => (continuousAt_const.congr
    ((hloc z hz).mono fun _ hw => hw.symm)).continuousWithinAt) hx hy

section Arc

variable (hsB : IsSided B g)
  (hjB : HasUnitJump B C g P) (hC : IsClosed C) (hR : R ⊆ (B ∪ C)ᶜ)
  (hRmax : ∀ Q, IsPreconnected Q → Q ⊆ (B ∪ C)ᶜ → (Q ∩ R).Nonempty → Q ⊆ R)
  {v : ℤ} (hv : ∀ x ∈ R, P x = v)
include hsB hjB hC hR hRmax hv

/-- A region that touches one side of an arc somewhere is that side all along it. -/
theorem eventually_mem_iff_of_arc {I : Set ℝ} (hI : IsPreconnected I) (hγ : Continuous γ)
    (hIB : MapsTo γ I (B \ C)) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (h0 : γ s₀ ∈ closure (R ∩ {y | 0 < g y})) :
    ∀ s ∈ I, ∀ᶠ y in 𝓝 (γ s), y ∈ R ↔ 0 < g y := by
  classical
  have key : ∀ s ∈ I, ∃ M ∈ 𝓝 (γ s), ∀ x ∈ M, x ∈ B → x ∉ C →
      (x ∈ closure (R ∩ {y | 0 < g y}) ↔ γ s ∈ closure (R ∩ {y | 0 < g y})) ∧
      (γ s ∈ closure (R ∩ {y | 0 < g y}) → ∀ y ∈ M, y ∈ R ↔ 0 < g y) := by
    intro s hs
    obtain ⟨N, hN, hd, hz, hp, hm, hcp, hcm⟩ := hsB C hC (γ s) (hIB hs).1 (hIB hs).2
    have hoff : ∀ y ∈ N, g y ≠ 0 → y ∉ B ∪ C := fun y hy hg h' =>
      h'.elim (fun h' => hg ((hz y hy).2 h')) (disjoint_left.1 hd hy)
    set Np := N ∩ {y | 0 < g y}
    set Nm := N ∩ {y | g y < 0}
    have hNp : Np ⊆ (B ∪ C)ᶜ := fun y hy => hoff y hy.1 (ne_of_gt hy.2)
    have hNm : Nm ⊆ (B ∪ C)ᶜ := fun y hy => hoff y hy.1 (ne_of_lt hy.2)
    refine ⟨interior N, interior_mem_nhds.2 hN, ?_⟩
    -- the region holds the positive side or none of it
    have hall : ∀ x ∈ interior N, x ∈ closure (R ∩ {y | 0 < g y}) → Np ⊆ R := fun x hx hc => by
      obtain ⟨y, hy, hyR⟩ := mem_closure_iff_nhds.1 hc _ (isOpen_interior.mem_nhds hx)
      exact hRmax Np hp hNp ⟨y, ⟨interior_subset hy, hyR.2⟩, hyR.1⟩
    have hback : Np ⊆ R → ∀ x ∈ interior N, x ∈ B → x ∉ C →
        x ∈ closure (R ∩ {y | 0 < g y}) := fun hNR x hx hxB hxC => by
      obtain ⟨M, -, hMd, -, -, -, hMc, -⟩ := hsB (C ∪ (interior N)ᶜ)
        (hC.union isOpen_interior.isClosed_compl) x hxB fun h' => h'.elim hxC fun h' => h' hx
      exact closure_mono (t := R ∩ {y | 0 < g y}) (fun y hy => ⟨hNR ⟨interior_subset
        (not_not.1 fun h' => disjoint_left.1 hMd hy.1 (Or.inr h')), hy.2⟩, hy.2⟩) hMc
    refine fun x hx hxB hxC => ⟨⟨fun hc => ?_, fun hc => ?_⟩, fun hc y hy => ?_⟩
    · exact hback (hall x hx hc) _ (mem_interior_iff_mem_nhds.2 hN) (hIB hs).1 (hIB hs).2
    · exact hback (hall _ (mem_interior_iff_mem_nhds.2 hN) hc) x hx hxB hxC
    · have hNR := hall _ (mem_interior_iff_mem_nhds.2 hN) hc
      refine ⟨fun hyR => ?_, fun hg => hNR ⟨interior_subset hy, hg⟩⟩
      rcases lt_trichotomy (g y) 0 with hg | hg | hg
      · exfalso
        have hsub := hRmax Nm hm hNm ⟨y, ⟨interior_subset hy, hg⟩, hyR⟩
        have := hjB _ (hIB hs).1 (hIB hs).2 N hN v v (fun z hz hg => hv z (hNR ⟨hz, hg⟩))
          fun z hz hg => hv z (hsub ⟨hz, hg⟩)
        simp at this
      · exact absurd (Or.inl ((hz y (interior_subset hy)).1 hg)) (hR hyR)
      · exact hg
  have hconst : ∀ s ∈ I, γ s ∈ closure (R ∩ {y | 0 < g y}) := by
    have hcont : ContinuousOn (fun s => decide (γ s ∈ closure (R ∩ {y | 0 < g y}))) I := by
      intro s hs
      obtain ⟨M, hM, hiff⟩ := key s hs
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds hM),
        self_mem_nhdsWithin] with t ht htI
      exact decide_eq_decide.2 (hiff _ ht (hIB htI).1 (hIB htI).2).1
    exact fun s hs => decide_eq_true_iff.1 ((hI.constant hcont hs hs₀).trans (decide_eq_true h0))
  intro s hs
  obtain ⟨M, hM, hiff⟩ := key s hs
  filter_upwards [hM] with y hy
  exact (hiff _ (mem_of_mem_nhds hM) (hIB hs).1 (hIB hs).2).2 (hconst s hs) y hy

end Arc

/-- The two arcs of a curve between its two points on a set: on one the height is positive near
the first point, on the other negative. -/
theorem exists_arcs (hγ : Continuous γ) (hγp : Periodic γ (2 * π))
    (hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π)) {q' : S} (hne : q ≠ q')
    (hset : range γ ∩ C = {q, q'}) {a₀ d : ℝ} (ha₀ : γ a₀ = q) (h0 : h q = 0) (hd : d ≠ 0)
    (hder : HasDerivAt (fun s => h (γ s)) d a₀) :
    ∃ a a', a < a' ∧ a' < a + 2 * π ∧ range γ ∩ C = {γ a, γ a'} ∧
      MapsTo γ (Ioo a a') (range γ \ C) ∧ MapsTo γ (Ioo a' (a + 2 * π)) (range γ \ C) ∧
      (∀ N ∈ 𝓝 q, ∃ s ∈ Ioo a a', γ s ∈ N ∧ 0 < h (γ s)) ∧
      ∀ N ∈ 𝓝 q, ∃ s ∈ Ioo a' (a + 2 * π), γ s ∈ N ∧ h (γ s) < 0 := by
  obtain ⟨x, hx⟩ : q' ∈ range γ := (hset.symm.subset (mem_insert_of_mem _ rfl)).1
  obtain ⟨a₁, ha₁, he⟩ := hγp.exists_mem_Ico Real.two_pi_pos x a₀
  have ha₁q : γ a₁ = q' := he.symm.trans hx
  have hlt : a₀ < a₁ := ha₁.1.lt_of_ne fun e => hne (by rw [← ha₀, ← ha₁q, e])
  have hfree : ∀ s, γ s ∈ C → (∃ k : ℤ, s - a₀ = k * (2 * π)) ∨ ∃ k : ℤ, s - a₁ = k * (2 * π) :=
    fun s hs => (hset.subset ⟨mem_range_self s, hs⟩).imp (fun e => hγi _ _ (e.trans ha₀.symm))
      fun e => hγi _ _ ((mem_singleton_iff.1 e).trans ha₁q.symm)
  have hI : ∀ s, (a₀ < s ∧ s < a₁) ∨ (a₁ - 2 * π < s ∧ s < a₀) ∨ (a₁ < s ∧ s < a₀ + 2 * π) →
      γ s ∈ range γ \ C := fun s hs => ⟨mem_range_self s, fun hC => by
    rcases hfree s hC with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    · have hk' : (k : ℝ) * (2 * π) < ((1 : ℤ) : ℝ) * (2 * π) ∧
          ((-1 : ℤ) : ℝ) * (2 * π) < k * (2 * π) := by
        rw [← hk]; push_cast
        rcases hs with h' | h' | h' <;> constructor <;>
          linarith [h'.1, h'.2, ha₁.2, hlt, Real.two_pi_pos]
      have h1 : k < 1 := Int.cast_lt.1 (lt_of_mul_lt_mul_right hk'.1 Real.two_pi_pos.le)
      have h2 : -1 < k := Int.cast_lt.1 (lt_of_mul_lt_mul_right hk'.2 Real.two_pi_pos.le)
      obtain rfl : k = 0 := by omega
      rw [Int.cast_zero, zero_mul, sub_eq_zero] at hk
      rcases hs with h' | h' | h' <;> linarith [h'.1, h'.2, hlt, ha₁.2]⟩
  have hq0 : h (γ a₀) = 0 := ha₀ ▸ h0
  -- the signs on the two sides of the first point
  have hright : ∀ᶠ s in 𝓝[>] a₀, 0 < d * h (γ s) := by
    filter_upwards [((hder.const_mul d).tendsto_slope.eventually (lt_mem_nhds
      (mul_self_pos.2 hd))).filter_mono (nhdsWithin_mono a₀ fun y (hy : y ∈ Ioi a₀) =>
        (mem_Ioi.1 hy).ne'), self_mem_nhdsWithin] with s hs hs'
    rw [slope_def_field, hq0, mul_zero, sub_zero] at hs
    exact (div_pos_iff.1 hs).elim And.left fun h' => absurd h'.2
        ((sub_nonneg.2 (mem_Ioi.1 hs').le).not_gt)
  have hleft : ∀ᶠ s in 𝓝[<] a₀, d * h (γ s) < 0 := by
    filter_upwards [((hder.const_mul d).tendsto_slope.eventually (lt_mem_nhds
      (mul_self_pos.2 hd))).filter_mono (nhdsWithin_mono a₀ fun y (hy : y ∈ Iio a₀) =>
        (mem_Iio.1 hy).ne), self_mem_nhdsWithin] with s hs hs'
    rw [slope_def_field, hq0, mul_zero, sub_zero] at hs
    exact (div_pos_iff.1 hs).elim (fun h' => absurd h'.2 ((sub_nonpos.2 (mem_Iio.1 hs').le).not_gt))
        And.left
  have hnear : ∀ N ∈ 𝓝 q, (∃ s ∈ Ioo a₀ a₁, γ s ∈ N ∧ 0 < d * h (γ s)) ∧
      ∃ s ∈ Ioo (a₁ - 2 * π) a₀, γ s ∈ N ∧ d * h (γ s) < 0 := fun N hN => by
    have hN' : ∀ᶠ s in 𝓝 a₀, γ s ∈ N := hγ.continuousAt.preimage_mem_nhds (ha₀.symm ▸ hN)
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (((hN'.filter_mono nhdsWithin_le_nhds).and hright).and
      (Ioo_mem_nhdsGT hlt)).exists
    obtain ⟨t, ⟨k1, k2⟩, k3⟩ := (((hN'.filter_mono nhdsWithin_le_nhds).and hleft).and
      (Ioo_mem_nhdsLT (show a₁ - 2 * π < a₀ from sub_lt_iff_lt_add.2 ha₁.2))).exists
    exact ⟨⟨s, h3, h1, h2⟩, t, k3, k1, k2⟩
  rcases hd.lt_or_gt with hd | hd
  · refine ⟨a₁ - 2 * π, a₀, sub_lt_iff_lt_add.2 ha₁.2, sub_lt_iff_lt_add.1 (sub_lt_sub_right hlt _),
      ?_,
      fun s hs => hI s
      (Or.inr (Or.inl hs)), fun s hs => hI s (Or.inl ⟨hs.1, hs.2.trans_le
          (le_sub_iff_add_le.1 le_rfl)⟩),
      fun N hN => ?_, fun N hN => ?_⟩
    · rw [hset, hγp.sub_eq, ha₀, ha₁q, pair_comm]
    · obtain ⟨-, t, ht, htN, hts⟩ := hnear N hN
      exact ⟨t, ht, htN, (mul_neg_iff.1 hts).elim (fun h' => absurd h'.1 hd.not_gt) And.right⟩
    · obtain ⟨⟨s, hs, hsN, hss⟩, -⟩ := hnear N hN
      exact ⟨s, ⟨hs.1, sub_lt_iff_lt_add.1 (sub_lt_sub_right hs.2 _)⟩, hsN, (mul_pos_iff.1 hss).elim
          (fun h' => absurd h'.1 hd.not_gt) And.right⟩
  · refine ⟨a₀, a₁, hlt, ha₁.2, by rw [hset, ha₀, ha₁q], fun s hs => hI s (Or.inl hs),
      fun s hs => hI s (Or.inr (Or.inr hs)), fun N hN => ?_, fun N hN => ?_⟩
    · obtain ⟨⟨s, hs, hsN, hss⟩, -⟩ := hnear N hN
      exact ⟨s, hs, hsN, (mul_pos_iff_of_pos_left hd).1 hss⟩
    · obtain ⟨-, t, ht, htN, hts⟩ := hnear N hN
      refine ⟨t + 2 * π, ⟨sub_lt_iff_lt_add.1 ht.1, add_lt_add_of_lt_of_le ht.2 le_rfl⟩, ?_, ?_⟩ <;>
          rw
          [hγp t]
      · exact htN
      · exact (mul_neg_iff.1 hts).elim And.right fun h' => absurd h'.1 hd.not_gt

/-- The value of the function in a quarter. -/
theorem IsHeightCrossing.eq_on_quarter (hU : IsHeightCrossing γ δ g h q U)
    (hloc : ∀ x ∉ range γ ∪ range δ, ∀ᶠ y in 𝓝 x, P y = P x) (σ τ : ℝ) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    U ∩ {x | 0 < σ * g x ∧ 0 < τ * h x} ⊆ (range γ ∪ range δ)ᶜ ∧
      ∀ x ∈ U ∩ {x | 0 < σ * g x ∧ 0 < τ * h x}, ∀ y ∈ U ∩ {x | 0 < σ * g x ∧ 0 < τ * h x},
        P x = P y := by
  have hsub : U ∩ {x | 0 < σ * g x ∧ 0 < τ * h x} ⊆ (range γ ∪ range δ)ᶜ := fun x hx hm => by
    rcases hm with hm | hm
    · simp [(hU.left_eq_zero_iff x hx.1).2 hm] at hx
    · simp [(hU.right_eq_zero_iff x hx.1).2 hm] at hx
  exact ⟨hsub, fun x hx y hy => eq_of_isPreconnected (hU.isPreconnected_quarter σ τ hσ hτ)
    (fun z hz => hloc z (hsub hz)) hx hy⟩

/-- A height crossing has points of the first curve on both sides of the second. -/
theorem IsHeightCrossing.exists_axis (hU : IsHeightCrossing γ δ g h q U)
    (hγ : Continuous γ) (hq : q ∈ range δ) {τ : ℝ} (hτ : τ ≠ 0) {N : Set S} (hN : N ∈ 𝓝 q) :
    ∃ s, γ s ∈ N ∧ γ s ∈ U ∧ 0 < τ * h (γ s) := by
  obtain ⟨a, d, ha, hd, hder⟩ := hU.speed_left
  have hq0 : h q = 0 := (hU.right_eq_zero_iff q hU.mem).2 hq
  have hd' := mul_ne_zero hτ hd
  have hev : ∀ᶠ s in 𝓝[≠] a, 0 < slope (fun s => τ * h (γ s)) a s * (τ * d) :=
    ((hder.const_mul τ).tendsto_slope.mul_const (τ * d)).eventually
      (lt_mem_nhds (mul_self_pos.2 hd'))
  have hmem : ∀ᶠ s in 𝓝 a, γ s ∈ N ∩ U := hγ.continuousAt.preimage_mem_nhds
    (ha.symm ▸ inter_mem hN (hU.isOpen.mem_nhds hU.mem))
  rcases hd'.lt_or_gt with hd' | hd'
  · obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (((hev.filter_mono (nhdsWithin_mono a fun y (hy : y ∈ Iio a) =>
      (mem_Iio.1 hy).ne)).and (hmem.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    rw [slope_def_field, ha, hq0, mul_zero, sub_zero] at h1
    refine ⟨s, h2.1, h2.2, ?_⟩
    exact (div_neg_iff.1 (neg_of_mul_pos_left h1 hd'.le)).elim And.left fun h' =>
      absurd h'.2 ((sub_nonpos.2 h3.le).not_gt)
  · obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (((hev.filter_mono (nhdsWithin_mono a fun y (hy : y ∈ Ioi a) =>
      (mem_Ioi.1 hy).ne')).and (hmem.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    rw [slope_def_field, ha, hq0, mul_zero, sub_zero] at h1
    refine ⟨s, h2.1, h2.2, ?_⟩
    exact (div_pos_iff.1 (pos_of_mul_pos_left h1 hd'.le)).elim And.left fun h' =>
      absurd h'.2 ((sub_nonneg.2 h3.le).not_gt)

section Region

variable [LocallyConnectedSpace S]
  (hloc : ∀ x ∉ range γ ∪ range δ, ∀ᶠ y in 𝓝 x, P y = P x)
  (hγ : Continuous γ) (hδ : Continuous δ) (hγc : IsClosed (range γ)) (hδc : IsClosed (range δ))
  (hγp : Periodic γ (2 * π)) (hδp : Periodic δ (2 * π))
  (hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π))
  (hδi : ∀ s t, δ s = δ t → ∃ k : ℤ, s - t = k * (2 * π))
include hloc hγ hδc hγp hγi

omit [LocallyConnectedSpace S] in
/-- The side of a curve of a region that holds a quarter. -/
theorem exists_arc_of_quarter (hsB : IsSided (range γ) g)
    (hjB : HasUnitJump (range γ) (range δ) g P) (hU : IsHeightCrossing γ δ g h q U)
    (hcr : ∀ x ∈ range γ ∩ range δ, ∃ V, IsHeightCrossing γ δ g h x V) {q' : S}
    (hne : q ≠ q') (hset : range γ ∩ range δ = {q, q'}) {v : ℤ} (hv : v ≠ 0)
    (hpn : ∀ x ∈ U, 0 < g x → h x < 0 → P x = 0)
    (hnn : ∀ x ∈ U, g x < 0 → h x < 0 → P x = -v)
    (hR : R ⊆ (range γ ∪ range δ)ᶜ)
    (hRmax : ∀ Q, IsPreconnected Q → Q ⊆ (range γ ∪ range δ)ᶜ → (Q ∩ R).Nonempty → Q ⊆ R)
    (hRv : ∀ x ∈ R, P x = v) (hUR : U ∩ {x | 0 < g x ∧ 0 < h x} ⊆ R) :
    (∃ a a', a < a' ∧ a' < a + 2 * π ∧ range γ ∩ range δ = {γ a, γ a'} ∧
      closure R ∩ range γ ⊆ γ '' Icc a a' ∧
      ∀ s ∈ Ioo a a', γ s ∉ range δ ∧ ∀ᶠ y in 𝓝 (γ s), y ∈ R ↔ 0 < g y) ∧
    ∀ x ∈ range γ, ∀ᶠ y in 𝓝 x, y ∈ R → 0 < g y := by
  have hq : q ∈ range γ ∩ range δ := hset.symm.subset (mem_insert _ _)
  obtain ⟨a₀, d, ha₀, hd, hder⟩ := hU.speed_left
  obtain ⟨a, a', haa, ha', hends, hI, hI', hpos, hneg⟩ :=
    exists_arcs hγ hγp hγi hne hset ha₀ ((hU.right_eq_zero_iff q hU.mem).2 hq.2) hd hder
  -- near a point of the arcs in the crossing set the sides are quarters
  have hside : ∀ s, γ s ∈ U → γ s ∉ range δ → ∀ τ : ℝ, 0 < τ * h (γ s) →
      ∀ᶠ y in 𝓝 (γ s), y ∈ U ∧ 0 < τ * h y := fun s hsU _ τ hτ =>
    (hU.isOpen.eventually_mem hsU).and (((hU.continuousOn_right.continuousAt
      (hU.isOpen.mem_nhds hsU)).const_mul τ).eventually (lt_mem_nhds hτ))
  obtain ⟨s₀, hs₀, hs₀U, hs₀h⟩ := hpos U (hU.isOpen.mem_nhds hU.mem)
  have hgood : γ s₀ ∈ closure (R ∩ {y | 0 < g y}) := by
    obtain ⟨N, hN, -, -, -, -, hc, -⟩ := hsB _ hδc (γ s₀) (mem_range_self _) (hI hs₀).2
    refine mem_closure_iff_nhds.2 fun M hM => ?_
    obtain ⟨y, ⟨hyM, hyU, hyh⟩, -, hyg⟩ := mem_closure_iff_nhds.1 hc _
      (inter_mem hM (hside s₀ hs₀U (hI hs₀).2 1 (by rwa [one_mul])))
    exact ⟨y, hyM, hUR ⟨hyU, hyg, by simpa using hyh⟩, hyg⟩
  have harc := eventually_mem_iff_of_arc hsB hjB hδc hR hRmax hRv isPreconnected_Ioo hγ hI
    hs₀ hgood
  -- the other arc is free of the region
  obtain ⟨s₁, hs₁, hs₁U, hs₁h⟩ := hneg U (hU.isOpen.mem_nhds hU.mem)
  have hother : ∀ s ∈ Ioo a' (a + 2 * π), γ s ∉ closure R := by
    intro s hs hc
    obtain ⟨N, hN, hd, hz, -, -, -, -⟩ := hsB _ hδc (γ s) (mem_range_self _) (hI' hs).2
    have hsides : γ s ∈ closure (R ∩ {y | 0 < g y}) ∨ γ s ∈ closure (R ∩ {y | g y < 0}) := by
      rw [← mem_union, ← closure_union]
      refine mem_closure_iff_nhds.2 fun M hM => ?_
      obtain ⟨y, ⟨hyM, hyN⟩, hyR⟩ := mem_closure_iff_nhds.1 hc _ (inter_mem hM hN)
      rcases lt_trichotomy (g y) 0 with hg | hg | hg
      · exact ⟨y, hyM, Or.inr ⟨hyR, hg⟩⟩
      · exact absurd (Or.inl ((hz y hyN).1 hg)) (hR hyR)
      · exact ⟨y, hyM, Or.inl ⟨hyR, hg⟩⟩
    rcases hsides with hp | hm
    · obtain ⟨N₁, hN₁, -, -, -, -, hc₁, -⟩ := hsB _ hδc (γ s₁) (mem_range_self _) (hI' hs₁).2
      obtain ⟨y, ⟨⟨hyU, hyh⟩, hyR⟩, -, hyg⟩ := mem_closure_iff_nhds.1 hc₁ _ (inter_mem
        (hside s₁ hs₁U (hI' hs₁).2 (-1) (mul_pos_of_neg_of_neg (by norm_num) hs₁h))
        (eventually_mem_iff_of_arc hsB hjB hδc hR hRmax hRv isPreconnected_Ioo hγ hI' hs hp
          s₁ hs₁))
      exact hv ((hRv y (hyR.2 hyg)).symm.trans (hpn y hyU hyg (by linarith)))
    · have hm' : γ s ∈ closure (R ∩ {y | 0 < (-g) y}) := by simpa using hm
      obtain ⟨N₁, hN₁, -, -, -, -, -, hc₁⟩ := hsB _ hδc (γ s₁) (mem_range_self _) (hI' hs₁).2
      obtain ⟨y, ⟨⟨hyU, hyh⟩, hyR⟩, -, hyg⟩ := mem_closure_iff_nhds.1 hc₁ _ (inter_mem
        (hside s₁ hs₁U (hI' hs₁).2 (-1) (mul_pos_of_neg_of_neg (by norm_num) hs₁h))
        (eventually_mem_iff_of_arc hsB.neg hjB.neg hδc hR hRmax hRv isPreconnected_Ioo hγ hI'
          hs hm' s₁ hs₁))
      have := (hRv y (hyR.2 (by simpa using hyg))).symm.trans (hnn y hyU hyg (by linarith))
      omega
  have hcases : ∀ x ∈ range γ, x ∈ range δ ∨ (∃ s ∈ Ioo a a', γ s = x) ∨
      ∃ s ∈ Ioo a' (a + 2 * π), γ s = x := by
    rintro x ⟨t, rfl⟩
    obtain ⟨s, hs, he⟩ := hγp.exists_mem_Ico Real.two_pi_pos t a
    rw [he]
    rcases hs.1.eq_or_lt with rfl | hs1
    · exact Or.inl (hends.symm.subset (mem_insert _ _)).2
    rcases lt_trichotomy s a' with hlt | rfl | hgt
    · exact Or.inr (Or.inl ⟨s, ⟨hs1, hlt⟩, rfl⟩)
    · exact Or.inl (hends.symm.subset (mem_insert_of_mem _ rfl)).2
    · exact Or.inr (Or.inr ⟨s, ⟨hgt, hs.2⟩, rfl⟩)
  have hoffδ : ∀ x ∈ range γ, x ∉ range δ → ∀ᶠ y in 𝓝 x, y ∈ R → 0 < g y := fun x hx hxd => by
    rcases hcases x hx with h' | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact absurd h' hxd
    · exact (harc s hs).mono fun y hy => hy.1
    · exact (isClosed_closure.isOpen_compl.eventually_mem (hother s hs)).mono fun y hy hyR =>
        absurd (subset_closure hyR) hy
  refine ⟨⟨a, a', haa, ha', hends, fun x hx => ?_, fun s hs => ⟨(hI hs).2, harc s hs⟩⟩,
    fun x hx => ?_⟩
  · rcases hcases x hx.2 with h' | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rcases hends.subset ⟨hx.2, h'⟩ with e | e
      · exact ⟨a, left_mem_Icc.2 haa.le, e.symm⟩
      · exact ⟨a', right_mem_Icc.2 haa.le, (mem_singleton_iff.1 e).symm⟩
    · exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    · exact absurd hx.1 (hother s hs)
  by_cases hxd : x ∉ range δ
  · exact hoffδ x hx hxd
  rw [not_not] at hxd
  obtain ⟨V, hV⟩ := hcr x ⟨hx, hxd⟩
  filter_upwards [hV.isOpen.mem_nhds hV.mem] with y hy hyR
  by_contra hg
  have hg' : g y < 0 := (not_lt.1 hg).lt_of_ne
    fun e => hR hyR (Or.inl ((hV.left_eq_zero_iff y hy).1 e))
  have hh' : h y ≠ 0 := fun e => hR hyR (Or.inr ((hV.right_eq_zero_iff y hy).1 e))
  set τ := h y
  have hsub := hV.eq_on_quarter hloc (-1) τ (by norm_num) hh'
  have hQR := hRmax _ (hV.isPreconnected_quarter (-1) τ (by norm_num) hh') hsub.1
    ⟨y, ⟨hy, mul_pos_of_neg_of_neg (by norm_num) hg', mul_self_pos.2 hh'⟩, hyR⟩
  obtain ⟨s, -, hsV, hsh⟩ := hV.exists_axis hγ hxd hh' (N := univ) univ_mem
  have hsd : γ s ∉ range δ := fun e => by
    rw [(hV.right_eq_zero_iff _ hsV).2 e, mul_zero] at hsh
    exact lt_irrefl _ hsh
  obtain ⟨N, hN, -, -, -, -, -, hc⟩ := hsB _ hδc (γ s) (mem_range_self _) hsd
  obtain ⟨z, ⟨⟨hzV, hzh⟩, hzR⟩, -, hzg⟩ := mem_closure_iff_nhds.1 hc _ (inter_mem
    ((hV.isOpen.eventually_mem hsV).and (((hV.continuousOn_right.continuousAt
      (hV.isOpen.mem_nhds hsV)).const_mul τ).eventually (lt_mem_nhds hsh)))
    (hoffδ _ (mem_range_self s) hsd))
  exact lt_asymm hzg (hzR (hQR ⟨hzV, mul_pos_of_neg_of_neg (by norm_num) (show g z < 0 from hzg),
      hzh⟩))

include hδ hγc hδp hδi

/-- The component at the first quarter. -/
theorem isLensRegion_of_quarter (hsB : IsSided (range γ) g) (hsC : IsSided (range δ) h)
    (hjB : HasUnitJump (range γ) (range δ) g P) (hjC : HasUnitJump (range δ) (range γ) h P)
    (hcr : ∀ x ∈ range γ ∩ range δ, ∃ V, IsHeightCrossing γ δ g h x V)
    (hU : IsHeightCrossing γ δ g h q U) {q' : S} (hne : q ≠ q')
    (hset : range γ ∩ range δ = {q, q'}) (hW : ∀ x ∈ W, P x = 0)
    (hWd : Disjoint W (range γ ∪ range δ)) {v : ℤ} (hv : v ≠ 0)
    (hpp : ∀ x ∈ U, 0 < g x → 0 < h x → P x = v)
    (hnp : ∀ x ∈ U, g x < 0 → 0 < h x → P x = 0)
    (hpn : ∀ x ∈ U, 0 < g x → h x < 0 → P x = 0)
    (hnn : ∀ x ∈ U, g x < 0 → h x < 0 → P x = -v) {x₀ : S}
    (hx₀ : x₀ ∈ U ∩ {x | 0 < g x ∧ 0 < h x}) :
    IsLensRegion (connectedComponentIn (range γ ∪ range δ)ᶜ x₀) W γ δ g h ∧
      ∀ x ∈ connectedComponentIn (range γ ∪ range δ)ᶜ x₀, P x = v := by
  set X := range γ ∪ range δ
  set R := connectedComponentIn Xᶜ x₀
  have hXc : IsClosed X := hγc.union hδc
  have hQ : U ∩ {x | 0 < g x ∧ 0 < h x} ⊆ Xᶜ := by
    simpa only [one_mul] using (hU.eq_on_quarter hloc 1 1 one_ne_zero one_ne_zero).1
  have hx₀' : x₀ ∈ R := mem_connectedComponentIn (hQ hx₀)
  have hR : R ⊆ Xᶜ := connectedComponentIn_subset _ _
  have hmax : ∀ Q, IsPreconnected Q → Q ⊆ Xᶜ → (Q ∩ R).Nonempty → Q ⊆ R :=
    fun Q hQ hQX ⟨y, hyQ, hyR⟩ => by
      rw [show R = connectedComponentIn Xᶜ y from connectedComponentIn_eq hyR]
      exact hQ.subset_connectedComponentIn hyQ hQX
  have hRv : ∀ x ∈ R, P x = v := fun x hx =>
    (eq_of_isPreconnected isPreconnected_connectedComponentIn (fun z hz => hloc z (hR hz)) hx
      hx₀').trans (hpp x₀ hx₀.1 hx₀.2.1 hx₀.2.2)
  have hUR : U ∩ {x | 0 < g x ∧ 0 < h x} ⊆ R :=
    hmax _ (by simpa using hU.isPreconnected_quarter 1 1 one_ne_zero one_ne_zero) hQ
      ⟨x₀, hx₀, hx₀'⟩
  obtain ⟨hl, hl'⟩ := exists_arc_of_quarter hloc hγ hδc hγp hγi hsB hjB hU hcr hne hset hv
    hpn hnn hR hmax hRv hUR
  obtain ⟨hr, hr'⟩ := exists_arc_of_quarter (γ := δ) (δ := γ) (g := h) (h := g)
    (by simpa only [union_comm] using hloc) hδ hγc hδp hδi hsC hjC hU.swap
    (fun x hx => (hcr x ⟨hx.2, hx.1⟩).imp fun V hV => hV.swap) hne (by rw [inter_comm, hset]) hv
    (fun x a b c => hnp x a c b)
    (fun x a b c => hnn x a c b) (by rwa [union_comm])
    (fun Q a b c => hmax Q a (by rwa [show X = range δ ∪ range γ from union_comm _ _]) c) hRv
    (fun x hx => hUR ⟨hx.1, hx.2.2, hx.2.1⟩)
  refine ⟨⟨hXc.isOpen_compl.connectedComponentIn, isPreconnected_connectedComponentIn, hR,
    fun x hx => ?_, disjoint_left.2 fun x hx hxW => ?_, hl, hr, hl', hr'⟩, hRv⟩
  · by_contra hxX
    have hopen : IsOpen R := hXc.isOpen_compl.connectedComponentIn
    rw [hopen.frontier_eq] at hx
    obtain ⟨y, hy, hyR⟩ := mem_closure_iff_nhds.1 hx.1 _
      (hXc.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn (F := Xᶜ) hxX))
    exact hx.2 (hmax _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      ⟨y, hy, hyR⟩ (mem_connectedComponentIn hxX))
  · obtain ⟨y, hy, hyR⟩ := mem_closure_iff_nhds.1 hx _ (hloc x (disjoint_left.1 hWd hxW))
    exact hv (by rw [← hRv y hyR, hy, hW x hxW])

/-- **The two regions between two circles that meet twice.** -/
theorem exists_isLensRegion (hsB : IsSided (range γ) g) (hsC : IsSided (range δ) h)
    (hjB : HasUnitJump (range γ) (range δ) g P) (hjC : HasUnitJump (range δ) (range γ) h P)
    (hcr : ∀ x ∈ range γ ∩ range δ, ∃ V, IsHeightCrossing γ δ g h x V)
    (htwo : (range γ ∩ range δ).ncard = 2) (hW : ∀ x ∈ W, P x = 0)
    (hWd : Disjoint W (range γ ∪ range δ))
    (hpm : ∃ x ∈ range γ ∩ range δ,
      x ∈ closure ((range γ ∪ range δ)ᶜ ∩ {y | P y = 1}) ∧
        x ∈ closure ((range γ ∪ range δ)ᶜ ∩ {y | P y = -1})) :
    ∃ g' h' Rp Rm, (g' = g ∨ g' = -g) ∧ (h' = h ∨ h' = -h) ∧ IsLensRegion Rp W γ δ g' h' ∧
      IsLensRegion Rm W γ δ (-g') (-h') ∧
      closure Rp ∩ closure Rm ⊆ range γ ∩ range δ := by
  obtain ⟨q, hq, h1, h2⟩ := hpm
  obtain ⟨q', hset, hne⟩ : ∃ q', range γ ∩ range δ = {q, q'} ∧ q ≠ q' := by
    obtain ⟨u, w, huw, he⟩ := ncard_eq_two.1 htwo
    rcases he.subset hq with rfl | hqw
    · exact ⟨w, he, huw⟩
    · obtain rfl : q = w := hqw
      exact ⟨u, by rw [he, pair_comm], huw.symm⟩
  obtain ⟨U, hU⟩ := hcr q hq
  have hval : ∀ σ τ : ℝ, σ ≠ 0 → τ ≠ 0 → ∃ x, x ∈ U ∩ {x | 0 < σ * g x ∧ 0 < τ * h x} := by
    intro σ τ hσ hτ
    obtain ⟨s, -, hsU, hsh⟩ := hU.exists_axis hγ hq.2 hτ (N := univ) univ_mem
    have hsd : γ s ∉ range δ := fun e => by
      rw [(hU.right_eq_zero_iff _ hsU).2 e, mul_zero] at hsh
      exact lt_irrefl _ hsh
    obtain ⟨N, hN, -, -, -, -, hcp, hcm⟩ := hsB _ hδc (γ s) (mem_range_self _) hsd
    have hnb : ∀ᶠ y in 𝓝 (γ s), y ∈ U ∧ 0 < τ * h y := (hU.isOpen.eventually_mem hsU).and
      (((hU.continuousOn_right.continuousAt (hU.isOpen.mem_nhds hsU)).const_mul τ).eventually
        (lt_mem_nhds hsh))
    rcases hσ.lt_or_gt with hσ | hσ
    · obtain ⟨y, hy, -, hyg⟩ := mem_closure_iff_nhds.1 hcm _ hnb
      exact ⟨y, hy.1, mul_pos_of_neg_of_neg hσ hyg, hy.2⟩
    · obtain ⟨y, hy, -, hyg⟩ := mem_closure_iff_nhds.1 hcp _ hnb
      exact ⟨y, hy.1, mul_pos hσ hyg, hy.2⟩
  choose pt hpt using hval
  set v : ℝ → ℝ → ℤ := fun σ τ => if hh : σ ≠ 0 ∧ τ ≠ 0 then P (pt σ τ hh.1 hh.2) else 0
  have hv : ∀ σ τ : ℝ, σ ≠ 0 → τ ≠ 0 → ∀ x ∈ U, 0 < σ * g x → 0 < τ * h x → P x = v σ τ :=
    fun σ τ hσ hτ x hx h1 h2 => by
      simp only [v, dif_pos (And.intro hσ hτ)]
      exact (hU.eq_on_quarter hloc σ τ hσ hτ).2 x ⟨hx, h1, h2⟩ _ (hpt σ τ hσ hτ)
  -- adjacent quarters differ by one
  have hadj : ∀ τ : ℝ, τ ≠ 0 → (v 1 τ - v (-1) τ).natAbs = 1 ∧
      (v τ 1 - v τ (-1)).natAbs = 1 := by
    intro τ hτ
    obtain ⟨s, -, hsU, hsh⟩ := hU.exists_axis hγ hq.2 hτ (N := univ) univ_mem
    obtain ⟨t, -, htU, hth⟩ := hU.swap.exists_axis hδ hq.1 hτ (N := univ) univ_mem
    constructor
    · refine hjB _ (mem_range_self s) (fun e => ?_) _ ((hU.isOpen.eventually_mem hsU).and
        (((hU.continuousOn_right.continuousAt (hU.isOpen.mem_nhds hsU)).const_mul τ).eventually
          (lt_mem_nhds hsh))) _ _
        (fun y hy hg => hv 1 τ one_ne_zero hτ y hy.1 (mul_pos zero_lt_one hg) hy.2)
        fun y hy hg => hv (-1) τ (by norm_num) hτ y hy.1 (mul_pos_of_neg_of_neg (by norm_num) hg)
            hy.2
      rw [(hU.right_eq_zero_iff _ hsU).2 e, mul_zero] at hsh
      exact lt_irrefl _ hsh
    · refine hjC _ (mem_range_self t) (fun e => ?_) _ ((hU.isOpen.eventually_mem htU).and
        (((hU.continuousOn_left.continuousAt (hU.isOpen.mem_nhds htU)).const_mul τ).eventually
          (lt_mem_nhds hth))) _ _
        (fun y hy hg => hv τ 1 hτ one_ne_zero y hy.1 hy.2 (mul_pos zero_lt_one hg))
        fun y hy hg => hv τ (-1) hτ (by norm_num) y hy.1 hy.2
            (mul_pos_of_neg_of_neg (by norm_num) hg)
      rw [(hU.left_eq_zero_iff _ htU).2 e, mul_zero] at hth
      exact lt_irrefl _ hth
  have hocc : ∀ e : ℤ, q ∈ closure ((range γ ∪ range δ)ᶜ ∩ {y | P y = e}) →
      v 1 1 = e ∨ v 1 (-1) = e ∨ v (-1) 1 = e ∨ v (-1) (-1) = e := fun e he => by
    obtain ⟨y, hyU, hyX, hye⟩ := mem_closure_iff_nhds.1 he _ (hU.isOpen.mem_nhds hU.mem)
    rw [← show P y = e from hye]
    rcases lt_trichotomy (g y) 0 with hg | hg | hg
    · rcases lt_trichotomy (h y) 0 with hh | hh | hh
      · exact Or.inr (Or.inr (Or.inr (hv _ _ (by norm_num) (by norm_num) y hyU
          (mul_pos_of_neg_of_neg (by norm_num) hg)
          (by linarith)).symm))
      · exact absurd (Or.inr ((hU.right_eq_zero_iff y hyU).1 hh)) hyX
      · exact Or.inr (Or.inr (Or.inl (hv _ _ (by norm_num) one_ne_zero y hyU
          (mul_pos_of_neg_of_neg (by norm_num) hg)
          (mul_pos zero_lt_one hh)).symm))
    · exact absurd (Or.inl ((hU.left_eq_zero_iff y hyU).1 hg)) hyX
    · rcases lt_trichotomy (h y) 0 with hh | hh | hh
      · exact Or.inr (Or.inl (hv _ _ one_ne_zero (by norm_num) y hyU (mul_pos zero_lt_one hg)
          (mul_pos_of_neg_of_neg (by norm_num) hh)).symm)
      · exact absurd (Or.inr ((hU.right_eq_zero_iff y hyU).1 hh)) hyX
      · exact Or.inl (hv _ _ one_ne_zero one_ne_zero y hyU (mul_pos zero_lt_one hg)
          (mul_pos zero_lt_one hh)).symm
  have e1 := hocc 1 h1
  have e2 := hocc (-1) h2
  obtain ⟨⟨a1, a3⟩, a2, a4⟩ := And.intro (hadj 1 one_ne_zero) (hadj (-1) (by norm_num))
  -- the regions, once the first height is turned so that the first quarter is not zero
  have main : ∀ g' : S → ℝ, (g' = g ∨ g' = -g) → ∀ w : ℤ, w ≠ 0 →
      (∀ x ∈ U, 0 < g' x → 0 < h x → P x = w) → (∀ x ∈ U, g' x < 0 → 0 < h x → P x = 0) →
      (∀ x ∈ U, 0 < g' x → h x < 0 → P x = 0) → (∀ x ∈ U, g' x < 0 → h x < 0 → P x = -w) →
      ∀ xp ∈ U ∩ {x | 0 < g' x ∧ 0 < h x}, ∀ xm ∈ U ∩ {x | g' x < 0 ∧ h x < 0},
      ∃ g'' h' Rp Rm, (g'' = g ∨ g'' = -g) ∧ (h' = h ∨ h' = -h) ∧
        IsLensRegion Rp W γ δ g'' h' ∧ IsLensRegion Rm W γ δ (-g'') (-h') ∧
        closure Rp ∩ closure Rm ⊆ range γ ∩ range δ := by
    intro g' hg' w hw hpp hnp hpn hnn xp hxp xm hxm
    have hsB' : IsSided (range γ) g' := by
      rcases hg' with rfl | rfl
      exacts [hsB, hsB.neg]
    have hjB' : HasUnitJump (range γ) (range δ) g' P := by
      rcases hg' with rfl | rfl
      exacts [hjB, hjB.neg]
    have hcr' : ∀ x ∈ range γ ∩ range δ, ∃ V, IsHeightCrossing γ δ g' h x V := by
      rcases hg' with rfl | rfl
      exacts [hcr, fun x hx => (hcr x hx).imp fun V hV => hV.neg_left]
    have hU' : IsHeightCrossing γ δ g' h q U := by
      rcases hg' with rfl | rfl
      exacts [hU, hU.neg_left]
    obtain ⟨hP, hPv⟩ := isLensRegion_of_quarter hloc hγ hδ hγc hδc hγp hδp hγi hδi hsB' hsC hjB'
      hjC hcr' hU' hne hset hW hWd hw hpp hnp hpn hnn hxp
    obtain ⟨hM, hMv⟩ := isLensRegion_of_quarter (g := -g') (h := -h) hloc hγ hδ hγc hδc hγp hδp
      hγi hδi hsB'.neg hsC.neg hjB'.neg hjC.neg
      (fun x hx => (hcr' x hx).imp fun V hV => hV.neg_left.neg_right) hU'.neg_left.neg_right hne
      hset hW hWd (neg_ne_zero.2 hw) (fun x hx a b => hnn x hx (by simpa using a) (by simpa using b))
      (fun x hx a b => hpn x hx (by simpa using a) (by simpa using b))
      (fun x hx a b => hnp x hx (by simpa using a) (by simpa using b))
      (fun x hx a b => (hpp x hx (by simpa using a) (by simpa using b)).trans (neg_neg w).symm)
      (show xm ∈ U ∩ {x | 0 < (-g') x ∧ 0 < (-h) x} by simpa using hxm)
    refine ⟨g', h, _, _, hg', Or.inl rfl, hP, hM, fun x hx => ?_⟩
    -- a common point of the closures is on the circles, and then on both
    have hxX : x ∈ range γ ∪ range δ := by
      by_contra hxX
      obtain ⟨y, hy, hyR⟩ := mem_closure_iff_nhds.1 hx.1 _ (hloc x hxX)
      obtain ⟨z, hz, hzR⟩ := mem_closure_iff_nhds.1 hx.2 _ (hloc x hxX)
      have e : P y = P z := hy.trans hz.symm
      rw [hPv y hyR, hMv z hzR] at e
      omega
    have key : ∀ {α β : ℝ → S} {k : S → ℝ}, IsSided (range α) k →
        HasUnitJump (range α) (range β) k P → IsClosed (range β) →
        range α ∪ range β = range γ ∪ range δ → x ∈ range α → x ∈ range β := by
      intro α β k hsk hjk hβ hun hxa
      by_contra hxb
      obtain ⟨N, hN, hd, hz, hp, hm, hcp, hcm⟩ := hsk _ hβ x hxa hxb
      have hoff : ∀ y ∈ N, k y ≠ 0 → y ∉ range γ ∪ range δ := fun y hy hk hy' => by
        rw [← hun] at hy'
        exact hy'.elim (fun h' => hk ((hz y hy).2 h')) (disjoint_left.1 hd hy)
      have hcon : ∀ {y}, y ∈ N ∩ {z | 0 < k z} → ∀ z ∈ N ∩ {z | 0 < k z}, P z = P y :=
        fun {y} hy z hz => eq_of_isPreconnected hp
          (fun u hu => hloc u (hoff u hu.1 (ne_of_gt hu.2))) hz hy
      have hcon' : ∀ {y}, y ∈ N ∩ {z | k z < 0} → ∀ z ∈ N ∩ {z | k z < 0}, P z = P y :=
        fun {y} hy z hz => eq_of_isPreconnected hm
          (fun u hu => hloc u (hoff u hu.1 (ne_of_lt hu.2))) hz hy
      obtain ⟨yp, -, hyp⟩ := mem_closure_iff_nhds.1 hcp _ univ_mem
      obtain ⟨ym, -, hym⟩ := mem_closure_iff_nhds.1 hcm _ univ_mem
      have hjump := hjk x hxa hxb N hN (P yp) (P ym) (fun z hzN hzk => hcon hyp z ⟨hzN, hzk⟩)
        fun z hzN hzk => hcon' hym z ⟨hzN, hzk⟩
      have hocc' : ∀ R' : Set S, ∀ e : ℤ, x ∈ closure R' → R' ⊆ (range γ ∪ range δ)ᶜ →
          (∀ y ∈ R', P y = e) → P yp = e ∨ P ym = e := fun R' e hc hR' he => by
        obtain ⟨y, hyN, hyR⟩ := mem_closure_iff_nhds.1 hc _ hN
        rcases lt_trichotomy (k y) 0 with hk | hk | hk
        · exact Or.inr ((hcon' hym y ⟨hyN, hk⟩).symm.trans (he y hyR))
        · exact absurd (hun ▸ Or.inl ((hz y hyN).1 hk)) (hR' hyR)
        · exact Or.inl ((hcon hyp y ⟨hyN, hk⟩).symm.trans (he y hyR))
      have := hocc' _ w hx.1 hP.subset_compl hPv
      have := hocc' _ (-w) hx.2 hM.subset_compl hMv
      omega
    rcases hxX with hxg | hxd
    · exact ⟨hxg, key hsB' hjB' hδc rfl hxg⟩
    · exact ⟨key hsC hjC hγc (union_comm _ _) hxd, hxd⟩
  by_cases hz : v 1 1 = 0
  · refine main (-g) (Or.inr rfl) (v (-1) 1) (by omega)
      (fun x hx a b => hv (-1) 1 (by norm_num) one_ne_zero x hx (by simpa using a)
          (mul_pos zero_lt_one b))
      (fun x hx a b => ?_) (fun x hx a b => ?_) (fun x hx a b => ?_) (pt (-1) 1 (by norm_num)
        one_ne_zero) (by simpa using hpt (-1) 1 (by norm_num) one_ne_zero)
      (pt 1 (-1) one_ne_zero (by norm_num)) (by simpa using hpt 1 (-1) one_ne_zero (by norm_num))
    · rw [hv 1 1 one_ne_zero one_ne_zero x hx (by simpa using a) (mul_pos zero_lt_one b)]; omega
    · rw [hv (-1) (-1) (by norm_num) (by norm_num) x hx (by simpa using a)
        (mul_pos_of_neg_of_neg (by norm_num) b)]; omega
    · rw [hv 1 (-1) one_ne_zero (by norm_num) x hx (by simpa using a)
        (mul_pos_of_neg_of_neg (by norm_num) b)]; omega
  · refine main g (Or.inl rfl) (v 1 1) hz
      (fun x hx a b => hv 1 1 one_ne_zero one_ne_zero x hx (mul_pos zero_lt_one a)
          (mul_pos zero_lt_one b))
      (fun x hx a b => ?_) (fun x hx a b => ?_) (fun x hx a b => ?_) (pt 1 1 one_ne_zero
        one_ne_zero) (by simpa using hpt 1 1 one_ne_zero one_ne_zero)
      (pt (-1) (-1) (by norm_num) (by norm_num))
      (by simpa using hpt (-1) (-1) (by norm_num) (by norm_num))
    · rw [hv (-1) 1 (by norm_num) one_ne_zero x hx (mul_pos_of_neg_of_neg (by norm_num) a)
        (mul_pos zero_lt_one b)]; omega
    · rw [hv 1 (-1) one_ne_zero (by norm_num) x hx (mul_pos zero_lt_one a)
        (mul_pos_of_neg_of_neg (by norm_num) b)]; omega
    · rw [hv (-1) (-1) (by norm_num) (by norm_num) x hx (mul_pos_of_neg_of_neg (by norm_num) a)
        (mul_pos_of_neg_of_neg (by norm_num) b)]; omega

end Region

end FloerTheory.AbsoluteGrading
