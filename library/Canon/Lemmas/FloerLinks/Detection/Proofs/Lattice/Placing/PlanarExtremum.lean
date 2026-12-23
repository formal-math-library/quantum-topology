/-
Lemmas only: a function in the plane that changes sign at an isolated compact part of its zeros.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# An extremum enclosed by zeros in the plane

Let a function on the plane have no zero on the frontier of a bounded open set and change its
sign at a zero inside.  The turns of the phase of the function in the set lift to the simply
connected plane, so some of its zeros in the set enclose a bounded open set, and the function has
a local extremum there, from which no connected unbounded set avoids those zeros.

## Main results

* `FloerLinks.Lattice.exists_isLocalExtr_enclosed`
-/

open Set Metric Filter Topology Bornology
open scoped Real

noncomputable section

namespace FloerLinks.Lattice

/-- Outside a ball the plane is connected. -/
theorem isPreconnected_lt_norm {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {p : ℝ × ℝ | R < ‖p‖} := by
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod, Module.finrank_self]
    norm_num
  have h := ((isConnected_sphere hrank (0 : ℝ × ℝ) zero_le_one).prod
    (isConnected_Ioi (a := R))).isPreconnected.image (fun q : (ℝ × ℝ) × ℝ => q.2 • q.1)
    (continuous_snd.smul continuous_fst).continuousOn
  convert h using 1
  ext p
  constructor
  · intro hp
    have h0 : (0 : ℝ) < ‖p‖ := lt_of_le_of_lt hR hp
    exact ⟨(‖p‖⁻¹ • p, ‖p‖), ⟨by simp [norm_smul, h0.ne'], hp⟩, by simp [smul_smul, h0.ne']⟩
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have h0 : (0 : ℝ) < t := lt_of_le_of_lt hR ht
    simp only [mem_sphere_zero_iff_norm] at hu
    simpa [norm_smul, hu, abs_of_pos h0] using ht

/-- **An extremum enclosed by zeros.**  A function on the plane without zeros on the frontier of
a bounded open set that changes its sign at a zero inside has a local extremum from which every
connected unbounded set meets the zeros inside. -/
theorem exists_isLocalExtr_enclosed {F : ℝ × ℝ → ℝ} (hF : Continuous F) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hb : IsBounded O) (hfr : ∀ p ∈ frontier O, F p ≠ 0) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ O) (h₀ : F p₀ = 0) (hpos : ∃ᶠ p in 𝓝 p₀, 0 < F p)
    (hneg : ∃ᶠ p in 𝓝 p₀, F p < 0) :
    ∃ c, IsLocalExtr F c ∧
      ∀ C, IsPreconnected C → c ∈ C → ¬IsBounded C → ∃ p ∈ C, p ∈ O ∧ F p = 0 := by
  classical
  obtain ⟨δ, hδ, hδF⟩ := (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_forall_le' hF.abs.continuousOn
    fun p hp => abs_pos.2 (hfr p hp)
  -- the phase: half a turn at the zeros, none outside
  set turn : ℝ × ℝ → ℝ := fun p => 2 * π * max 0 (min 1 (1 / 2 + F p / (2 * δ)))
  have hturn : Continuous turn := continuous_const.mul (continuous_const.max
    (continuous_const.min (continuous_const.add (hF.div_const _))))
  set g : ℝ × ℝ → Circle := fun p => if p ∈ O then Circle.exp (turn p) else 1
  have hg : Continuous g := by
    refine Continuous.if (fun p hp => ?_) (Circle.exp.continuous.comp hturn) continuous_const
    rcases le_abs.1 (hδF p hp) with h | h
    · have : (1 : ℝ) / 2 ≤ F p / (2 * δ) := by rw [le_div_iff₀ (by linarith)]; linarith
      simp only [turn]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one, Circle.exp_two_pi]
    · have : F p / (2 * δ) ≤ -1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      simp only [turn]
      rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero, Circle.exp_zero]
  have hturn₀ : turn p₀ = π := by
    simp only [turn, h₀, zero_div, add_zero]
    norm_num
    ring
  have hg₀ : Circle.exp π = g p₀ := by simp [g, hp₀, hturn₀]
  obtain ⟨L, ⟨hL₀, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨g, hg⟩ p₀ π hg₀
  replace hL : ∀ p, Circle.exp (L p) = g p := fun p => congrFun hL p
  have hone : (1 : Circle) ≠ Circle.exp π := fun h => by
    have := congrArg Subtype.val h
    simp [Complex.exp_pi_mul_I] at this
    norm_num at this
  -- only zeros inside lift to half a turn
  have hhalf : ∀ p, L p = π → p ∈ O ∧ F p = 0 := by
    intro p hp
    have hgp : g p = Circle.exp π := by rw [← hL p, hp]
    by_cases hpO : p ∈ O
    swap
    · exact absurd ((if_neg hpO).symm.trans hgp) hone
    refine ⟨hpO, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((if_pos hpO).symm.trans hgp)
    set c := max 0 (min 1 (1 / 2 + F p / (2 * δ))) with hc
    have hc₀ : 0 ≤ c := le_max_left _ _
    have hc₁ : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hcm : c = 1 / 2 + m := by
      have : (2 * π) * c = (2 * π) * (1 / 2 + m) := by
        rw [show 2 * π * c = turn p from rfl, hm]
        ring
      exact mul_left_cancel₀ (by positivity) this
    obtain rfl : m = 0 := by
      have h₁ : (-1 : ℝ) < m := by linarith
      have h₂ : (m : ℝ) < 1 := by linarith
      norm_cast at h₁ h₂
      omega
    have hmin : min 1 (1 / 2 + F p / (2 * δ)) = 1 / 2 := by
      rcases max_choice 0 (min 1 (1 / 2 + F p / (2 * δ))) with e | e <;>
        rw [← hc, hcm] at e <;> simp at e ⊢
      exact e.symm
    rcases min_choice 1 (1 / 2 + F p / (2 * δ)) with e | e <;> rw [hmin] at e
    · norm_num at e
    · simpa [hδ.ne'] using e
  -- near the given zero the lift follows the function
  have hnear : ∀ᶠ p in 𝓝 p₀, L p = turn p := by
    have hlim : Tendsto (fun p => L p - turn p) (𝓝 p₀) (𝓝 0) := by
      simpa [hL₀, hturn₀, Pi.sub_def] using (L.continuous.sub hturn).tendsto p₀
    filter_upwards [hO.mem_nhds hp₀, hlim.eventually
      (Ioo_mem_nhds (neg_lt_zero.2 Real.two_pi_pos) Real.two_pi_pos)] with p hp hsmall
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hL p).trans (if_pos hp))
    obtain rfl : m = 0 := by
      have h₁ : (-1 : ℝ) < m := by nlinarith [hsmall.1, Real.two_pi_pos]
      have h₂ : (m : ℝ) < 1 := by nlinarith [hsmall.2, Real.two_pi_pos]
      norm_cast at h₁ h₂
      omega
    simpa using hm
  have hhi : ∃ p, π < L p := by
    obtain ⟨p, hp, hpL⟩ := (hpos.and_eventually hnear).exists
    refine ⟨p, hpL ▸ ?_⟩
    have : 1 / 2 < max 0 (min 1 (1 / 2 + F p / (2 * δ))) :=
      lt_max_of_lt_right (lt_min (by norm_num) (lt_add_of_pos_right _ (by positivity)))
    simp only [turn]
    nlinarith [Real.pi_pos]
  have hlo : ∃ p, L p < π := by
    obtain ⟨p, hp, hpL⟩ := (hneg.and_eventually hnear).exists
    refine ⟨p, hpL ▸ ?_⟩
    have : max 0 (min 1 (1 / 2 + F p / (2 * δ))) < 1 / 2 := max_lt (by norm_num)
      ((min_le_right _ _).trans_lt (add_lt_of_neg_right _ (div_neg_of_neg_of_pos hp (by linarith))))
    simp only [turn]
    nlinarith [Real.pi_pos]
  -- one side of half a turn is bounded
  obtain ⟨R, hR₀, hR⟩ := hb.exists_pos_norm_le
  have hfar : ∀ p : ℝ × ℝ, R < ‖p‖ → L p ≠ π := fun p hp h =>
    (hR p (hhalf p h).1).not_gt hp
  obtain ⟨A, hAo, hAne, hAb, hAfr⟩ : ∃ A : Set (ℝ × ℝ), IsOpen A ∧ A.Nonempty ∧ IsBounded A ∧
      frontier A ⊆ {p | L p = π} := by
    rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_lt_norm hR₀.le)
        {p | π < L p} {p | L p < π} (isOpen_lt continuous_const L.continuous)
        (isOpen_lt L.continuous continuous_const)
        (fun p hp => (hfar p hp).lt_or_gt.symm)
        (eq_empty_of_forall_notMem fun p hp =>
          lt_asymm (show π < L p from hp.2.1) hp.2.2) with h | h
    · refine ⟨_, isOpen_lt L.continuous continuous_const, hlo, ?_,
        frontier_lt_subset_eq L.continuous continuous_const⟩
      exact isBounded_closedBall.subset fun p (hp : L p < π) => mem_closedBall_zero_iff.2 <|
        le_of_not_gt fun h' => lt_asymm hp (h h')
    · refine ⟨_, isOpen_lt continuous_const L.continuous, hhi, ?_,
        (frontier_lt_subset_eq continuous_const L.continuous).trans fun p hp => Eq.symm hp⟩
      exact isBounded_closedBall.subset fun p (hp : π < L p) => mem_closedBall_zero_iff.2 <|
        le_of_not_gt fun h' => lt_asymm hp (h h')
  have hout : ∀ p ∈ closure A, p ∉ A → F p = 0 := fun p hp hpA =>
    (hhalf p (hAfr (hAo.frontier_eq ▸ ⟨hp, hpA⟩))).2
  -- an extremum inside
  obtain ⟨c, hc, hext⟩ : ∃ c ∈ A, IsLocalExtr F c := by
    obtain ⟨c, hc, hmax⟩ := hAb.isCompact_closure.exists_isMaxOn hAne.closure hF.abs.continuousOn
    rcases lt_trichotomy (F c) 0 with h | h | h
    · have hcA : c ∈ A := by_contra fun hA => h.ne (hout c hc hA)
      refine ⟨c, hcA, .inl ?_⟩
      filter_upwards [hAo.mem_nhds hcA] with p hp
      have : |F p| ≤ |F c| := hmax (subset_closure hp)
      linarith [neg_abs_le (F p), abs_of_neg h]
    · obtain ⟨a, ha⟩ := hAne
      have hzero : ∀ p ∈ A, F p = 0 := fun p hp => abs_nonpos_iff.1 <| by
        simpa [h] using hmax (subset_closure hp)
      refine ⟨a, ha, .inl ?_⟩
      filter_upwards [hAo.mem_nhds ha] with p hp
      rw [hzero p hp, hzero a ha]
    · have hcA : c ∈ A := by_contra fun hA => h.ne' (hout c hc hA)
      refine ⟨c, hcA, .inr ?_⟩
      filter_upwards [hAo.mem_nhds hcA] with p hp
      have : |F p| ≤ |F c| := hmax (subset_closure hp)
      linarith [le_abs_self (F p), abs_of_pos h]
  refine ⟨c, hext, fun C hC hcC hCb => by_contra fun hno => hCb ?_⟩
  push Not at hno
  refine hAb.subset fun p hp => by_contra fun hpA => ?_
  obtain ⟨q, hq, hqA⟩ : (C ∩ frontier A).Nonempty := by
    by_contra hne
    refine (hC A (closure A)ᶜ hAo isClosed_closure.isOpen_compl (fun q hq => ?_) ⟨c, hcC, hc⟩
      ⟨p, hp, fun hpc => hne ⟨p, hp, hAo.frontier_eq ▸ ⟨hpc, hpA⟩⟩⟩).ne_empty ?_
    · refine or_iff_not_imp_left.2 fun hqA hqc => hne ⟨q, hq, hAo.frontier_eq ▸ ⟨hqc, hqA⟩⟩
    · exact eq_empty_of_forall_notMem fun q hq => hq.2.2 (subset_closure hq.2.1)
  exact hno q hq (hhalf q (hAfr hqA)).1 (hhalf q (hAfr hqA)).2

end FloerLinks.Lattice
