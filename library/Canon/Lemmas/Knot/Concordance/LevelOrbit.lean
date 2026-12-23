/-
Orbits of the Hamiltonian flow of a height function on a regular level.
-/
import Canon.Lemmas.Knot.Concordance.Height
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Int

/-!
# Orbits of the Hamiltonian flow on a regular level

Let `g` be a height function on the periodic strip and `φ` its Hamiltonian flow.  On a regular
level of `g` the orbits of `φ` are the level curves:

* near a regular point `p`, the level of `p` is the orbit arc through `p` (flow box);
* every orbit on a regular level in `[0, 1]` closes up modulo the deck translations, with a
  least period `T > 0`;
* a regular level in `[0, 1]` consists of finitely many orbits modulo the deck translations.

## Main results

* `Knot.IsHamiltonianFlow.eventually_exists_eq`: the flow box.
* `Knot.IsHamiltonianFlow.periods`: the group of periods of a point.
* `Knot.IsHamiltonianFlow.exists_period`: the least period of a point of a regular level.
* `Knot.IsHamiltonianFlow.exists_orbits`: representatives of the orbits of a regular level.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Knot

/-- The gradient vector `(∂g/∂t, ∂g/∂u)` of a function on the plane. -/
def gradVec (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (fderiv ℝ g p (1, 0), fderiv ℝ g p (0, 1))

/-- The derivative of a function along its gradient vector is the sum of the squares of its
partial derivatives. -/
theorem fderiv_gradVec (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fderiv ℝ g p (gradVec g p) = fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2 := by
  rw [clm_apply_eq]
  simp only [gradVec]
  ring

/-- At a regular point the sum of the squares of the partial derivatives is positive. -/
theorem sq_add_sq_pos_of_fderiv_ne_zero {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : fderiv ℝ g p ≠ 0) :
    0 < fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2 := by
  by_contra h
  have h1 : fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2 = 0 :=
    le_antisymm (not_lt.1 h) (by positivity)
  have h2 : fderiv ℝ g p (1, 0) = 0 := by nlinarith [sq_nonneg (fderiv ℝ g p (0, 1))]
  have h3 : fderiv ℝ g p (0, 1) = 0 := by nlinarith [sq_nonneg (fderiv ℝ g p (1, 0))]
  apply hp
  refine ContinuousLinearMap.ext fun v => ?_
  rw [clm_apply_eq, h2, h3]
  simp

namespace IsHamiltonianFlow

variable {g : ℝ × ℝ → ℝ} {φ : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- **Flow box.**  Near a regular point `p` of a smooth function `g`, the level set of `p` is
contained in an arbitrarily short arc of the orbit of `p` under a Hamiltonian flow. -/
theorem eventually_exists_eq (hφ : IsHamiltonianFlow g φ) (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ}
    (hp : fderiv ℝ g p ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in 𝓝 p, g q = g p → ∃ s, |s| < η ∧ q = φ s p := by
  set ν : ℝ × ℝ := gradVec g p with hν
  have hD := sq_add_sq_pos_of_fderiv_ne_zero hp
  have hνpos : 0 < fderiv ℝ g p ν := by
    rw [hν, fderiv_gradVec]
    exact hD
  -- the map `(s, r) ↦ φ s p + r • ν`
  let Ξ : ℝ × ℝ → ℝ × ℝ := fun q => φ q.1 p + q.2 • ν
  have hΞ : ContDiff ℝ ∞ Ξ :=
    ((hφ.contDiff_orbit p).comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  have hΞ0 : Ξ (0, 0) = p := by
    simp [Ξ, hφ.zero]
  have hd0 : HasDerivAt (fun r => φ r p) (hamiltonian g p) 0 := by
    have := hφ.hasDerivAt 0 p
    rwa [hφ.zero] at this
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (hamiltonian g p) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν
  have hA : HasFDerivAt Ξ A (0, 0) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => φ q.1 p)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (hamiltonian g p)) (0, 0) := by
      have h := HasFDerivAt.comp (x := ((0 : ℝ), (0 : ℝ))) (g := fun r => φ r p)
        (f := Prod.fst) hd0.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      refine h.congr_fderiv ?_
      ext <;> simp
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 • ν)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν) (0, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const ν
    exact h1.add h2
  have hstrict : HasStrictFDerivAt Ξ A (0, 0) := by
    have h := (hΞ.contDiffAt (x := ((0 : ℝ), (0 : ℝ)))).hasStrictFDerivAt (by simp)
    rwa [hA.fderiv] at h
  have hsurj : A.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    set gt := fderiv ℝ g p (1, 0) with hgt
    set gu := fderiv ℝ g p (0, 1) with hgu
    have hD' : gt ^ 2 + gu ^ 2 ≠ 0 := hD.ne'
    refine ⟨((v.1 * gu - v.2 * gt) / (gt ^ 2 + gu ^ 2),
      (v.1 * gt + v.2 * gu) / (gt ^ 2 + gu ^ 2)), ?_⟩
    ext
    · simp only [A, hamiltonian, hν, gradVec, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        ContinuousLinearMap.coe_coe]
      rw [← hgt, ← hgu]
      field_simp
      ring
    · simp only [A, hamiltonian, hν, gradVec, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        ContinuousLinearMap.coe_coe]
      rw [← hgt, ← hgu]
      field_simp
      ring
  have hmap : map Ξ (𝓝 (0, 0)) = 𝓝 p := by
    rw [← hΞ0]
    exact hstrict.map_nhds_eq_of_surj hsurj
  -- the derivative of `g` along `ν` stays positive near the origin
  have hρcont : Continuous fun q : ℝ × ℝ => fderiv ℝ g (Ξ q) ν :=
    ((hg.continuous_fderiv (by simp)).comp hΞ.continuous).clm_apply continuous_const
  have hρ0 : 0 < fderiv ℝ g (Ξ (0, 0)) ν := by
    rw [hΞ0]
    exact hνpos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_lt continuous_const hρcont).mem_nhds hρ0)
  have hpos : ∀ s r : ℝ, |s| < δ → |r| < δ → 0 < fderiv ℝ g (φ s p + r • ν) ν := by
    intro s r hs hr
    have hmem : ((s, r) : ℝ × ℝ) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      simpa using ⟨hs, hr⟩
    exact hball hmem
  have hN : Metric.ball ((0 : ℝ), (0 : ℝ)) (min δ η) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    Metric.ball_mem_nhds _ (lt_min hδ hη)
  have himage : Ξ '' Metric.ball ((0 : ℝ), (0 : ℝ)) (min δ η) ∈ 𝓝 p := by
    rw [← hmap]
    exact image_mem_map hN
  filter_upwards [himage] with q hq hlevel
  obtain ⟨⟨s, r⟩, hsr, rfl⟩ := hq
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hsr
  have hs : |s| < min δ η := by
    have := (max_lt_iff.1 hsr).1
    simpa using this
  have hr : |r| < min δ η := by
    have := (max_lt_iff.1 hsr).2
    simpa using this
  have hsδ : |s| < δ := lt_of_lt_of_le hs (min_le_left _ _)
  have hrδ : |r| < δ := lt_of_lt_of_le hr (min_le_left _ _)
  -- the level is strictly increasing along the transversal
  have hderiv : ∀ r' : ℝ, HasDerivAt (fun r' : ℝ => g (φ s p + r' • ν))
      (fderiv ℝ g (φ s p + r' • ν) ν) r' := by
    intro r'
    have h1 : HasFDerivAt g (fderiv ℝ g (φ s p + r' • ν)) (φ s p + r' • ν) :=
      (hg.differentiable (by simp) _).hasFDerivAt
    have h2 : HasDerivAt (fun r' : ℝ => φ s p + r' • ν) ν r' := by
      have := ((hasDerivAt_id r').smul_const ν).const_add (φ s p)
      simpa using this
    exact h1.comp_hasDerivAt r' h2
  have hmono : StrictMonoOn (fun r' : ℝ => g (φ s p + r' • ν)) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun r' _ => (hderiv r').continuousAt.continuousWithinAt) fun r' hr' => ?_
    rw [interior_Ioo] at hr'
    rw [(hderiv r').deriv]
    exact hpos s r' hsδ (abs_lt.2 hr')
  have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hrmem : r ∈ Ioo (-δ) δ := abs_lt.1 hrδ
  have hval : (fun r' : ℝ => g (φ s p + r' • ν)) r = (fun r' : ℝ => g (φ s p + r' • ν)) 0 := by
    show g (φ s p + r • ν) = g (φ s p + (0 : ℝ) • ν)
    rw [zero_smul, add_zero, hφ.level]
    exact hlevel
  have hr0 : r = 0 := hmono.injOn hrmem h0mem hval
  refine ⟨s, lt_of_lt_of_le hs (min_le_right _ _), ?_⟩
  show φ s p + r • ν = φ s p
  rw [hr0, zero_smul, add_zero]

/-- The group of **periods** of the point `p` under a Hamiltonian flow: the times `s` at which
the orbit of `p` passes through a deck translate of `p`. -/
def periods (hφ : IsHamiltonianFlow g φ) (p : ℝ × ℝ) : AddSubgroup ℝ where
  carrier := {s | ∃ k : ℤ, φ s p = p + deck k}
  zero_mem' := ⟨0, by rw [hφ.zero, deck_zero, add_zero]⟩
  add_mem' := by
    rintro s s' ⟨k, hk⟩ ⟨k', hk'⟩
    exact ⟨k + k', by rw [hφ.add, hk', hφ.apply_add_deck, hk, deck_add, add_assoc]⟩
  neg_mem' := by
    rintro s ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h1 : φ (-s) (φ s p) = p := hφ.neg_apply s p
    rw [hk, hφ.apply_add_deck] at h1
    rw [deck_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
    exact h1

/-- A time is a period of `p` when the flow moves `p` to a deck translate of itself. -/
theorem mem_periods (hφ : IsHamiltonianFlow g φ) {p : ℝ × ℝ} {s : ℝ} :
    s ∈ hφ.periods p ↔ ∃ k : ℤ, φ s p = p + deck k := Iff.rfl

/-- Two times at which the orbit of `p` passes through deck translates of the same point differ
by a period. -/
theorem sub_mem_periods (hφ : IsHamiltonianFlow g φ) {p : ℝ × ℝ} {s s' : ℝ} {k : ℤ}
    (h : φ s p = φ s' p + deck k) : s - s' ∈ hφ.periods p := by
  refine ⟨k, ?_⟩
  have h1 : φ (-s') (φ s p) = φ (-s') (φ s' p + deck k) := congrArg _ h
  rw [hφ.apply_add_deck, hφ.neg_apply, ← hφ.add] at h1
  rw [sub_eq_neg_add]
  exact h1

/-- The periods of a point of the orbit of `p`, or of a deck translate of it, are the periods
of `p`. -/
theorem periods_apply_add_deck (hφ : IsHamiltonianFlow g φ) (p : ℝ × ℝ) (s : ℝ) (k : ℤ) :
    hφ.periods (φ s p + deck k) = hφ.periods p := by
  ext r
  simp only [mem_periods]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [hφ.apply_add_deck, ← hφ.add, add_comm r s, hφ.add] at hl
    have h1 : φ (-s) (φ s (φ r p) + deck k) = φ (-s) (φ s p + deck k + deck l) := congrArg _ hl
    rw [hφ.apply_add_deck, hφ.apply_add_deck, hφ.apply_add_deck, hφ.neg_apply, hφ.neg_apply] at h1
    exact add_right_cancel (b := deck k) (by rw [h1]; abel)
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [hφ.apply_add_deck, ← hφ.add, add_comm r s, hφ.add, hl, hφ.apply_add_deck]
    abel

/-- The group of periods is closed. -/
theorem isClosed_periods (hφ : IsHamiltonianFlow g φ) (p : ℝ × ℝ) :
    IsClosed (hφ.periods p : Set ℝ) := by
  have h : (hφ.periods p : Set ℝ) = (fun s => φ s p - p) ⁻¹' range deck := by
    ext s
    simp only [SetLike.mem_coe, mem_periods, mem_preimage, mem_range]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk]; abel⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk]; abel⟩
  rw [h]
  exact isClosed_range_deck.preimage ((hφ.contDiff_orbit p).continuous.sub continuous_const)

/-- At a point where the Hamiltonian field does not vanish, small nonzero times are not
periods. -/
theorem exists_pos_forall_mem_periods (hφ : IsHamiltonianFlow g φ) {p : ℝ × ℝ}
    (hp : hamiltonian g p ≠ 0) : ∃ η > 0, ∀ s ∈ hφ.periods p, |s| < η → s = 0 := by
  have hd0 : HasDerivAt (fun r => φ r p) (hamiltonian g p) 0 := by
    have := hφ.hasDerivAt 0 p
    rwa [hφ.zero] at this
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), φ s p ≠ p := hd0.eventually_ne hp
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖φ s p - p‖ < 2 * Real.pi := by
    have hc : Continuous fun s => ‖φ s p - p‖ :=
      ((hφ.contDiff_orbit p).continuous.sub continuous_const).norm
    refine (isOpen_lt hc continuous_const).mem_nhds ?_
    show ‖φ 0 p - p‖ < 2 * Real.pi
    rw [hφ.zero, sub_self, norm_zero]
    positivity
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → φ s p ≠ p ∧ ‖φ s p - p‖ < 2 * Real.pi := by
    have h1' : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → φ s p ≠ p := by
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with s hs hs0
      exact hs hs0
    filter_upwards [h1', h2] with s hs1 hs2 hs0
    exact ⟨hs1 hs0, hs2⟩
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 h3
  refine ⟨η, hη, fun s hs hsη => ?_⟩
  by_contra hs0
  obtain ⟨hne, hlt⟩ := hball (show s ∈ Metric.ball (0 : ℝ) η by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hsη) hs0
  obtain ⟨k, hk⟩ := hφ.mem_periods.1 hs
  rcases eq_or_ne k 0 with rfl | hk0
  · apply hne
    rw [hk, deck_zero, add_zero]
  · have h4 : φ s p - p = deck k := by rw [hk]; abel
    rw [h4] at hlt
    exact absurd (two_pi_le_norm_deck hk0) (not_le.2 hlt)

/-- Every point of a regular level of a height function has a positive period: its
orbit closes up modulo the deck translations, because the level is compact modulo these. -/
theorem exists_pos_mem_periods (hφ : IsHamiltonianFlow g φ) (hg : IsAnnulusHeight g) {c : ℝ}
    (hreg : ∀ p, g p = c → fderiv ℝ g p ≠ 0) {p₀ : ℝ × ℝ}
    (hp₀ : g p₀ = c) : ∃ T > 0, T ∈ hφ.periods p₀ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the points of the orbit at integer times, moved into a fundamental domain
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℤ, ∀ n : ℕ, k n = -toIcoDiv hpi 0 (φ n p₀).1 := ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ × ℝ, ∀ n : ℕ, x n = φ n p₀ + Knot.deck (k n) :=
    ⟨_, fun _ => rfl⟩
  have hgx : ∀ n, g (x n) = c := fun n => by
    rw [hx, hg.apply_add_deck, hφ.level, hp₀]
  have hxK : ∀ n, x n ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (min c 0) (max c 1) := by
    intro n
    refine ⟨?_, by have := hg.snd_mem_Icc (x n); rwa [hgx n] at this⟩
    have h1 := sub_toIcoDiv_zsmul_mem_Ico hpi 0 (φ n p₀).1
    have h2 : (x n).1 = (φ n p₀).1 - toIcoDiv hpi 0 (φ n p₀).1 • (2 * Real.pi) := by
      rw [hx, hk]
      simp only [Prod.fst_add, deck_fst, Int.cast_neg, zsmul_eq_mul]
      ring
    rw [← h2, zero_add] at h1
    exact ⟨h1.1, h1.2.le⟩
  obtain ⟨a, -, ψ, hψ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hxK
  have hga : g a = c := by
    have h1 : Tendsto (fun n => g ((x ∘ ψ) n)) atTop (𝓝 (g a)) :=
      (hg.contDiff.continuous.tendsto a).comp hlim
    have h2 : (fun n => g ((x ∘ ψ) n)) = fun _ => c := funext fun n => hgx (ψ n)
    rw [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hbox := hφ.eventually_exists_eq hg.contDiff (hreg a hga) (η := 1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually hbox)
  obtain ⟨s₁, hs₁, h1⟩ := hN N le_rfl (by rw [hga]; exact hgx (ψ N))
  obtain ⟨s₂, hs₂, h2⟩ := hN (N + 1) (Nat.le_succ N) (by rw [hga]; exact hgx (ψ (N + 1)))
  have hlt : ψ N < ψ (N + 1) := hψ (Nat.lt_succ_self N)
  have hlt' : (ψ N : ℝ) + 1 ≤ ψ (N + 1) := by exact_mod_cast hlt
  -- both points flow back to `a`
  have e1 : φ (ψ N - s₁) p₀ + Knot.deck (k (ψ N)) = a := by
    have h : φ (-s₁) (x (ψ N)) = a := by
      have h1' : x (ψ N) = φ s₁ a := h1
      rw [h1', hφ.neg_apply]
    have h' : φ (-s₁) (φ (ψ N) p₀ + Knot.deck (k (ψ N))) = a := by
      rw [← hx]
      exact h
    rw [hφ.apply_add_deck, ← hφ.add] at h'
    rw [sub_eq_neg_add]
    exact h'
  have e2 : φ (ψ (N + 1) - s₂) p₀ + Knot.deck (k (ψ (N + 1))) = a := by
    have h : φ (-s₂) (x (ψ (N + 1))) = a := by
      have h2' : x (ψ (N + 1)) = φ s₂ a := h2
      rw [h2', hφ.neg_apply]
    have h' : φ (-s₂) (φ (ψ (N + 1)) p₀ + Knot.deck (k (ψ (N + 1)))) = a := by
      rw [← hx]
      exact h
    rw [hφ.apply_add_deck, ← hφ.add] at h'
    rw [sub_eq_neg_add]
    exact h'
  have e3 : φ (ψ (N + 1) - s₂) p₀ =
      φ (ψ N - s₁) p₀ + Knot.deck (k (ψ N) - k (ψ (N + 1))) := by
    have h3 : Knot.deck (k (ψ N) - k (ψ (N + 1))) =
        Knot.deck (k (ψ N)) - Knot.deck (k (ψ (N + 1))) := by
      rw [sub_eq_add_neg, deck_add, deck_neg, sub_eq_add_neg]
    have h4 : φ (ψ (N + 1) - s₂) p₀ =
        φ (ψ N - s₁) p₀ + Knot.deck (k (ψ N)) - Knot.deck (k (ψ (N + 1))) :=
      eq_sub_of_add_eq (e2.trans e1.symm)
    rw [h3, h4]
    abel
  refine ⟨ψ (N + 1) - s₂ - (ψ N - s₁), ?_, hφ.sub_mem_periods e3⟩
  have := abs_lt.1 hs₁
  have := abs_lt.1 hs₂
  linarith

/-- **The least period.**  Every point `p₀` of a regular level of a height function
has a least positive period `T`: the periods of `p₀` are the integer multiples of `T`. -/
theorem exists_period (hφ : IsHamiltonianFlow g φ) (hg : IsAnnulusHeight g) {c : ℝ}
    (hreg : ∀ p, g p = c → fderiv ℝ g p ≠ 0) {p₀ : ℝ × ℝ}
    (hp₀ : g p₀ = c) :
    ∃ T > 0, T ∈ hφ.periods p₀ ∧ ∀ s ∈ hφ.periods p₀, ∃ m : ℤ, s = m * T := by
  obtain ⟨T', hT', hT'mem⟩ := hφ.exists_pos_mem_periods hg hreg hp₀
  have hX : hamiltonian g p₀ ≠ 0 := fun h => hreg p₀ hp₀ ((hamiltonian_eq_zero_iff g p₀).1 h)
  obtain ⟨η, hη, hiso⟩ := hφ.exists_pos_forall_mem_periods hX
  rcases AddSubgroup.dense_or_cyclic (hφ.periods p₀) with hdense | ⟨a, ha⟩
  · exfalso
    have h1 : (hφ.periods p₀ : Set ℝ) = univ := by
      rw [← (hφ.isClosed_periods p₀).closure_eq]
      exact hdense.closure_eq
    have h2 : η / 2 ∈ hφ.periods p₀ := by
      have : η / 2 ∈ (hφ.periods p₀ : Set ℝ) := by
        rw [h1]
        exact mem_univ _
      exact this
    have h3 := hiso (η / 2) h2 (by rw [abs_of_pos (by positivity)]; linarith)
    linarith
  · have hmem : ∀ s, s ∈ hφ.periods p₀ ↔ ∃ n : ℤ, n • a = s := fun s => by
      rw [ha]
      exact AddSubgroup.mem_closure_singleton
    have ha0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨n, hn⟩ := (hmem T').1 hT'mem
      rw [smul_zero] at hn
      linarith
    have hamem : a ∈ hφ.periods p₀ := (hmem a).2 ⟨1, one_smul _ _⟩
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · refine ⟨-a, by linarith, neg_mem hamem, fun s hs => ?_⟩
      obtain ⟨n, hn⟩ := (hmem s).1 hs
      refine ⟨-n, ?_⟩
      rw [← hn, zsmul_eq_mul]
      push_cast
      ring
    · refine ⟨a, hpos, hamem, fun s hs => ?_⟩
      obtain ⟨n, hn⟩ := (hmem s).1 hs
      exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩

/-- Two points of the plane lie on the same orbit of the flow modulo the deck translations. -/
def SameOrbit (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (p q : ℝ × ℝ) : Prop :=
  ∃ (s : ℝ) (k : ℤ), q = φ s p + Knot.deck k

/-- Every point lies on its own orbit. -/
theorem sameOrbit_refl (hφ : IsHamiltonianFlow g φ) (p : ℝ × ℝ) : SameOrbit φ p p :=
  ⟨0, 0, by rw [hφ.zero, deck_zero, add_zero]⟩

/-- Lying on the same orbit is a symmetric relation. -/
theorem SameOrbit.symm (hφ : IsHamiltonianFlow g φ) {p q : ℝ × ℝ} (h : SameOrbit φ p q) :
    SameOrbit φ q p := by
  obtain ⟨s, k, rfl⟩ := h
  refine ⟨-s, -k, ?_⟩
  rw [hφ.apply_add_deck, hφ.neg_apply, deck_neg]
  abel

/-- Lying on the same orbit is a transitive relation. -/
theorem SameOrbit.trans (hφ : IsHamiltonianFlow g φ) {p q r : ℝ × ℝ} (h : SameOrbit φ p q)
    (h' : SameOrbit φ q r) : SameOrbit φ p r := by
  obtain ⟨s, k, rfl⟩ := h
  obtain ⟨s', k', rfl⟩ := h'
  refine ⟨s' + s, k + k', ?_⟩
  rw [hφ.apply_add_deck, ← hφ.add, deck_add]
  abel

/-- **The orbits of a regular level.**  A regular level of a height function
consists of finitely many orbits of the Hamiltonian flow modulo the deck translations: there are
points `p 0, …, p (n - 1)` of the level such that every point of the level lies on the orbit of
exactly one of them. -/
theorem exists_orbits (hφ : IsHamiltonianFlow g φ) (hg : IsAnnulusHeight g) {c : ℝ}
    (hreg : ∀ p, g p = c → fderiv ℝ g p ≠ 0) :
    ∃ (n : ℕ) (p : Fin n → ℝ × ℝ), (∀ i, g (p i) = c) ∧
      (∀ q, g q = c → ∃ i, SameOrbit φ (p i) q) ∧ ∀ i j, SameOrbit φ (p i) (p j) → i = j := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- a finite cover of a fundamental domain of the level by flow boxes
  have hKc : IsCompact ((Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (min c 0) (max c 1)) ∩ g ⁻¹' {c}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_singleton.preimage hg.contDiff.continuous)
  obtain ⟨t, htK, htcover⟩ := hKc.elim_nhds_subcover
    (fun a => {q | g q = c → SameOrbit φ a q}) (fun a ha => by
      have hga : g a = c := ha.2
      filter_upwards [hφ.eventually_exists_eq hg.contDiff (hreg a hga) one_pos] with q hq hqc
      obtain ⟨s, -, rfl⟩ := hq (by rw [hga, hqc])
      exact ⟨s, 0, by rw [deck_zero, add_zero]⟩)
  have hcover : ∀ q, g q = c → ∃ a ∈ t, SameOrbit φ a q := by
    intro q hq
    have h1 := sub_toIcoDiv_zsmul_mem_Ico hpi 0 q.1
    set q' : ℝ × ℝ := q + Knot.deck (-toIcoDiv hpi 0 q.1) with hq'
    have hgq' : g q' = c := by rw [hq', hg.apply_add_deck, hq]
    have h2 : q'.1 = q.1 - toIcoDiv hpi 0 q.1 • (2 * Real.pi) := by
      rw [hq']
      simp only [Prod.fst_add, deck_fst, Int.cast_neg, zsmul_eq_mul]
      ring
    rw [← h2, zero_add] at h1
    have hmem : q' ∈ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (min c 0) (max c 1)) ∩ g ⁻¹' {c} :=
      ⟨⟨⟨h1.1, h1.2.le⟩, by have := hg.snd_mem_Icc q'; rwa [hgq'] at this⟩, hgq'⟩
    obtain ⟨a, hat, haq⟩ := mem_iUnion₂.1 (htcover hmem)
    refine ⟨a, hat, (haq hgq').trans hφ ⟨0, toIcoDiv hpi 0 q.1, ?_⟩⟩
    rw [hφ.zero, hq', add_assoc, ← deck_add, neg_add_cancel, deck_zero, add_zero]
  -- the quotient of the level by the orbit relation is finite
  let S : Setoid {q : ℝ × ℝ // g q = c} :=
    { r := fun q q' => SameOrbit φ q.1 q'.1
      iseqv := ⟨fun q => sameOrbit_refl hφ q.1, fun h => h.symm hφ, fun h h' => h.trans hφ h'⟩ }
  have hfin : Finite (Quotient S) := by
    have hsurj : Function.Surjective
        (fun a : t => (Quotient.mk S ⟨a.1, (htK a.1 a.2).2⟩ : Quotient S)) := by
      intro Q
      obtain ⟨⟨q, hq⟩, rfl⟩ := Quotient.exists_rep Q
      obtain ⟨a, hat, haq⟩ := hcover q hq
      exact ⟨⟨a, hat⟩, Quotient.sound haq⟩
    exact Finite.of_surjective _ hsurj
  let e : Quotient S ≃ Fin (Nat.card (Quotient S)) := Finite.equivFin _
  refine ⟨Nat.card (Quotient S), fun i => (Quotient.out (e.symm i)).1,
    fun i => (Quotient.out (e.symm i)).2, fun q hq => ?_, fun i j hij => ?_⟩
  · refine ⟨e (Quotient.mk S ⟨q, hq⟩), ?_⟩
    show SameOrbit φ (Quotient.out (e.symm (e (Quotient.mk S ⟨q, hq⟩)))).1 q
    rw [Equiv.symm_apply_apply]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk S ⟨q, hq⟩))
  · have h1 : Quotient.mk S (Quotient.out (e.symm i)) = Quotient.mk S (Quotient.out (e.symm j)) :=
      Quotient.sound hij
    rw [Quotient.out_eq, Quotient.out_eq] at h1
    exact e.symm.injective h1

end IsHamiltonianFlow

end Knot
