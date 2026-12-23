/-
Bicollars of compact regular zero sets in space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LineOrientation
import Canon.Lemmas.Links2.Proofs.Manifold.SideCollar
import Canon.Lemmas.Links2.Proofs.Manifold3.SplittingDiscs
import Canon.Manifold.Orientation.Euclidean
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel

/-!
# Bicollars of compact regular zero sets

A smooth function on space whose zero set is compact and regular has this surface as the level zero
of an orientation-preserving bicollar, with the negative levels where the function is positive.

## Main results

* `Published2.Links.Heegaard.frontier_pos`: the surface is the frontier of the positive side.
* `Published2.Links.Heegaard.exists_isBicollarBounding`: the bicollar.
-/

open Filter Function Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Heegaard

/-- A regular zero set is the frontier of the part where the function is positive. -/
theorem frontier_pos {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    frontier {x | 0 < h x} = {x | h x = 0} := by
  rw [← Manifold3.frontier_nonpos hh hreg, ← frontier_compl]
  simp only [compl_ofPred, not_lt]

/-- Far from a compact regular zero set a function on space may be made constant without a change of
signs; here the signs are moreover reversed. -/
theorem exists_function {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hS : IsCompact {x | h x = 0}) :
    ∃ k : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, k x < 0 ↔ 0 < h x) ∧
      (∀ x, k x = 0 ↔ h x = 0) ∧ (∀ x, h x = 0 → k =ᶠ[𝓝 x] fun y => -h y) ∧
      IsCompact {x | |k x| ≤ 1 / 2} := by
  obtain ⟨R, hR, hSR⟩ : ∃ R : ℝ, 0 < R ∧ {x | h x = 0} ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hS.isBounded.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨R, R + 1, hR, by linarith⟩
  let k (x : EuclideanSpace ℝ (Fin 3)) : ℝ := -(χ x * h x + (1 - χ x) * SignType.sign (h x))
  have hneg : ∀ x, 0 < h x → k x < 0 := fun x hx => by
    have h1 := sub_nonneg.2 (χ.le_one (x := x))
    rw [neg_lt_zero, sign_pos hx, SignType.coe_one, mul_one]
    rcases (χ.nonneg (x := x)).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 hx) h1
  have hpos : ∀ x, h x < 0 → 0 < k x := fun x hx => by
    have h1 := sub_nonneg.2 (χ.le_one (x := x))
    rw [neg_pos, sign_neg hx, SignType.coe_neg_one, mul_neg_one]
    rcases (χ.nonneg (x := x)).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h0 hx) (neg_nonpos.2 h1)
  have hnear : ∀ x, h x = 0 → k =ᶠ[𝓝 x] fun y => -h y := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds (hSR hx)] with y hy
    simp [k, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hconst : ∀ x (s : ℝ), (∀ᶠ y in 𝓝 x, (SignType.sign (h y) : ℝ) = s) → ContDiffAt ℝ ∞ k x :=
    fun x s hs => ((χ.contDiff.mul hh).add
      ((contDiff_const.sub χ.contDiff).mul contDiff_const)).neg.contDiffAt.congr_of_eventuallyEq
        (hs.mono fun y hy => by simp only [k, hy]; rfl)
  have hk : ContDiff ℝ ∞ k := contDiff_iff_contDiffAt.2 fun x => by
    rcases lt_trichotomy (h x) 0 with hx | hx | hx
    · refine hconst x (-1) ?_
      filter_upwards [(isOpen_Iio.preimage hh.continuous).mem_nhds hx] with y hy
      rw [sign_neg hy, SignType.coe_neg_one]
    · exact hh.neg.contDiffAt.congr_of_eventuallyEq (hnear x hx)
    · refine hconst x 1 ?_
      filter_upwards [(isOpen_Ioi.preimage hh.continuous).mem_nhds hx] with y hy
      rw [sign_pos hy, SignType.coe_one]
  have hzero : ∀ x, h x = 0 → k x = 0 := fun x hx =>
    (hnear x hx).self_of_nhds.trans (neg_eq_zero.2 hx)
  refine ⟨k, hk, fun x => ⟨fun hx => ?_, hneg x⟩, fun x => ⟨fun hx => ?_, hzero x⟩, hnear,
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 1)).of_isClosed_subset
      (isClosed_le hk.continuous.abs continuous_const) fun x hx => ?_⟩
  · rcases lt_trichotomy (h x) 0 with h0 | h0 | h0
    exacts [absurd hx (hpos x h0).le.not_gt, absurd (hzero x h0) hx.ne, h0]
  · rcases lt_trichotomy (h x) 0 with h0 | h0 | h0
    exacts [absurd hx (hpos x h0).ne', h0, absurd hx (hneg x h0).ne]
  · by_contra hxR
    have hx0 : h x ≠ 0 := fun h0 => hxR (ball_subset_closedBall
      (ball_subset_ball (by linarith) (hSR h0)))
    have h1 : |k x| = 1 := by
      rw [mem_closedBall, not_le] at hxR
      simp only [k, χ.zero_of_le_dist hxR.le, zero_mul, zero_add, sub_zero, one_mul, abs_neg]
      rcases hx0.lt_or_gt with hx | hx
      · simp [sign_neg hx]
      · simp [sign_pos hx]
    rw [mem_ofPred_eq, h1] at hx
    norm_num at hx

/-- Every compact regular zero set in space is the level zero of an orientation-preserving bicollar
of a closed oriented surface, with the negative levels where the function is positive. -/
theorem exists_isBicollarBounding {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hS : IsCompact {x | h x = 0}) :
    ∃ (S : Canon.ClosedOrientedManifold 2) (C : S.carrier × ℝ → EuclideanSpace ℝ (Fin 3)),
      Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) C {x | 0 < h x} ∧
        ((Manifold.Orientation.ofOther S.orientation).prod Manifold.lineOrientation).Preserves
          (Manifold.Orientation.euclidean 3) C := by
  obtain ⟨k, hk, hkn, hk0, hnear, hb⟩ := exists_function (contMDiff_iff_contDiff.1 hh) hS
  obtain ⟨m⟩ := Canon.Chartwise.nonempty_levelModel_of_isCompact (Canon.standardOrientation 3)
    hk.contMDiff (fun x hx => by
      rw [(hnear x ((hk0 x).1 hx)).mfderiv_eq]
      exact WaldhausenSphere.regular_neg hreg x (by simpa using (hk0 x).1 hx)) (by norm_num) hb
  refine ⟨m.surface, m.collar, Manifold.isSideCollar_iff.1 ⟨m.isLocalDiffeomorph, m.injective,
    fun p t => ?_, isOpen_lt continuous_const hh.continuous, ?_⟩, ?_⟩
  · rw [mem_ofPred_eq, ← hkn, ← not_le, le_iff_lt_or_eq, m.pos_iff, eq_comm, m.zero_iff, eq_comm,
      ← le_iff_lt_or_eq, not_le]
  · rw [frontier_pos hh hreg]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨p, t⟩, rfl⟩ := m.zeros_subset ((hk0 x).2 hx)
      exact ⟨(p, t), ⟨mem_univ _, (m.zero_iff p t).1 ((hk0 _).2 hx)⟩, rfl⟩
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact (hk0 _).1 ((m.zero_iff p t).2 ht)
  · rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_prod,
      GilmerMasbaum.toOther_lineOrientation, Manifold.Orientation.toOther_euclidean]
    exact m.preservesOrientation

end Published2.Links.Heegaard

end
