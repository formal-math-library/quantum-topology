/-
The lens of two steps with a slight side.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepJumps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLensBands
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepSide

/-!
# The lens of two steps with a slight side

When two steps have a slight side, a loop runs beside the pairs of strands on that side, off both
families: on each level it is just past the outer strand of its pair and before the next one.
So the levels next to the lens on both sides, and every point joined to a level just past a pair,
are in one region of the two families, and the lens is seen from there.

## Main definitions

* `KnotFloer.SurgeryFormula.IsPastPair`: a level just past a pair.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.exists_sideLoop`: the loop.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_isStepLens`: the lens.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (IsBand wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- *A level just past a pair*: beyond both strands of the pair `k` on the side of `r` and before
the next two. -/
def IsPastPair (L' L : ℤ → ℝ → ℝ) (d : ℤ) (r : Bool) (k : ℤ) (s θ : ℝ) : Prop :=
  0 < turnSign r * (s - L' (k + d) θ) ∧ 0 < turnSign r * (s - L k θ) ∧
    0 < turnSign r * (L' (k + d + turnStep r) θ - s) ∧ 0 < turnSign r * (L (k + turnStep r) θ - s)

/-- Between two levels past one pair there is no strand. -/
theorem IsPastPair.ne_of_mem {L' L : ℤ → ℝ → ℝ} {d k : ℤ} {r : Bool} {s s' y θ : ℝ}
    (hL' : StrictMono fun j => L' j θ) (hL : StrictMono fun j => L j θ)
    (h : IsPastPair L' L d r k s θ) (h' : IsPastPair L' L d r k s' θ) (hy : y ∈ uIcc s s')
    (l : ℤ) : y ≠ L' l θ ∧ y ≠ L l θ := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h
  obtain ⟨b₁, b₂, b₃, b₄⟩ := h'
  have key : ∀ {A : ℤ → ℝ → ℝ}, (StrictMono fun j => A j θ) → ∀ {m : ℤ},
      0 < turnSign r * (s - A m θ) → 0 < turnSign r * (A (m + turnStep r) θ - s) →
      0 < turnSign r * (s' - A m θ) → 0 < turnSign r * (A (m + turnStep r) θ - s') →
      y ≠ A l θ := by
    intro A hA m u₁ u₂ v₁ v₂ e
    cases r
    · simp only [turnSign, turnStep, cond_false, one_mul] at u₁ u₂ v₁ v₂
      have h1 : m < l := hA.lt_iff_lt.1 (show A m θ < A l θ by
        rw [← e]; exact (lt_min (by linarith) (by linarith)).trans_le hy.1)
      have h2 : l < m + 1 := hA.lt_iff_lt.1 (show A l θ < A (m + 1) θ by
        rw [← e]; exact hy.2.trans_lt (max_lt (by linarith) (by linarith)))
      omega
    · simp only [turnSign, turnStep, cond_true] at u₁ u₂ v₁ v₂
      have h1 : l < m := hA.lt_iff_lt.1 (show A l θ < A m θ by
        rw [← e]; exact hy.2.trans_lt (max_lt (by linarith) (by linarith)))
      have h2 : m + -1 < l := hA.lt_iff_lt.1 (show A (m + -1) θ < A l θ by
        rw [← e]; exact (lt_min (by linarith) (by linarith)).trans_le hy.1)
      omega
  exact ⟨key hL' a₁ a₃ b₁ b₃, key hL a₂ a₄ b₂ b₄⟩

/-- A torus point whose angle is strictly between two neighbouring strands is off the loop. -/
theorem IsAngleStrands.notMem_torusLoop {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {q : ℕ} {N : ℤ} {A : ℤ → ℝ → ℝ} {a₀ δ₀ : ℝ}
    (h : IsAngleStrands q N A) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) {r : Bool} {x c : ℝ} {j : ℤ}
    (g₁ : 0 < turnSign r * (c - A j (-(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀)))
    (g₂ : 0 < turnSign r *
      (A (j + turnStep r) (-(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀) - c)) :
    torusPoint T x c ∉ range (torusLoop T q (stackedLevel N a₀ δ₀ A)) := fun hr => by
  obtain ⟨k₀, l₀, e⟩ := (h.isSlopeLevel hδ hδ1).mem_range_torusLoop_iff.1 hr
  set i := windowIndex a₀ x
  set θ := -(x - a₀ - i * (2 * π)) / δ₀
  have est : stackedLevel N a₀ δ₀ A (x + k₀ * (2 * π)) + l₀ * (2 * π) =
      A (N * i + (N * k₀ + l₀ * q)) θ := by
    rw [stackedLevel, windowIndex_add_int_mul, show N * i + (N * k₀ + l₀ * q) =
      N * (i + k₀) + l₀ * q by ring, h.add_mul]
    simp only [θ, i]
    push_cast
    ring_nf
  rw [e, est] at g₁ g₂
  generalize N * i + (N * k₀ + l₀ * q) = n at g₁ g₂
  cases r <;> simp only [turnSign, turnStep, cond_true, cond_false, one_mul] at g₁ g₂
  · have h1 : j < n := (h.strictMono θ).lt_iff_lt.1 (show A j θ < A n θ by linarith)
    have h2 : n < j + 1 := (h.strictMono θ).lt_iff_lt.1 (show A n θ < A (j + 1) θ by linarith)
    omega
  · have h1 : n < j := (h.strictMono θ).lt_iff_lt.1 (show A n θ < A j θ by linarith)
    have h2 : j + -1 < n := (h.strictMono θ).lt_iff_lt.1
      (show A (j + -1) θ < A n θ by linarith)
    omega

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {d r₀ : ℤ} {l₁ h₁ l₂ h₂ γ₀ ρ δ : ℝ} {r : Bool} {G₀ : ℝ × ℝ → S}
  (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)

omit [RiemannSurface S] in
/-- In the middle the side of an angle is the side of its level. -/
theorem levels_of_angles (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι) {M : ℤ → ℝ → ℝ}
    {b₀ : ℝ} (hM : IsBandStrands q N ε b₀ M) {s θ : ℝ} {l : ℤ} (hθ : |θ| ≤ 3 / 4) (j : ℤ) :
    (0 < turnSign r * (σ (s, θ) - angleStrands σ M j θ) →
        0 < turnSign r * (s + l * (2 * π) - M (j + l * q) θ)) ∧
      (0 < turnSign r * (angleStrands σ M j θ - σ (s, θ)) →
        0 < turnSign r * (M (j + l * q) θ - (s + l * (2 * π)))) := by
  have hmono := strictMono_angle W hι (hθ.trans_lt (by norm_num))
  rw [angleStrands_middle hθ, hM.add_mul]
  cases r <;> simp only [turnSign, cond_true, cond_false, one_mul] <;>
    constructor <;> intro h
  all_goals
    have hne : s ≠ M j θ := fun e => by rw [e] at h; simp at h
    rcases lt_or_gt_of_ne hne with h' | h' <;> linarith [hmono h']

namespace IsStepSystem

include D

omit [RiemannSurface S] in
/-- A point of the band off both rows of strands is off both families. -/
theorem band_notMem_pair {s θ : ℝ} (hθ : |θ| ≤ 3 / 4) (h : ∀ l, s ≠ L' l θ ∧ s ≠ L l θ) :
    F.band F.μ (s, θ) ∉
      circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ) := by
  rintro (hm | hm)
  exacts [D.upper.band_notMem_wave D.waves.small' hθ (fun l => (h l).1) hm,
    D.lower.band_notMem_wave D.waves.small hθ (fun l => (h l).2) hm]

variable (hW : IsBandWidth σ γ₀ ρ δ) (hδ : δ ≤ ρ / 2) (H : IsStepSide L' L d r₀ l₁ δ r)
  (hgap : ∀ k θ, γ₀ ≤ L' (k + 1) θ - L' k θ) (hgap₂ : ∀ k θ, γ₀ ≤ L (k + 1) θ - L k θ)
  (hG₀ : IsCurveBand T ι q (stackedLevel N a₀ δ₀ (angleStrands σ L')) ρ G₀)
  (hb : ∀ k, ∃ l : ℤ, |b' + slotLevel q ε k - l * (2 * π) - F.s₀| + ρ ≤ η)

include hW hδ H hgap hgap₂ hG₀ hb

omit [RiemannSurface S] in
/-- **A loop beside the pairs**, off both families, passing just past every pair at every
height of the middle. -/
theorem exists_sideLoop : ∃ R : Set S, IsPreconnected R ∧
    R ⊆ (circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))ᶜ ∧
    ∀ k θ, |θ| ≤ 3 / 4 → ∃ s, IsPastPair L' L d r k s θ ∧ F.band F.μ (s, θ) ∈ R := by
  have W := D.upper.frame
  have hι := D.upper.injective
  have hA' := D.upper.strands.isAngleStrands W hι
  have hA := D.lower.strands.isAngleStrands W hι
  set A' := angleStrands σ L'
  set A := angleStrands σ L
  have hS' := hA'.isSlopeLevel (a₀ := a₀) W.pos W.le_one
  have hS := (hA.shift (-d)).isSlopeLevel (a₀ := a₀) W.pos W.le_one
  have hSn := (hA.shift (-d + turnStep r)).isSlopeLevel (a₀ := a₀) W.pos W.le_one
  set Λ' := stackedLevel N a₀ δ₀ A'
  set Λ := stackedLevel N a₀ δ₀ fun j => A (j + -d)
  set Λn := stackedLevel N a₀ δ₀ fun j => A (j + (-d + turnStep r))
  have hnext : ∀ x, 0 < turnSign r * (Λn x - Λ' x) := fun x => by
    refine angleStrands_pos_side W hι (L' := L') (L := L) ?_
    set i := windowIndex a₀ x
    rw [show N * i + (-d + turnStep r) = N * i + -d + turnStep r by ring]
    have := H.next (N * i + -d) (-(x - a₀ - i * (2 * π)) / δ₀)
    rwa [neg_add_cancel_right] at this
  have hside : ∀ x, turnSign r * (Λ x - Λ' x) ≤ ρ / 2 := fun x => by
    refine hW.side_angle hδ W hι (L' := L') (L := L) ?_
    have := H.side (N * windowIndex a₀ x + -d)
      (-(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀)
    rwa [neg_add_cancel_right] at this
  -- one offset for the whole loop
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ x, m ≤ turnSign r * (Λn x - Λ' x) := by
    have hper : Periodic (fun x => turnSign r * (Λn x - Λ' x)) (q * (2 * π)) := fun x => by
      simp only [hSn.add_period, hS'.add_period, Λn, Λ', add_sub_add_right_eq_sub]
    have hc : Continuous fun x => turnSign r * (Λn x - Λ' x) :=
      continuous_const.mul (hSn.contDiff.continuous.sub hS'.contDiff.continuous)
    obtain ⟨_, ⟨⟨x, rfl⟩, hlb⟩⟩ := (hper.compact_of_continuous
      (mul_pos (by exact_mod_cast hA'.pos) Real.two_pi_pos).ne' hc).exists_isLeast
      (range_nonempty _)
    exact ⟨_, hnext x, fun y => hlb (mem_range_self y)⟩
  -- how far past the first curve
  set τ := min m (min ρ (8 * ρ)) / 4 with hτd
  have hρ := hW.pos
  have hτ : 0 < τ := by positivity
  have hτm : τ < m := by linarith [min_le_left m (min ρ (8 * ρ))]
  have hτρ : τ ≤ ρ / 4 := by linarith [min_le_right m (min ρ (8 * ρ)), min_le_left ρ (8 * ρ)]
  set u : ℝ → ℝ := fun x => max 0 (turnSign r * (Λ x - Λ' x)) + τ with hu
  have hu0 : ∀ x, 0 < u x := fun x => by linarith [le_max_left 0 (turnSign r * (Λ x - Λ' x))]
  have huρ : ∀ x, u x ≤ 3 / 4 * ρ := fun x => by
    linarith [max_le (half_pos hρ).le (hside x)]
  -- off the strands
  have e2 : turnSign r * turnSign r = 1 := by cases r <;> simp [turnSign]
  have hapart : ∀ {M : ℤ → ℝ → ℝ}, (∀ k θ, γ₀ ≤ M (k + 1) θ - M k θ) → ∀ j θ,
      8 * ρ ≤ turnSign r * (angleStrands σ M (j + turnStep r) θ - angleStrands σ M j θ) := by
    intro M hM j θ
    cases r
    · simpa [turnSign, turnStep] using hW.angleStrands_apart hM (lt_add_one j) θ
    · have := hW.angleStrands_apart hM (sub_one_lt j) θ
      simp only [turnSign, turnStep, cond_true, ← sub_eq_add_neg]
      linarith
  have hkey : ∀ x, let i := windowIndex a₀ x; let θ := -(x - a₀ - i * (2 * π)) / δ₀
      0 < turnSign r * (Λ' x + turnSign r * u x - A' (N * i) θ) ∧
        0 < turnSign r * (Λ' x + turnSign r * u x - A (N * i + -d) θ) ∧
        0 < turnSign r * (A' (N * i + turnStep r) θ - (Λ' x + turnSign r * u x)) ∧
        0 < turnSign r * (A (N * i + -d + turnStep r) θ - (Λ' x + turnSign r * u x)) := by
    intro x i θ
    have e' : Λ' x = A' (N * i) θ := rfl
    have eA : Λ x = A (N * i + -d) θ := rfl
    have en : Λn x = A (N * i + -d + turnStep r) θ := by
      show A (N * i + (-d + turnStep r)) θ = _
      rw [← add_assoc]
    have hle := le_max_right 0 (turnSign r * (Λ x - Λ' x))
    have h8 := hapart hgap (N * i) θ
    have h8' := hapart hgap₂ (N * i + -d) θ
    have hnx := hmle x
    have hm' : u x < turnSign r * (Λn x - Λ' x) := by
      rcases max_choice 0 (turnSign r * (Λ x - Λ' x)) with e | e <;> simp only [hu, e]
      · linarith
      · have : turnSign r * (Λn x - Λ' x) = turnSign r * (Λ x - Λ' x) +
            turnSign r * (A (N * i + -d + turnStep r) θ - A (N * i + -d) θ) := by
          rw [eA, en]; ring
        linarith
    have e3 : ∀ z, turnSign r * (Λ' x + turnSign r * u x - z) =
        turnSign r * (Λ' x - z) + u x := fun z => by linear_combination u x * e2
    have e4 : ∀ z, turnSign r * (z - (Λ' x + turnSign r * u x)) =
        turnSign r * (z - Λ' x) - u x := fun z => by linear_combination -(u x) * e2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e3, e', sub_self, mul_zero, zero_add]
      exact hu0 x
    · rw [e3, ← eA]
      simp only [hu]
      linarith
    · rw [e4, e']
      linarith [huρ x]
    · rw [e4, ← en]
      linarith
  set w : ℝ → ℝ := fun y => turnSign r * u (q * y) / ρ with hwd
  have hw : ∀ y, |w y| < 1 := fun y => by
    rw [hwd]
    simp only
    rw [abs_div, abs_turnSign_mul, abs_of_pos hρ, abs_of_pos (hu0 _), div_lt_one hρ]
    linarith [huρ ((q : ℝ) * y)]
  have hang : ∀ y, ι (G₀ (y, w y)) =
      torusPoint T ((q : ℝ) * y) (Λ' (q * y) + turnSign r * u (q * y)) := fun y => by
    rw [hG₀.apply_eq _ (hw y)]
    simp only [hwd]
    rw [mul_div_cancel₀ _ hρ.ne']
  have hwc : Continuous w := by
    simp only [hwd, hu]
    exact (continuous_const.mul (((continuous_const.max (continuous_const.mul
      ((hS.contDiff.continuous.comp (continuous_const.mul continuous_id)).sub
        (hS'.contDiff.continuous.comp (continuous_const.mul continuous_id)))))).add
          continuous_const)).div_const ρ
  refine ⟨range fun y => G₀ (y, w y),
    isPreconnected_range (hG₀.isBand.contMDiff.continuous.comp (continuous_id.prodMk hwc)),
    ?_, fun k θ hθ => ?_⟩
  · rintro _ ⟨y, rfl⟩ hmem
    obtain ⟨k1, k2, k3, k4⟩ := hkey ((q : ℝ) * y)
    have hnot : ∀ {b₀ : ℝ} {M : ℤ → ℝ → ℝ} {c : Circle → S} {u₀ : ℝ × ℝ} {j : ℤ},
        IsBandStrands q N ε b₀ M → IsFractionalCurve T ι a₀ δ₀ σ q N M c →
        |u₀.1| + |u₀.2| ≤ 1 / 4 →
        (let i := windowIndex a₀ ((q : ℝ) * y)
         let θ := -((q : ℝ) * y - a₀ - i * (2 * π)) / δ₀
         0 < turnSign r * (Λ' ((q : ℝ) * y) + turnSign r * u (q * y) -
            angleStrands σ M j θ) ∧
          0 < turnSign r * (angleStrands σ M (j + turnStep r) θ -
            (Λ' ((q : ℝ) * y) + turnSign r * u (q * y)))) →
        G₀ (y, w y) ∉ circleSet (waveFamily F u₀ c) := by
      rintro b₀ M c u₀ j hM hc hv ⟨g₁, g₂⟩ hmem
      obtain ⟨l, o, ho⟩ := mem_iUnion.1 hmem
      rcases eq_or_ne l F.μ with rfl | hl
      swap
      · obtain ⟨o', rfl⟩ := Circle.exp_surjective o
        rw [waveFamily_exp u₀ c hl] at ho
        exact hG₀.band_ne W hι hA' D.upper.gap (fun l => by
          rw [show A' = angleStrands σ L' from rfl, angleStrands, heightCutoff_of_ge (by norm_num)
            (show (7 / 8 : ℝ) ≤ |-1| by norm_num), D.upper.strands.left l (-1) (by norm_num)]
          ring) hb hl (((abs_wave_le u₀ o').trans hv).trans (by norm_num)) (hw y) ho
      rw [waveFamily_self] at ho
      have hB := hM.isAngleStrands W hι
      have hr : torusPoint T ((q : ℝ) * y) (Λ' (q * y) + turnSign r * u (q * y)) ∈
          range (torusLoop T q (stackedLevel N a₀ δ₀ (angleStrands σ M))) :=
        ⟨o, by rw [← hang, ← ho, hc.apply_eq]⟩
      exact hB.notMem_torusLoop W.pos W.le_one g₁ g₂ hr
    rcases hmem with hmem | hmem
    exacts [hnot D.upper.strands D.upper.curve D.waves.small' ⟨k1, k3⟩ hmem,
      hnot D.lower.strands D.lower.curve D.waves.small ⟨k2, k4⟩ hmem]
  · obtain ⟨n, l, hkl⟩ := hA'.exists_window (k + d)
    set x := a₀ + n * (2 * π) - δ₀ * θ with hx
    have hθ1 : |θ| ≤ 1 := hθ.trans (by norm_num)
    obtain ⟨h1, h2⟩ := abs_le.1 hθ1
    have hwin : windowIndex a₀ x = n := windowIndex_eq_iff.2 (by
      rw [hx, show a₀ + n * (2 * π) - δ₀ * θ - a₀ - n * (2 * π) = -(δ₀ * θ) by ring]
      constructor <;> nlinarith [W.pos, W.le_one, Real.pi_gt_three])
    have hheight : -(x - a₀ - n * (2 * π)) / δ₀ = θ := by
      rw [hx]
      field_simp [W.pos.ne']
      ring
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hA'.pos.ne'
    obtain ⟨k1, k2, k3, k4⟩ := hkey x
    rw [hwin, hheight] at k1 k2 k3 k4
    obtain ⟨s, hs, hGs⟩ := hG₀.exists_band_eq W hι (y := x / q) (n := n) (θ := θ)
      (mul_div_cancel₀ x hq) (hθ.trans_lt (by norm_num)) (hw (x / q))
    refine ⟨s + l * (2 * π), ?_, x / q, hGs.trans ((F.isBand F.μ).periodic_int l s θ).symm⟩
    have hval : Λ' x + turnSign r * u x = σ (s, θ) := by
      rw [hs, show Λ' x = A' (N * n) θ by
        rw [show Λ' x = A' (N * windowIndex a₀ x) (-(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀)
          from rfl, hwin, hheight]]
      simp only [hwd, mul_div_cancel₀ x hq]
      rw [mul_div_cancel₀ _ hρ.ne']
    rw [hval] at k1 k2 k3 k4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hkl]; exact (levels_of_angles W hι D.upper.strands hθ _).1 k1
    · rw [show k = N * n + -d + l * q by linarith]
      exact (levels_of_angles W hι D.lower.strands hθ _).1 k2
    · rw [show k + d + turnStep r = N * n + turnStep r + l * q by linarith]
      exact (levels_of_angles W hι D.upper.strands hθ _).2 k3
    · rw [show k + turnStep r = N * n + -d + turnStep r + l * q by linarith]
      exact (levels_of_angles W hι D.lower.strands hθ _).2 k4

omit hgap₂ in
/-- **The lens of two steps with a slight side**, seen from a point off both families that is
joined off them to a level just past a pair. -/
theorem exists_isStepLens (hgapL : ∀ k θ, γ₀ + δ ≤ L (k + 1) θ - L k θ) {x : S}
    (hreach : ∃ s θ k, |θ| ≤ 3 / 4 ∧ IsPastPair L' L d r k s θ ∧
      F.band F.μ (s, θ) ∈
        connectedComponentIn (circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))ᶜ x) :
    ∃ θlo θ₁ θ₂ θhi, θ₁ ∈ Ioo l₁ h₁ ∧ θ₂ ∈ Ioo l₂ h₂ ∧
      IsStepLens F L' L v' v γ' γ γ₀ δ x (r₀ + d) r₀ r θlo θ₁ θ₂ θhi := by
  set U := circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ)
  have hδ0 := hW.near_pos
  obtain ⟨θlo, θ₁, θ₂, θhi, hm₁, hm₂, hord, hnear, hzero, hsign, hout⟩ := H.exists_window D.pair
    D.zone D.zone_le ((D.upper.strands.contDiff _).differentiable (by simp))
    ((D.lower.strands.contDiff _).differentiable (by simp)) hδ0
  obtain ⟨R, hR, hRU, hpast⟩ := D.exists_sideLoop hW hδ H hgap
    (fun k θ => by linarith [hgapL k θ]) hG₀ hb
  have hapart : ∀ θ ∈ Icc θlo θhi, ∀ k ≠ r₀, γ₀ ≤ |L k θ - L' (r₀ + d) θ| := fun θ hθ k hk => by
    obtain ⟨n₁, n₂⟩ := abs_le.1 (hnear θ hθ)
    have hmono : Monotone fun j => L j θ := (D.lower.strands.strictMono θ).monotone
    rcases lt_or_gt_of_ne hk with h | h
    · refine le_trans ?_ (neg_le_abs _)
      linarith [hgapL (r₀ - 1) θ, hmono (show k ≤ r₀ - 1 by omega),
        (show L (r₀ - 1 + 1) θ = L r₀ θ by rw [sub_add_cancel])]
    · refine le_trans ?_ (le_abs_self _)
      linarith [hgapL r₀ θ, hmono (show r₀ + 1 ≤ k by omega)]
  set θu := cond r θ₁ θ₂
  have hu : θu ∈ ({θ₁, θ₂} : Set ℝ) := by cases r <;> simp [θu]
  have hθu : |θu| ≤ 3 / 4 := by
    rcases hu with e | e <;> rw [e, abs_le] <;>
      constructor <;> linarith [hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2]
  have heq := hzero θu hu
  -- points past one pair at one height are joined
  have hjoin : ∀ {k : ℤ} {s s' θ : ℝ}, |θ| ≤ 3 / 4 → IsPastPair L' L d r k s θ →
      IsPastPair L' L d r k s' θ →
      F.band F.μ (s', θ) ∈ connectedComponentIn Uᶜ (F.band F.μ (s, θ)) := by
    intro k s s' θ hθ h h'
    refine (isPreconnected_uIcc.image _ ((F.isBand F.μ).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      ⟨s, left_mem_uIcc, rfl⟩ ?_ ⟨s', right_mem_uIcc, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact D.band_notMem_pair hθ fun l =>
      h.ne_of_mem (D.upper.strands.strictMono θ) (D.lower.strands.strictMono θ) h' hy l
  obtain ⟨sx, θx, kx, hθx, hpx, hcx⟩ := hreach
  obtain ⟨sp, hsp, hspR⟩ := hpast kx θx hθx
  have hRcomp : ∀ z ∈ R, z ∈ connectedComponentIn Uᶜ x := fun z hz => by
    rw [connectedComponentIn_eq hcx, connectedComponentIn_eq (hjoin hθx hpx hsp)]
    exact hR.subset_connectedComponentIn hspR hRU hz
  obtain ⟨sa, hsa, hsaR⟩ := hpast r₀ θu hθu
  obtain ⟨sb, hsb, hsbR⟩ := hpast (r₀ - turnStep r) θu hθu
  obtain ⟨sₗ, sᵤ, hlR, huR, hbet, hfree⟩ : ∃ sₗ sᵤ, F.band F.μ (sₗ, θu) ∈ R ∧
      F.band F.μ (sᵤ, θu) ∈ R ∧ L' (r₀ + d) θu ∈ Ioo sₗ sᵤ ∧
      ∀ s ∈ Icc sₗ sᵤ, s ≠ L' (r₀ + d) θu → ∀ k, s ≠ L' k θu ∧ s ≠ L k θu := by
    obtain ⟨a₁, -, a₃, a₄⟩ := hsa
    obtain ⟨b₁, b₂, b₃, -⟩ := hsb
    rw [show r₀ - turnStep r + d + turnStep r = r₀ + d by ring] at b₃
    have m' := D.upper.strands.strictMono θu
    have m := D.lower.strands.strictMono θu
    cases r <;> simp only [turnSign, turnStep, cond_true, cond_false, one_mul] at a₁ a₃ a₄ b₁ b₂ b₃
    · refine ⟨sb, sa, hsbR, hsaR, ⟨by linarith, by linarith⟩, fun s hs hne k => ⟨fun e => ?_,
        fun e => ?_⟩⟩
      · have h1 : r₀ - 1 + d < k := m'.lt_iff_lt.1 (show L' (r₀ - 1 + d) θu < L' k θu by
          linarith [hs.1])
        have h2 : k < r₀ + d + 1 := m'.lt_iff_lt.1 (show L' k θu < L' (r₀ + d + 1) θu by
          linarith [hs.2])
        exact hne (e.trans (by rw [show k = r₀ + d by omega]))
      · have h1 : r₀ - 1 < k := m.lt_iff_lt.1 (show L (r₀ - 1) θu < L k θu by linarith [hs.1])
        have h2 : k < r₀ + 1 := m.lt_iff_lt.1 (show L k θu < L (r₀ + 1) θu by linarith [hs.2])
        exact hne (e.trans (by rw [show k = r₀ by omega, heq]))
    · refine ⟨sa, sb, hsaR, hsbR, ⟨by linarith, by linarith⟩, fun s hs hne k => ⟨fun e => ?_,
        fun e => ?_⟩⟩
      · have h1 : r₀ + d + -1 < k := m'.lt_iff_lt.1 (show L' (r₀ + d + -1) θu < L' k θu by
          linarith [hs.1])
        have h2 : k < r₀ - -1 + d := m'.lt_iff_lt.1 (show L' k θu < L' (r₀ - -1 + d) θu by
          linarith [hs.2])
        exact hne (e.trans (by rw [show k = r₀ + d by omega]))
      · have h1 : r₀ + -1 < k := m.lt_iff_lt.1 (show L (r₀ + -1) θu < L k θu by linarith [hs.1])
        have h2 : k < r₀ - -1 := m.lt_iff_lt.1 (show L k θu < L (r₀ - -1) θu by linarith [hs.2])
        exact hne (e.trans (by rw [show k = r₀ by omega, heq]))
  -- a compact connected set in the region
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hx : x ∈ Uᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hcx⟩
  have hUo : IsOpen Uᶜ := by
    refine (IsClosed.union ?_ ?_).isOpen_compl
    all_goals refine isClosed_iUnion_of_finite fun i => (isCompact_range ?_).isClosed
    exacts [(D.isMovePair.isCurveFamily).continuous i, (D.isMovePair.isCurveFamily').continuous i]
  have hpc := hUo.connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 hx)
  have hmem := mem_connectedComponentIn hx
  obtain ⟨p, hp⟩ := hpc.joinedIn x hmem _ (hRcomp _ hlR)
  obtain ⟨p', hp'⟩ := hpc.joinedIn x hmem _ (hRcomp _ huR)
  have hsub : range p ∪ range p' ⊆ Uᶜ := union_subset
    (range_subset_iff.2 fun t => connectedComponentIn_subset _ _ (hp t))
    (range_subset_iff.2 fun t => connectedComponentIn_subset _ _ (hp' t))
  exact ⟨θlo, θ₁, θ₂, θhi, hm₁, hm₂, hord, hgap, hnear, hzero, hsign, hout, hapart,
    range p ∪ range p', sₗ, sᵤ, (isCompact_range p.continuous).union
      (isCompact_range p'.continuous),
    (isPreconnected_range p.continuous).union x ⟨0, p.source⟩ ⟨0, p'.source⟩
      (isPreconnected_range p'.continuous),
    Or.inl ⟨0, p.source⟩, disjoint_left.2 fun z hz h => hsub hz (Or.inl h),
    disjoint_left.2 fun z hz h => hsub hz (Or.inr h), Or.inl ⟨1, p.target⟩,
    Or.inr ⟨1, p'.target⟩, hbet, hfree⟩

end IsStepSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
