/-
The steps of a chain on a surgery geometry are admissible.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepAdmissible
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepRows

/-!
# Admissibility along the chains of steps

On a surgery geometry the curves of a chain keep a turn's worth of slots away from the radius of
the longitude at all middle heights, so the segment from `w` to `z` meets only the meridian, and
there only at height zero.  The rows of slots left of the descent and at the middle height make
every seam step admissible at `w` and every bridge step admissible at the far point, including
the last steps beside the twisted curves.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.radius_notMem`: the segment.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.seam_step`, `seam_last`, `bridge_step`,
  `bridge_last`: the segment and admissibility of the four kinds of steps.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.seam_gap`, `seam_last_gap`: the gaps at `w`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {q : ℕ} {n : ℤ} {m a : ℕ} {ε b ξ ζ s₀ : ℝ} {e κ : ℤ → ℝ} {p : ℕ} {θ : ℝ}

/-- A value in the slots of a turn strictly inside a turn above `s₀` is not `s₀`. -/
theorem ne_radius_of_sub_slot (hq : 0 < q) (hε : 0 < ε) {X y : ℝ} (h₀ : s₀ < X)
    (h₁ : X + ε * q ≤ s₀ + 2 * π) {i : ℤ} (hy : y - slotLevel q ε i ∈ Ico X (X + ε)) :
    y ≠ s₀ := by
  obtain ⟨c1, -, c3, -⟩ := slot_cases hq hε hy
  rcases lt_or_ge i 0 with hi | hi
  · linarith [c1 hi]
  · linarith [c3 hi]

/-- In the middle a strand of a step misses the radius. -/
theorem stepLevel_middle_ne_radius (hq : 0 < q) (hε : 0 < ε) (he : ∀ i, |e i| ≤ ζ)
    (hζ : 2 * p * ζ < ε) (h₀ : s₀ < b + π - p * ξ - p * ζ)
    (h₁ : b + π - p * ξ - p * ζ + ε * q ≤ s₀ + 2 * π) (h : θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4))
    (j : ℤ) : stepLevel q n m ε b ξ e κ p j θ ≠ s₀ := by
  have hv := stepLevel_sub_slot_middle (n := n) (m := m) (ε := ε) (b := b) (ξ := ξ) (κ := κ)
    (p := p) (j := j - (q + p)) hq he
  rw [sub_add_cancel, stepLevel_middle ⟨le_rfl, by norm_num⟩] at hv
  rw [stepLevel_middle h]
  exact ne_radius_of_sub_slot hq hε h₀ h₁ ⟨hv.1, by linarith [hv.2]⟩

/-- In the middle a strand of a twisted curve misses the radius. -/
theorem twistLevel_middle_ne_radius (hq : 0 < q) (hε : 0 < ε) (h₀ : s₀ < b + π)
    (h₁ : b + π + ε * q ≤ s₀ + 2 * π) (h : θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) (j : ℤ) :
    twistLevel q n m a ε b j θ ≠ s₀ := by
  have hv := twistLevel_sub_slot_middle (n := n) (m := m) (a := a) (ε := ε) (b₁ := b)
    (j := j - (q + (a * q : ℕ))) hq
  rw [sub_add_cancel, twistLevel_middle ⟨le_rfl, by norm_num⟩] at hv
  rw [twistLevel_middle h]
  exact ne_radius_of_sub_slot hq hε h₀ h₁ (i := j - (q + (a * q : ℕ)))
    ⟨hv.symm.le, by rw [hv]; linarith⟩

/-- A twisted curve descends strictly in the left half of its descent. -/
theorem deriv_twistLevel_neg (ha : a < m) (hθ : θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4))) (j : ℤ) :
    deriv (twistLevel q n m a ε b j) θ < 0 := by
  have hev : twistLevel q n m a ε b j =ᶠ[nhds θ]
      fun u => b + slotLevel q ε j - twistDescent m a u := by
    filter_upwards [Iio_mem_nhds (show θ < 5 / 8 by linarith [hθ.2])] with u hu
    rw [twistLevel, turnLevel_of_le (mem_Iio.1 hu).le]
  rw [hev.deriv_eq, deriv_const_sub]
  exact neg_neg_of_pos (deriv_twistDescent_pos ha (Or.inl hθ))

/-- **The segment from `w` to `z`** meets the four families only in the meridian, at height
zero. -/
theorem IsStepSystem.radius_notMem {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {Ln : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube Ln} {φT : Fin t → E3 → Y} {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)}
    {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {N : ℤ} {b' η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ}
    {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
    (hlev : ∀ i, F.s₀ ∉ F.level F.μ i)
    (h' : ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ j, L' j θ ≠ F.s₀)
    (h : ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ j, L j θ ≠ F.s₀) :
    ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      F.band F.μ (F.s₀, θ) ∉ circleSet (stepFamilies F v' v γ' γ i) := by
  intro θ hθ i hi
  have hθ' : |θ| ≤ 3 / 4 := (abs_le.2 hθ).trans (by norm_num)
  rcases ne_or_eq θ 0 with h0 | h0
  · exact D.band_notMem_families hθ' h0 hlev (fun j e => h' θ hθ j e.symm)
      (fun j e => h θ hθ j e.symm) i
  fin_cases i
  · intro hm
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact hlev k (((F.isRadial F.μ).mem_iff k (F.s₀, θ) (hθ'.trans_lt (by norm_num))).1 hk)
  · exact D.upper.band_notMem_wave D.waves.small' hθ' fun j e => h' θ hθ j e.symm
  · exact D.lower.band_notMem_wave D.waves.small hθ' fun j e => h θ hθ j e.symm
  · exact absurd rfl (hi.resolve_left fun hne => hne h0)

namespace SurgeryGeometry

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  (G : SurgeryGeometry T q n) {P : ℕ} {c : ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → G.S} {r : ℤ}
  (hc : c < 0) (hξ : 0 < ξ) (hξP : 16 * ((P + 1) * ξ) ≤ G.ε)
  (hcξ : 8 * ((P + 1) * ξ) ≤ G.ε / 2 + c) (hm : |n| < q * m) (hPm : P + q ≤ q * m)
  (he : ∀ i, |e i| ≤ 2 * ξ) (hκ : ∀ i, κ i ∈ Icc 0 (4 * ξ))

/-- The lower circles miss the radius of the longitude. -/
theorem radius_notMem_level (i : Fin (G.t + 1)) : G.F.s₀ ∉ G.F.level G.F.μ i :=
  G.free i _ ⟨le_rfl, by linarith [Real.pi_pos]⟩

include hc hξ hξP hcξ hm

/-- The numbers of a step of a chain. -/
private theorem step_bounds (hp : p ≤ P) :
    0 ≤ p * ξ ∧ p * ξ ≤ P * ξ ∧ 2 * p * (2 * ξ) < G.ε ∧
      G.F.s₀ < G.b + c - 4 * (p * ξ) - 4 * ξ ∧ G.b + c + G.ε * q < G.F.s₀ + G.η ∧
      G.b + c + G.ε * q < G.F.s₀ + π ∧ G.ε < π := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := G.bounds m hm
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast G.q_pos
  have hpP : p * ξ ≤ P * ξ := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hξ.le
  have hp0 : 0 ≤ p * ξ := mul_nonneg (Nat.cast_nonneg p) hξ.le
  refine ⟨hp0, hpP, by nlinarith [G.width_pos], by nlinarith [G.width_pos],
    by linarith [G.gap.pos], by linarith, ?_⟩
  nlinarith [G.width_pos]

include he

/-- A step of a chain misses the radius in the middle. -/
theorem step_ne_radius (hp : p ≤ P) :
    ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ j,
      stepLevel q n m G.ε (G.b + c) ξ e κ p j θ ≠ G.F.s₀ := by
  obtain ⟨h0, -, h2, h3, -, h5, -⟩ := G.step_bounds hc hξ hξP hcξ hm hp
  exact fun θ hθ j => stepLevel_middle_ne_radius G.q_pos G.width_pos he h2
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ j

include hκ hPm

omit hPm hκ in
/-- The radius is missed by two steps. -/
private theorem step_segment (hp : p < P) {d : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
    (D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
      (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
      (stepLevel q n m G.ε (G.b + c) ξ e κ (p + 1)) (stepLevel q n m G.ε (G.b + c) ξ e κ p)
      v' v γ' γ d r l₁ h₁ l₂ h₂) :
    ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      G.F.band G.F.μ (G.F.s₀, θ) ∉ circleSet (stepFamilies G.F v' v γ' γ i) :=
  D.radius_notMem G.radius_notMem_level (G.step_ne_radius hc hξ hξP hcξ hm he hp)
    (G.step_ne_radius hc hξ hξP hcξ hm he hp.le)

/-- **A seam step**: the segment from `w` to `z`, and admissibility at `w`. -/
theorem seam_step (hp : p < P) {l₂ h₂ : ℝ}
    (D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
      (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
      (stepLevel q n m G.ε (G.b + c) ξ e κ (p + 1)) (stepLevel q n m G.ε (G.b + c) ξ e κ p)
      v' v γ' γ 1 r (-(1 / 2)) (-(1 / 4)) l₂ h₂) :
    (∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      G.F.band G.F.μ (G.F.s₀, θ) ∉ circleSet (stepFamilies G.F v' v γ' γ i)) ∧
    ∀ hw : ∀ i, G.F.wPoint ∉ circleSet (stepFamilies G.F v' v γ' γ i),
      (D.quadruple G.F.wPoint hw).IsAdmissible := by
  refine ⟨G.step_segment hc hξ hξP hcξ hm he hp D, fun hw => ?_⟩
  obtain ⟨hεq, -⟩ := G.bounds m hm
  obtain ⟨h0, hpP, h2, h3, h4, h5, h6⟩ := G.step_bounds hc hξ hξP hcξ hm (Nat.succ_le_of_lt hp)
  push_cast at h0 hpP h2 h3
  have hpm : p + 1 + q ≤ q * m := le_trans (Nat.add_le_add_right hp q) hPm
  have hp0 : (0 : ℝ) ≤ p * ξ := mul_nonneg (Nat.cast_nonneg p) hξ.le
  exact D.isAdmissible_seam G.picture G.gap
    (fun θ hθ => isStepRow_steps_left G.width_pos hξ.le hκ (by linarith) (by linarith)
      (by linarith) (by linarith [Real.pi_pos]) hθ.2)
    (Or.inr rfl) rfl rfl (Nat.le_add_right q p)
    (by linarith [mul_nonneg G.width_pos.le (Nat.cast_nonneg (α := ℝ) q)])
    (B' := G.b + c + π - (p + 1) * ξ - (p + 1) * (2 * ξ)) (by linarith)
    (isStepRow_steps_middle G.width_pos hξ.le G.q_pos he (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith [Real.pi_pos]))
    (fun j θ hθ => deriv_stepLevel_neg G.q_pos G.width_pos hεq he (by push_cast; linarith) hpm
      (Or.inl hθ))
    (fun j θ hθ => deriv_stepLevel_neg G.q_pos G.width_pos hεq he (by linarith) (by omega)
      (Or.inl hθ))
    G.free G.quadrant hw

omit hPm in
/-- **A bridge step**: the segment from `w` to `z`, and admissibility at the far point. -/
theorem bridge_step (hp : p < P) {l₂ h₂ : ℝ}
    (D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
      (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
      (stepLevel q n m G.ε (G.b + c) ξ e κ (p + 1)) (stepLevel q n m G.ε (G.b + c) ξ e κ p)
      v' v γ' γ 0 r (-(11 / 16)) (-(5 / 8)) l₂ h₂) :
    (∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      G.F.band G.F.μ (G.F.s₀, θ) ∉ circleSet (stepFamilies G.F v' v γ' γ i)) ∧
    (D.quadruple G.p (D.far_notMem G.picture G.gap G.picture.base_mem)).IsAdmissible := by
  refine ⟨G.step_segment hc hξ hξP hcξ hm he hp D, ?_⟩
  obtain ⟨h0, hpP, h2, h3, h4, h5, h6⟩ := G.step_bounds hc hξ hξP hcξ hm (Nat.succ_le_of_lt hp)
  push_cast at h0 hpP h2 h3
  have hp0 : (0 : ℝ) ≤ p * ξ := mul_nonneg (Nat.cast_nonneg p) hξ.le
  exact D.isAdmissible_bridge G.picture G.gap
    (fun θ hθ => isStepRow_steps_left G.width_pos hξ.le hκ (by linarith) (by linarith)
      (by linarith) (by linarith [Real.pi_pos]) hθ.2)
    rfl (by norm_num) (by norm_num) (by norm_num)

omit hPm hκ in
/-- The radius is missed by a twisted curve and the last step. -/
private theorem last_segment (hp : p = a * q) (haP : a * q ≤ P) {b₁ : ℝ}
    (hb₀ : G.F.s₀ < b₁) (hb₁ : b₁ + G.ε * q ≤ G.F.s₀ + π) {d : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
    (D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
      b₁ (G.b + c - p * ξ) G.η
      (twistLevel q n m a G.ε b₁) (stepLevel q n m G.ε (G.b + c) ξ e κ p)
      v' v γ' γ d r l₁ h₁ l₂ h₂) :
    ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      G.F.band G.F.μ (G.F.s₀, θ) ∉ circleSet (stepFamilies G.F v' v γ' γ i) :=
  D.radius_notMem G.radius_notMem_level
    (fun θ hθ j => twistLevel_middle_ne_radius G.q_pos G.width_pos
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ j)
    (G.step_ne_radius hc hξ hξP hcξ hm he (hp ▸ haP))

/-- **The last seam step**: the segment from `w` to `z`, and admissibility at `w`. -/
theorem seam_last (haP : a * q ≤ P) {l₂ h₂ : ℝ}
    (D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
      (G.b + (c - (a * q : ℕ) * ξ - ξ)) (G.b + c - (a * q : ℕ) * ξ) G.η
      (twistLevel q n m a G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ)))
      (stepLevel q n m G.ε (G.b + c) ξ e κ (a * q))
      v' v γ' γ 0 r (-(1 / 2)) (-(1 / 4)) l₂ h₂) :
    (∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      G.F.band G.F.μ (G.F.s₀, θ) ∉ circleSet (stepFamilies G.F v' v γ' γ i)) ∧
    ∀ hw : ∀ i, G.F.wPoint ∉ circleSet (stepFamilies G.F v' v γ' γ i),
      (D.quadruple G.F.wPoint hw).IsAdmissible := by
  obtain ⟨hεq, -⟩ := G.bounds m hm
  obtain ⟨h0, hpP, h2, h3, h4, h5, h6⟩ := G.step_bounds hc hξ hξP hcξ hm haP
  have ham : a < m := by nlinarith [G.q_pos]
  refine ⟨G.last_segment hc hξ hξP hcξ hm he rfl haP (by linarith) (by linarith) D, fun hw => ?_⟩
  exact D.isAdmissible_seam G.picture G.gap
    (fun θ hθ => isStepRow_last_left G.width_pos hκ
      (B := G.b + (c - (a * q : ℕ) * ξ - ξ)) ⟨le_rfl, by linarith [G.width_pos]⟩ (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith [Real.pi_pos]) hθ.2)
    (Or.inl rfl) rfl rfl (Nat.le_add_right q (a * q))
    (by linarith [mul_nonneg G.width_pos.le (Nat.cast_nonneg (α := ℝ) q)])
    (B' := G.b + c + π - 3 * ((a * q : ℕ) * ξ) - ξ) (by linarith)
    (isStepRow_last_middle G.width_pos G.q_pos he rfl ⟨by linarith, by linarith⟩ (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith [Real.pi_pos]))
    (fun j θ hθ => deriv_twistLevel_neg ham hθ j)
    (fun j θ hθ => deriv_stepLevel_neg G.q_pos G.width_pos hεq he (by linarith) (by omega)
      (Or.inl hθ))
    G.free G.quadrant hw

omit hκ hPm in
/-- **At `w` two steps keep the radius out of the gaps** of their strands. -/
theorem seam_gap (hp : p < P) (i k : ℤ) :
    G.F.s₀ + k * (2 * π) ∉ uIcc (stepLevel q n m G.ε (G.b + c) ξ e κ (p + 1) (i + 1) (-(1 / 4)))
      (stepLevel q n m G.ε (G.b + c) ξ e κ p i (-(1 / 4))) := by
  obtain ⟨h0, hpP, h2, h3, h4, h5, h6⟩ := G.step_bounds hc hξ hξP hcξ hm (Nat.succ_le_of_lt hp)
  push_cast at h0 hpP h2 h3
  have hp0 : (0 : ℝ) ≤ p * ξ := mul_nonneg (Nat.cast_nonneg p) hξ.le
  exact (isStepRow_steps_middle (s₀ := G.F.s₀) (η := G.η) G.width_pos hξ.le G.q_pos he
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith [Real.pi_pos])).radius_notMem_gap rfl G.q_pos (by linarith [Real.pi_pos])
      (by linarith) i k

omit hκ hPm in
/-- **So do the last step and the twisted curve.** -/
theorem seam_last_gap (haP : a * q ≤ P) (i k : ℤ) :
    G.F.s₀ + k * (2 * π) ∉ uIcc
      (twistLevel q n m a G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ)) (i + 0) (-(1 / 4)))
      (stepLevel q n m G.ε (G.b + c) ξ e κ (a * q) i (-(1 / 4))) := by
  obtain ⟨h0, hpP, h2, h3, h4, h5, h6⟩ := G.step_bounds hc hξ hξP hcξ hm haP
  exact (isStepRow_last_middle (s₀ := G.F.s₀) (η := G.η) G.width_pos G.q_pos he rfl
    (B := G.b + c + π - 3 * ((a * q : ℕ) * ξ) - ξ) ⟨by linarith, by linarith⟩ (by linarith)
    (by linarith) (by linarith) (by linarith)
    (by linarith [Real.pi_pos])).radius_notMem_gap rfl G.q_pos (by linarith [Real.pi_pos])
      (by linarith) i k

omit hPm in
/-- **The last bridge step**: the segment from `w` to `z`, and admissibility at the far point. -/
theorem bridge_last (hc' : c + 2 * ((a * q : ℕ) * ξ) < 0) (haP : a * q ≤ P) {l₂ h₂ : ℝ}
    (D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
      (G.b + (c + 2 * ((a * q : ℕ) * ξ))) (G.b + c - (a * q : ℕ) * ξ) G.η
      (twistLevel q n m a G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ))))
      (stepLevel q n m G.ε (G.b + c) ξ e κ (a * q))
      v' v γ' γ 0 r (-(11 / 16)) (-(5 / 8)) l₂ h₂) :
    (∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      G.F.band G.F.μ (G.F.s₀, θ) ∉ circleSet (stepFamilies G.F v' v γ' γ i)) ∧
    (D.quadruple G.p (D.far_notMem G.picture G.gap G.picture.base_mem)).IsAdmissible := by
  obtain ⟨-, -, -, hbη, -, hbπ⟩ := G.bounds m hm
  obtain ⟨h0, hpP, h2, h3, h4, h5, h6⟩ := G.step_bounds hc hξ hξP hcξ hm haP
  refine ⟨G.last_segment hc hξ hξP hcξ hm he rfl haP (by linarith) (by linarith) D, ?_⟩
  exact D.isAdmissible_bridge G.picture G.gap
    (fun θ hθ => isStepRow_last_left G.width_pos hκ (B := G.b + c - (a * q : ℕ) * ξ)
      ⟨by linarith, by linarith [G.width_pos]⟩ le_rfl (by linarith) (by linarith) (by linarith)
      (by linarith [Real.pi_pos]) hθ.2)
    rfl (by norm_num) (by norm_num) (by norm_num)

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
