/-
Paths which run through a square on diagonals.
-/
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Diagonal paths

Let `B` be a continuous function of two times, which may be infinite.  If both times run with the
same speed, it becomes a path.  Two such paths are near each other where one of the times is late
for one of them and infinite for the other.

## Main definition

* `FurtherProofs.InstantonKnot.diagonal B p q`: the path of the values `B (t + p, t + q)`.

## Main results

* `FurtherProofs.InstantonKnot.continuous_diagonal`: the path depends continuously on `p` and `q`.
* `FurtherProofs.InstantonKnot.exists_forall_norm_sub_le`: values at early and late times.
-/

open scoped Topology BoundedContinuousFunction
open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem continuous_coe_add (p : EReal) : Continuous fun t : ℝ => (t : EReal) + p :=
  continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := fun a : EReal × EReal => a.1 + a.2)
    (f := fun t : ℝ => ((t : EReal), p))
    (EReal.continuousAt_add (.inl (EReal.coe_ne_top t)) (.inl (EReal.coe_ne_bot t)))
    (continuous_coe_real_ereal.prodMk continuous_const).continuousAt

theorem tendsto_coe_add_atTop {p : EReal} (hp : p ≠ ⊥) :
    Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 ⊤) := by
  have h1 := (EReal.continuousAt_add (p := (⊤, p)) (.inr hp) (.inl (by simp))).tendsto.comp
    (EReal.tendsto_coe_atTop.prodMk_nhds tendsto_const_nhds)
  simpa [EReal.top_add_of_ne_bot hp] using! h1

theorem tendsto_coe_add_atBot {p : EReal} (hp : p ≠ ⊤) :
    Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 ⊥) := by
  have h1 := (EReal.continuousAt_add (p := (⊥, p)) (.inl (by simp)) (.inr hp)).tendsto.comp
    (EReal.tendsto_coe_atBot.prodMk_nhds tendsto_const_nhds)
  simpa using! h1

variable {X : Type*} [NormedAddCommGroup X] (B : C(EReal × EReal, X))

/-- The path of the values `B (t + p, t + q)`. -/
def diagonal (p q : EReal) : ℝ →ᵇ X :=
  (BoundedContinuousFunction.mkOfCompact B).compContinuous
    ⟨fun t => (t + p, t + q), (continuous_coe_add p).prodMk (continuous_coe_add q)⟩

theorem diagonal_apply (p q : EReal) (t : ℝ) : diagonal B p q t = B (t + p, t + q) := rfl

/-- **Diagonal paths** depend continuously on their beginnings. -/
theorem continuous_diagonal : Continuous fun z : ℝ × ℝ => diagonal B z.1 z.2 := by
  have h1 : Continuous fun z : ℝ × EReal => z.2 + z.1 := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := fun a : EReal × EReal => a.1 + a.2)
      (f := fun z : ℝ × EReal => (z.2, (z.1 : EReal)))
      (EReal.continuousAt_add (.inr (EReal.coe_ne_bot z.1)) (.inr (EReal.coe_ne_top z.1)))
      (continuous_snd.prodMk (continuous_coe_real_ereal.comp continuous_fst)).continuousAt
  let g : C((ℝ × ℝ) × EReal, EReal × EReal) := ⟨fun z => (z.2 + z.1.1, z.2 + z.1.2),
    (h1.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      (h1.comp (continuous_fst.snd.prodMk continuous_snd))⟩
  exact (BoundedContinuousFunction.continuous_compContinuous
    ⟨((↑) : ℝ → EReal), continuous_coe_real_ereal⟩).comp
      ((ContinuousMap.isometryEquivBoundedOfCompact EReal X).continuous.comp
        ((ContinuousMap.continuous_postcomp B).comp g.curry.continuous))

variable {B}

/-- **At early and late times** the values are near those at infinite times. -/
theorem exists_forall_norm_sub_le {ε : ℝ} (hε : 0 < ε) : ∃ m : ℝ, ∀ p q : EReal,
    (m < p → ‖B (⊤, q) - B (p, q)‖ ≤ ε) ∧ (p < -m → ‖B (⊥, q) - B (p, q)‖ ≤ ε) := by
  have h (p₀ : EReal) : ∀ᶠ p in 𝓝 p₀, ∀ q, ‖B (p₀, q) - B (p, q)‖ ≤ ε := by
    filter_upwards [Metric.tendsto_nhds.1 (B.curry.continuous.tendsto p₀) ε hε] with p hp q
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist q).trans hp.le
  obtain ⟨a, ha⟩ := EReal.mem_nhds_top_iff.1 (h ⊤)
  obtain ⟨b, hb⟩ := EReal.mem_nhds_bot_iff.1 (h ⊥)
  refine ⟨max a (-b), fun p q => ⟨fun hp => ha ?_ q, fun hp => hb ?_ q⟩⟩
  · exact (EReal.coe_le_coe_iff.2 (le_max_left a (-b))).trans_lt hp
  · refine hp.trans_le ?_
    rw [← EReal.coe_neg]
    exact EReal.coe_le_coe_iff.2 (by linarith [le_max_right a (-b)])

/-- The path converges where both times do. -/
theorem tendsto_diagonal {ι : Type*} {l : Filter ι} {f : ι → ℝ} {p q p' q' : EReal}
    (hp : Tendsto (fun i => (f i : EReal) + p) l (𝓝 p'))
    (hq : Tendsto (fun i => (f i : EReal) + q) l (𝓝 q')) :
    Tendsto (fun i => diagonal B p q (f i)) l (𝓝 (B (p', q'))) :=
  (B.continuous.tendsto _).comp (hp.prodMk_nhds hq)

end FurtherProofs.InstantonKnot
