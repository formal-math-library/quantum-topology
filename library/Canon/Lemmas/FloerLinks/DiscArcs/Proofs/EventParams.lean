/-
Parameters of a moving link near the place of an event, as places on the arcs over a disc.
-/
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.EventLinks

/-!
# Parameters near the place of an event

The double points of the arcs of a moving link at a time are the meetings of parameters on the arcs,
the parameters read with period `2π`.  Near an immersed point a branch stays embedded.

## Main results

* `FloerLinks.DiscArcs.mem_arcDoubles_linkAt`: the double points of the arcs at a time.
* `FloerLinks.DiscArcs.exists_eventually_injOn_plane`: a branch is embedded near such a point.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace FloerLinks.DiscArcs

variable {F : Canon.CurveFamily} {s τ : ℝ}

/-- A double point of the arcs at a time is a meeting of two parameters on them, the higher
first. -/
theorem mem_arcDoubles_linkAt {a : ℕ} {I : Fin a → Fin F.numComponents} {lo hi : Fin a → ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {y : (Fin a × ℝ) × Fin a × ℝ} {t t' : ℝ}
    (ht : y.1.2 = 2 * Real.pi * t) (ht' : y.2.2 = 2 * Real.pi * t') :
    y ∈ arcDoubles (linkAt F hτ) I lo hi ↔
      2 * Real.pi * t ∈ Icc (lo y.1.1) (hi y.1.1) ∧
        2 * Real.pi * t' ∈ Icc (lo y.2.1) (hi y.2.1) ∧
        F.plane (I y.1.1) (τ, t) = F.plane (I y.2.1) (τ, t') ∧
        F.height (I y.2.1) (τ, t') < F.height (I y.1.1) (τ, t) := by
  simp only [arcDoubles, mem_ofPred_eq, ht, ht', planeProj_linkAt, linkAt_apply_two]

/-- A parameter has a place: the arcs are read with period `2π`. -/
theorem exists_eq_two_pi_mul (θ : ℝ) : ∃ t, θ = 2 * Real.pi * t :=
  ⟨θ / (2 * Real.pi), (mul_div_cancel₀ θ Real.two_pi_pos.ne').symm⟩

/-- A parameter on an arc with ends in two margins is near the middle, and one nearer than the
margins is inside. -/
theorem near_of_mem_arc {lo hi p ρ ε : ℝ}
    (h : 2 * Real.pi * (p - ρ) < lo ∧ lo < 2 * Real.pi * (p - ε) ∧
      2 * Real.pi * (p + ε) < hi ∧ hi < 2 * Real.pi * (p + ρ)) :
    ε < ρ ∧ (∀ t, 2 * Real.pi * t ∈ Icc lo hi → t ∈ Icc (p - ρ) (p + ρ)) ∧
      ∀ t ∈ Icc (p - ε) (p + ε), 2 * Real.pi * t ∈ Icc lo hi := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hπ := Real.two_pi_pos
  refine ⟨by nlinarith, fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
  · exact (lt_of_mul_lt_mul_left (h₁.trans_le ht.1) hπ.le).le
  · exact (lt_of_mul_lt_mul_left (ht.2.trans_lt h₄) hπ.le).le
  · exact h₂.le.trans (mul_le_mul_of_nonneg_left ht.1 hπ.le)
  · exact (mul_le_mul_of_nonneg_left ht.2 hπ.le).trans h₃.le

/-- Parameters of one component over one point at one height, less than a turn apart, are one. -/
theorem eq_of_plane_eq_of_height_eq (hτ : τ ∈ Icc (0 : ℝ) 1) {i : Fin F.numComponents} {t t' : ℝ}
    (hd : |t' - t| < 1) (hp : F.plane i (τ, t) = F.plane i (τ, t'))
    (hz : F.height i (τ, t) = F.height i (τ, t')) : t = t' := by
  obtain ⟨-, k, rfl⟩ := F.injective τ hτ i i t t' hp hz
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast (by simpa using hd : |(k : ℝ)| < 1))
  simp

/-- Near an immersed point the branch at times near is embedded. -/
theorem exists_eventually_injOn_plane {i : Fin F.numComponents} {p : ℝ}
    (h : Canon.partialParam (F.plane i) (s, p) ≠ 0) :
    ∃ ρ > 0, ∀ᶠ τ in 𝓝 s, InjOn (fun t => F.plane i (τ, t)) (Icc (p - ρ) (p + ρ)) := by
  set v := Canon.partialParam (F.plane i) (s, p)
  set φ : ℝ × ℝ → ℝ := fun z =>
    v.1 * (Canon.partialParam (F.plane i) z).1 + v.2 * (Canon.partialParam (F.plane i) z).2 with hφ
  have hc : Continuous φ := by
    have := (Canon.contDiff_partialParam (F.contDiff_plane i)).continuous
    fun_prop
  have h0 : 0 < φ (s, p) :=
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).lt_of_ne fun e => h <| by
      obtain ⟨e₁, e₂⟩ :=
        (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 e.symm
      exact Prod.ext (mul_self_eq_zero.1 e₁) (mul_self_eq_zero.1 e₂)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (lt_mem_nhds h0))
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [Metric.ball_mem_nhds s hδ] with τ hτ
  have hd : ∀ t, HasDerivAt
      (fun t => v.1 * (F.plane i (τ, t)).1 + v.2 * (F.plane i (τ, t)).2) (φ (τ, t)) t := fun t =>
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (F.hasDerivAt_plane i τ t)).const_mul v.1).add
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (F.hasDerivAt_plane i τ t)).const_mul v.2)
  have hm : StrictMonoOn (fun t => v.1 * (F.plane i (τ, t)).1 + v.2 * (F.plane i (τ, t)).2)
      (Icc (p - δ / 2) (p + δ / 2)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => hball (by
        have := interior_subset ht
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq t p, abs_lt]
        exact ⟨hτ, by constructor <;> linarith [this.1, this.2]⟩)
  intro t ht t' ht' e
  exact hm.injOn ht ht' (by simp only at e ⊢; rw [e])

end FloerLinks.DiscArcs

end
