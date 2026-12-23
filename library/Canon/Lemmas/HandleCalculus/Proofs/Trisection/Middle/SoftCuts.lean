/-
The smooth maximum of two cuts.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Weights
import Canon.Lemmas.HandleCalculus.Corner.FunctionTube
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# The smooth maximum of two cuts

For a small scale the smooth maximum of two cuts of a field, and likewise their smooth minimum, is
a cut with the zeros on the sides of the maximum, respectively of the minimum.

## Main results

* `HandleCalculus.Trisect.eventually_isFlowCut_softMax`: both at once, with a sign.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- Near its level the rate of a cut is positive. -/
theorem exists_rate_pos_of_abs_lt
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {u : M → ℝ} (hu : IsFlowCut X u) :
    ∃ d, 0 < d ∧ ∀ x, |u x| < d → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x) := by
  set Z := {x | differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x) ≤ 0}
  rcases Z.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x _ => not_le.1 fun h => he.subset h⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (isClosed_le (continuous_differential_apply hX hu.contMDiff) continuous_const).isCompact
      |>.exists_isMinOn hne hu.contMDiff.continuous.abs.continuousOn
  exact ⟨|u x₀|, abs_pos.2 fun e => (hu.pos x₀ e).not_ge hx₀,
    fun x hx => not_le.1 fun h => (hmin h : |u x₀| ≤ |u x|).not_gt hx⟩

/-- **The smooth maximum of two cuts**, or with `σ = -1` their smooth minimum, is a cut for a
small scale, with the zeros below it which are below both cuts, respectively below one of them. -/
theorem eventually_isFlowCut_softMax (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {u v : M → ℝ} (hu : IsFlowCut X u) (hv : IsFlowCut X v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsFlowCut X (fun x => σ * softMax ε (σ * u x) (σ * v x)) ∧
      ∀ p, X p = 0 → (softMax ε (σ * u p) (σ * v p) < 0 ↔ σ * u p < 0 ∧ σ * v p < 0) := by
  obtain ⟨d₁, hd₁, h₁⟩ := exists_rate_pos_of_abs_lt hX hu
  obtain ⟨d₂, hd₂, h₂⟩ := exists_rate_pos_of_abs_lt hX hv
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have habs : ∀ r : ℝ, |σ * r| = |r| := fun r => by rcases hσ with rfl | rfl <;> simp
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < min d₁ d₂ / 5 by positivity)]
    with ε (hε : 0 < ε) hεd
  have h5 : 5 * ε < min d₁ d₂ := by linarith [hεd.2]
  have hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => σ * softMax ε (σ * u x) (σ * v x) :=
    contMDiff_const.mul ((contDiff_softMax ε).contMDiff.comp
      ((contMDiff_const.mul hu.contMDiff).prodMk_space (contMDiff_const.mul hv.contMDiff)))
  refine ⟨⟨hF, fun x hx => ?_⟩, fun p hp => ?_⟩
  · have hd : ∀ {w : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w → HasDerivAt (fun t => σ * w (φ t x))
        (σ * differential (𝓡 n) 𝓘(ℝ, ℝ) w x (X x)) 0 := fun hw => by
      have := (hφ.hasDerivAt_comp (hw.mdifferentiable (by simp)) x 0).const_mul σ
      rwa [hφ.map_zero] at this
    obtain ⟨p, hp, hp0, hp1, hd'⟩ :=
        exists_hasDerivAt_softMax hε (hd hu.contMDiff) (hd hv.contMDiff)
    simp only [hφ.map_zero] at hp0 hp1
    rw [hφ.differential_eq_of_hasDerivAt hF (hd'.const_mul σ)]
    have h0 : softMax ε (σ * u x) (σ * v x) = 0 := by
      rcases hσ with rfl | rfl <;> simpa using hx
    have hle := (max_le_softMax hε (σ * u x) (σ * v x)).trans_eq h0
    have hge := h0.symm.trans_le (softMax_le hε (σ * u x) (σ * v x))
    have hu' : σ * u x ≤ 0 := (le_max_left _ _).trans hle
    have hv' : σ * v x ≤ 0 := (le_max_right _ _).trans hle
    have hm : -(3 * ε) ≤ σ * u x ∨ -(3 * ε) ≤ σ * v x := le_max_iff.1 (by linarith)
    refine (convexComb_pos hp (a := differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x))
      (b := differential (𝓡 n) 𝓘(ℝ, ℝ) v x (X x)) (fun hne => h₁ x ?_) fun hne => h₂ x ?_).trans_eq
      (by linear_combination -(p * differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x) +
        (1 - p) * differential (𝓡 n) 𝓘(ℝ, ℝ) v x (X x)) * hσσ)
    · have : ¬σ * u x + 2 * ε ≤ σ * v x := fun hc => hne (hp0 hc)
      rw [← habs, abs_of_nonpos hu']
      rcases hm with hm | hm <;> linarith [min_le_left d₁ d₂]
    · have : ¬σ * v x + 2 * ε ≤ σ * u x := fun hc => hne (hp1 hc)
      rw [← habs, abs_of_nonpos hv']
      rcases hm with hm | hm <;> linarith [min_le_right d₁ d₂]
  · have hbig : d₁ ≤ |u p| ∧ d₂ ≤ |v p| := by
      constructor <;> refine not_lt.1 fun hlt => ?_
      · have := h₁ p hlt; simp [hp] at this
      · have := h₂ p hlt; simp [hp] at this
    rw [← habs (u p), ← habs (v p)] at hbig
    refine ⟨fun h => ?_, fun ⟨hu', hv'⟩ => ?_⟩
    · have := max_le_softMax hε (σ * u p) (σ * v p)
      exact ⟨by linarith [le_max_left (σ * u p) (σ * v p)],
        by linarith [le_max_right (σ * u p) (σ * v p)]⟩
    · rw [abs_of_neg hu', abs_of_neg hv'] at hbig
      have := softMax_le hε (σ * u p) (σ * v p)
      have : max (σ * u p) (σ * v p) ≤ -min d₁ d₂ :=
        max_le (by linarith [min_le_left d₁ d₂]) (by linarith [min_le_right d₁ d₂])
      linarith

end HandleCalculus.Trisect

end
