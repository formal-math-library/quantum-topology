/-
Lemmas only: combinations of a normal and exposed axes are not along a transversal gradient.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Basic

/-!
# The cone of a sampled surface

At a vertex of a sampled surface the normal of a rounding combines exposed axes, each signed like
the gradient of the sampled function up to a small error.  If two coordinates of this gradient
`g` are not zero and `m` is orthogonal to it with two coordinates not zero, then no combination of
such axes with a non-negative multiple of `g` is along `m` or zero, and this is stable.

## Main results

* `FloerLinks.Detection.eventually_cone_transverse`
-/

open Filter Topology Set

namespace FloerLinks.Detection

/-- The coordinates that a combination of signed axes and the normal leaves across `m`. -/
private def coneDefect (g m V : Fin 3 → ℝ) (b η : ℝ) : ℝ :=
  ∑ q, |(m ⬝ᵥ m) * (V q + b * g q) - ((V + b • g) ⬝ᵥ m) * m q| +
    ∑ q, max 0 (-η * |V q| - V q * g q)

/-- **The cone is transversal to `m`, stably.** -/
theorem eventually_cone_transverse {g₀ m₀ : Fin 3 → ℝ} (hg : ∀ p, ∃ q, q ≠ p ∧ g₀ q ≠ 0)
    (hm : ∀ p, ∃ q, q ≠ p ∧ m₀ q ≠ 0) (ho : g₀ ⬝ᵥ m₀ = 0) :
    ∀ᶠ x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ in 𝓝 (g₀, m₀, 0), ∀ V : Fin 3 → ℝ, ∀ b lam : ℝ,
      0 ≤ b → (∀ q, -x.2.2 * |V q| ≤ V q * x.1 q) → (∀ q, V q + b * x.1 q = lam * x.2.1 q) →
        V = 0 ∧ b = 0 ∧ lam = 0 := by
  classical
  set C : Set ((Fin 3 → ℝ) × ℝ) := {z | 0 ≤ z.2 ∧ ∑ q, |z.1 q| + z.2 = 1}
  have hC : IsCompact C := by
    refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := fun _ : Fin 3 => (-1 : ℝ))
      (b := fun _ => 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ fun z hz => ?_
    · exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · have h : ∀ q, |z.1 q| ≤ 1 := fun q => by
        have := Finset.single_le_sum (fun i _ => abs_nonneg (z.1 i)) (Finset.mem_univ q)
        linarith [hz.1, hz.2]
      refine ⟨⟨fun q => (abs_le.1 (h q)).1, fun q => (abs_le.1 (h q)).2⟩, hz.1, ?_⟩
      have := Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (z.1 i)
      linarith [hz.2]
  have hmm : 0 < m₀ ⬝ᵥ m₀ := by
    obtain ⟨q, -, hq⟩ := hm 0
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨q, Finset.mem_univ q,
      mul_self_pos.2 hq⟩
  have hpos : ∀ z ∈ C, 0 < coneDefect g₀ m₀ z.1 z.2 0 := fun z hz => by
    obtain ⟨V, b⟩ := z
    obtain ⟨hb, hone⟩ := hz
    refine lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => le_max_left _ _)) fun h0 => ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => le_max_left _ _)).1 h0.symm
    have hdir : ∀ q, (m₀ ⬝ᵥ m₀) * (V q + b * g₀ q) = ((V + b • g₀) ⬝ᵥ m₀) * m₀ q := fun q =>
      sub_eq_zero.1 (abs_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h1 q (Finset.mem_univ q)))
    have hsgn : ∀ q, 0 ≤ V q * g₀ q := fun q => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => le_max_left _ _).1 h2 q
        (Finset.mem_univ q)
      have := le_max_right (0 : ℝ) (-0 * |V q| - V q * g₀ q)
      simp only [neg_zero, zero_mul, zero_sub] at this ‹max (0 : ℝ) _ = 0›
      linarith
    -- along `g₀` nothing is left
    have hsum : ∑ q, (V q * g₀ q + b * (g₀ q * g₀ q)) = 0 := by
      have : (m₀ ⬝ᵥ m₀) * ∑ q, (V q * g₀ q + b * (g₀ q * g₀ q)) =
          ((V + b • g₀) ⬝ᵥ m₀) * (g₀ ⬝ᵥ m₀) := by
        rw [Finset.mul_sum, dotProduct.eq_1 g₀ m₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        linear_combination g₀ q * hdir q
      rw [ho, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hmm.ne'
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
      add_nonneg (hsgn q) (mul_nonneg hb (mul_self_nonneg _))).1 hsum
    have hb0 : b = 0 := by
      obtain ⟨q, -, hq⟩ := hg 0
      have := (add_eq_zero_iff_of_nonneg (hsgn q) (mul_nonneg hb (mul_self_nonneg _))).1
        (hterm q (Finset.mem_univ q))
      exact (mul_eq_zero.1 this.2).resolve_right (mul_self_ne_zero.2 hq)
    subst hb0
    have hVg : ∀ q, g₀ q ≠ 0 → V q = 0 := fun q hq => by
      have := hterm q (Finset.mem_univ q)
      simp only [zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hq
    have hV : ∀ q, V q = 0 := fun p => by
      by_contra hp
      obtain ⟨q, hqp, hq⟩ := hm p
      have hdp := hdir p
      have hdq := hdir q
      simp only [zero_mul, add_zero, zero_smul] at hdp hdq
      -- every other coordinate of `V` is zero
      have hq0 : V q = 0 := by
        by_contra hVq
        obtain ⟨r, hr, hgr⟩ := hg p
        obtain ⟨r', hr', hgr'⟩ := hg r
        have hpr' : r' ≠ p := fun h => hp (hVg p (h ▸ hgr'))
        have hqr : r ≠ q := fun h => hVq (hVg q (h ▸ hgr))
        have hqr' : r' ≠ q := fun h => hVq (hVg q (h ▸ hgr'))
        simp only [ne_eq, Fin.ext_iff] at hqp hr hr' hpr' hqr hqr'
        omega
      rw [hq0, mul_zero] at hdq
      have hl : V ⬝ᵥ m₀ = 0 := (mul_eq_zero.1 hdq.symm).resolve_right hq
      rw [hl, zero_mul] at hdp
      exact hp ((mul_eq_zero.1 hdp).resolve_left hmm.ne')
    simp [hV] at hone
  have hev : ∀ᶠ x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ in 𝓝 (g₀, m₀, 0),
      ∀ z ∈ C, 0 < coneDefect x.1 x.2.1 z.1 z.2 x.2.2 := by
    refine hC.eventually_forall_of_forall_eventually fun z hz => ?_
    have hc : Continuous fun w : ((Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) × ((Fin 3 → ℝ) × ℝ) =>
        coneDefect w.1.1 w.1.2.1 w.2.1 w.2.2 w.1.2.2 := by
      unfold coneDefect dotProduct
      fun_prop
    exact hc.continuousAt.eventually_const_lt (hpos z hz)
  have hmne : ∀ᶠ x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ in 𝓝 (g₀, m₀, 0), 0 < x.2.1 ⬝ᵥ x.2.1 := by
    have hc : Continuous fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ => x.2.1 ⬝ᵥ x.2.1 := by
      unfold dotProduct
      fun_prop
    exact hc.continuousAt.eventually_const_lt hmm
  filter_upwards [hev, hmne] with x hx hxm V b lam hb hs heq
  set s := ∑ q, |V q| + b with hsdef
  have hs0 : 0 ≤ s := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hb
  rcases hs0.eq_or_lt with h0 | hspos
  · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      hb).1 h0.symm
    have hV : V = 0 := funext fun q => abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h1 q (Finset.mem_univ q))
    refine ⟨hV, h2, ?_⟩
    by_contra hlam
    have hall : ∀ q, x.2.1 q = 0 := fun q => by
      have := heq q
      rw [hV, h2] at this
      simpa [hlam] using this
    simp [dotProduct, hall] at hxm
  · exfalso
    have h := hx (s⁻¹ • V, s⁻¹ * b) ⟨mul_nonneg (inv_nonneg.2 hs0) hb, by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum,
        abs_of_pos (inv_pos.2 hspos), ← mul_add]
      exact inv_mul_cancel₀ hspos.ne'⟩
    have hlam : (s⁻¹ • V + (s⁻¹ * b) • x.1) ⬝ᵥ x.2.1 = s⁻¹ * lam * (x.2.1 ⬝ᵥ x.2.1) := by
      simp only [dotProduct, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      linear_combination s⁻¹ * x.2.1 q * heq q
    have hz : coneDefect x.1 x.2.1 (s⁻¹ • V) (s⁻¹ * b) x.2.2 = 0 := by
      refine (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => le_max_left _ _)).2
        ⟨Finset.sum_eq_zero fun q _ => abs_eq_zero.2 ?_,
          Finset.sum_eq_zero fun q _ => max_eq_left ?_⟩
      · rw [hlam]
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination s⁻¹ * (x.2.1 ⬝ᵥ x.2.1) * heq q
      · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hspos)]
        have := mul_le_mul_of_nonneg_left (hs q) (inv_pos.2 hspos).le
        linarith
    linarith

end FloerLinks.Detection
