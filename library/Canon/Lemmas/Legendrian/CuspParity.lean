/-
The number of cusps of a generic front is even.
-/
import Canon.Knot.Legendrian
import Canon.Lemmas.Khovanov.FrontBound.OfPlane
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The number of cusps of a generic front is even

A periodic function with simple zeros changes sign at each of them, so it has an even number of
them in a period; the cusps of a front are such zeros of the horizontal velocity.

## Main results

* `Diagram.even_ncard_zeros_of_periodic`: simple zeros of a periodic function in one period.
* `Knot.Link.even_frontCuspCount`: a front with semicubical cusps has an even number of cusps.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

/-- A periodic function with simple zeros has finitely many, and an even number of, zeros in a
period. -/
theorem even_ncard_zeros_of_periodic {g g' : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic g T) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hsimple : ∀ t, g t = 0 → g' t ≠ 0) :
    {τ | τ ∈ Ico 0 T ∧ g τ = 0}.Finite ∧ Even {τ | τ ∈ Ico 0 T ∧ g τ = 0}.ncard := by
  refine ⟨(finite_zeros_Icc hg hsimple 0 T).subset fun τ h => ⟨Ico_subset_Icc_self h.1, h.2⟩, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, g a ≠ 0 := by
    by_contra! h
    have hz : g = fun _ => 0 := funext h
    exact hsimple 0 (h 0) ((hg 0).unique (hz ▸ hasDerivAt_const 0 (0 : ℝ)))
  have hfin : {τ | τ ∈ Ioo a (a + T) ∧ g τ = 0}.Finite :=
    (finite_zeros_Icc hg hsimple a (a + T)).subset fun τ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have hodd := (odd_ncard_zeros_iff hg hsimple (lt_add_of_pos_right a hT) ha
    (by rwa [hper a]) hfin).not.2 (by rw [hper a]; exact (mul_self_nonneg _).not_gt)
  rw [Nat.not_odd_iff_even] at hodd
  have hmod : ∀ (b τ : ℝ), g (toIcoMod hT b τ) = g τ := fun b τ => by
    rw [← self_sub_toIcoDiv_zsmul hT b τ]
    exact hper.sub_zsmul_eq _
  convert hodd using 1
  refine ncard_congr (fun τ _ => toIcoMod hT a τ) (fun τ hτ => ?_) (fun σ τ hσ hτ h => ?_)
    fun τ hτ => ⟨toIcoMod hT 0 τ, ⟨?_, (hmod 0 τ).trans hτ.2⟩, ?_⟩
  · have h0 := (hmod a τ).trans hτ.2
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico hT a τ
    exact ⟨⟨h1.lt_of_ne fun e => ha (by rw [e, h0]), h2⟩, h0⟩
  · have := congrArg (toIcoMod hT 0) h
    rwa [toIcoMod_toIcoMod, toIcoMod_toIcoMod, (toIcoMod_eq_self hT).2 (by simpa using hσ.1),
      (toIcoMod_eq_self hT).2 (by simpa using hτ.1)] at this
  · simpa using toIcoMod_mem_Ico hT 0 τ
  · rw [toIcoMod_toIcoMod]
    exact (toIcoMod_eq_self hT).2 (Ioo_subset_Ico_self hτ.1)

end Diagram

namespace Knot.Link

/-- A front whose cusps are semicubical has an even number of them. -/
theorem even_frontCuspCount {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hcusp : ∀ i t, deriv (L i) t 0 = 0 → deriv (fun u => deriv (L i) u 0) t ≠ 0) :
    Even (frontCuspCount L) := by
  have h : ∀ i, {t | (i, t) ∈ {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * Real.pi) ∧
      deriv (L p.1) p.2 0 = 0}}.Finite ∧ Even {t | (i, t) ∈ {p : Fin n × ℝ |
        p.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L p.1) p.2 0 = 0}}.ncard := fun i => by
    refine Diagram.even_ncard_zeros_of_periodic Real.two_pi_pos ?_
      (fun t => (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_infty_iff_deriv.1 (L.contDiff i)).2).differentiable (by simp) t).hasDerivAt)
      (hcusp i)
    intro t
    show deriv (L i) (t + 2 * Real.pi) 0 = deriv (L i) t 0
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 3) => deriv f t 0) (funext (L.periodic i))
  have := fun i => (h i).1.to_subtype
  rw [frontCuspCount, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.setProdEquivSigma _),
    Nat.card_sigma]
  refine Finset.even_sum _ fun i _ => ?_
  rw [Nat.card_coe_set_eq]
  exact (h i).2

end Knot.Link
