/-
The complement of a thin collar of a fibre of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.FibreComplement

/-!
# The complement of a collar

If the complement of a fibre of a map to the circle is connected, then so is the complement of a
thinner collar of it.

## Main results

* `FurtherProofs.PropertyP.IsCollar.isPreconnected_re_le`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E : N → ℂ}
  {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] {J : R × ℝ → N}
  {ρ r : ℝ}

/-- The real part of a map to the circle as a function of its argument. -/
theorem re_le_cos_iff {z : ℂ} (hz : ‖z‖ = 1) (hr : r ∈ Icc 0 Real.pi) :
    z.re ≤ Real.cos r ↔ r ≤ |arg z| := by
  have h1 : z.re = Real.cos |arg z| := by
    rw [Real.cos_abs, cos_arg (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)), hz, div_one]
  rw [h1]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨abs_nonneg _, abs_arg_le_pi z⟩ hr

/-- **The complement of a collar** is connected if the complement of the fibre is. -/
theorem IsCollar.isPreconnected_re_le [ConnectedSpace R] (hJ : IsCollar E J ρ)
    (hρ : ρ < Real.pi) (hE : Continuous E) (hE1 : ∀ x, ‖E x‖ = 1) (hr : r ∈ Ioo 0 ρ)
    (hc : IsPreconnected {x | E x ≠ 1}) : IsPreconnected {x | (E x).re ≤ Real.cos r} := by
  classical
  have hrπ : r ∈ Icc 0 Real.pi := ⟨hr.1.le, (hr.2.trans hρ).le⟩
  have hiff : ∀ x, (E x).re ≤ Real.cos r ↔ r ≤ |arg (E x)| := fun x => re_le_cos_iff (hE1 x) hrπ
  refine isPreconnected_of_forall_constant fun f hf => ?_
  -- the two ends of the side
  have hend : ∀ a, |a| = r → ∀ s s', f (J (s, a)) = f (J (s', a)) := fun a ha s s' => by
    have haρ : a ∈ Ioo (-ρ) ρ := abs_lt.1 (ha.trans_lt hr.2)
    have h1 : ∀ s, J (s, a) ∈ {x | (E x).re ≤ Real.cos r} := fun s => by
      rw [mem_ofPred_eq, hiff, hJ.arg_apply hρ.le s haρ, ha]
    refine (isPreconnected_univ (α := R)).constant (f := fun s => f (J (s, a))) ?_ trivial trivial
    exact hf.comp (hJ.contMDiff.continuous.comp (by fun_prop)).continuousOn fun s _ => h1 s
  obtain ⟨s₀⟩ := ‹ConnectedSpace R›.toNonempty
  have harg : ∀ x, |arg (E x)| ≤ r → ContinuousAt (fun y => arg (E y)) x := fun x hx =>
    (continuousAt_arg (mem_slitPlane_iff_arg.2 ⟨fun h => by
      rw [h, abs_of_pos Real.pi_pos] at hx
      linarith [hr.2], norm_ne_zero_iff.1 (by rw [hE1]; exact one_ne_zero)⟩)).comp hE.continuousAt
  let g : N → Bool := fun x => if (E x).re ≤ Real.cos r then f x
    else if 0 < arg (E x) then f (J (s₀, r)) else f (J (s₀, -r))
  have hout : ∀ y a, |a| = r → 0 < a * arg (E y) → ¬(E y).re ≤ Real.cos r → g y = f (J (s₀, a)) :=
    fun y a ha h1 h2 => by
      simp only [g, if_neg h2]
      rcases eq_or_eq_neg_of_abs_eq ha with rfl | rfl
      · rw [if_pos ((pos_iff_pos_of_mul_pos h1).1 hr.1)]
      · rw [if_neg (by nlinarith [hr.1])]
  have hg : ContinuousOn g {x | E x ≠ 1} := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    have hx0 : arg (E x) ≠ 0 := fun h1 => hx (by
      simpa [hE1 x, h1] using (norm_mul_exp_arg_mul_I (E x)).symm)
    rcases lt_trichotomy (E x).re (Real.cos r) with h1 | h1 | h1
    · have h2 : {x | (E x).re ≤ Real.cos r} ∈ 𝓝 x :=
        ((continuous_re.comp hE).continuousAt.eventually_lt_const h1).mono fun _ h => le_of_lt h
      exact (hf.continuousAt h2).congr (mem_of_superset h2 fun y hy => (if_pos hy).symm)
    · have h2 : |arg (E x)| = r := by
        refine le_antisymm (not_lt.1 fun h3 => ?_) ((hiff x).1 h1.le)
        have h4 := Real.strictAntiOn_cos hrπ ⟨abs_nonneg _, abs_arg_le_pi _⟩ h3
        rw [Real.cos_abs, cos_arg (norm_ne_zero_iff.1 (by rw [hE1]; exact one_ne_zero)), hE1,
          div_one, h1] at h4
        exact h4.false
      obtain ⟨s, hs⟩ := hJ.exists_eq x (h2.trans_lt hr.2)
      have h3 : f x = f (J (s₀, arg (E x))) := by
        conv_lhs => rw [← hs]
        exact hend _ h2 _ _
      have h4 : ∀ᶠ y in 𝓝 x, (E y).re ≤ Real.cos r → f y = f x := eventually_nhdsWithin_iff.1
        ((hf x h1.le).eventually (isOpen_discrete {f x} |>.mem_nhds rfl))
      have h5 : ∀ᶠ y in 𝓝 x, 0 < arg (E x) * arg (E y) :=
        ((harg x h2.le).const_mul _).eventually_const_lt (mul_self_pos.2 hx0)
      refine (continuousAt_const (y := f x)).congr ?_
      filter_upwards [h4, h5] with y h6 h7
      by_cases h8 : (E y).re ≤ Real.cos r
      · exact (h6 h8).symm.trans (if_pos h8).symm
      · rw [hout y _ h2 h7 h8, h3]
    · have h2 : |arg (E x)| < r := not_le.1 fun h2 => h1.not_ge ((hiff x).2 h2)
      have h5 : ∀ᶠ y in 𝓝 x, 0 < arg (E x) * arg (E y) :=
        ((harg x h2.le).const_mul _).eventually_const_lt (mul_self_pos.2 hx0)
      obtain ⟨a, ha, ha'⟩ : ∃ a, |a| = r ∧ ∀ t, 0 < arg (E x) * t → 0 < a * t := by
        rcases hx0.lt_or_gt with h | h
        · exact ⟨-r, by rw [abs_neg, abs_of_pos hr.1], fun t ht => mul_pos_of_neg_of_neg
            (neg_neg_of_pos hr.1) (not_le.1 fun h' => ht.not_ge (mul_nonpos_of_nonpos_of_nonneg
              h.le h'))⟩
        · exact ⟨r, abs_of_pos hr.1, fun t ht => mul_pos hr.1 ((pos_iff_pos_of_mul_pos ht).1 h)⟩
      refine (continuousAt_const (y := f (J (s₀, a)))).congr ?_
      filter_upwards [h5, (continuous_re.comp hE).continuousAt.eventually_const_lt h1] with y h6 h7
      exact (hout y a ha (ha' _ h6) (not_le.2 h7)).symm
  have hsub : ∀ x, (E x).re ≤ Real.cos r → E x ≠ 1 := fun x hx h1 => by
    have h2 := (hiff x).1 hx
    rw [h1, arg_one, abs_zero] at h2
    exact h2.not_gt hr.1
  intro x hx y hy
  have h1 := hc.constant hg (hsub x hx) (hsub y hy)
  rwa [show g x = f x from if_pos hx, show g y = f y from if_pos hy] at h1

end FurtherProofs.PropertyP

end
