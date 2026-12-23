/-
Lemmas only: how the sheets of the twists of both signs turn along the strands.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.ParallelDegree
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.TwistedSides
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.Windings

/-!
# Turns of two sheets along the strands

Two maps to the circle off an untwisted closure with its axis, of opposite degrees about the
strands and in the argument at the wall and of degree `k` each in the height there, turn along a
cycle by amounts whose sum is `2 k` times its period: their product divided by the `2 k`-th power
of the height does not wind.

## Main results

* `FloerLinks.GrigsbyNi.add_turns_eq`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {n : ℕ} {E : StrandFamily n} {ρ : ℝ} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}

/-- **The turns along a cycle add up to `2 k` periods.** -/
theorem add_turns_eq (hτ : IsLiftedTube E ρ τ) {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    {L₀ : Link (𝓡 3) SphereThree (numCycles E.next + 1)} (hL₀ : IsTwistedClosure E 0 false L₀)
    (T₀ : Tube L₀) (hT₀ : ∀ θ w, T₀ 0 (θ, w) = axisTube A s hA hs 0 (θ, w))
    (hT₀s : ∀ j p, T₀ j.succ p = torusProj 0 (τ j p)) {φ ψ : SphereThree → ℂ}
    (hφ : ContinuousOn φ (L₀.complement : Set SphereThree))
    (hψ : ContinuousOn ψ (L₀.complement : Set SphereThree))
    (hφn : ∀ x ∈ (L₀.complement : Set SphereThree), ‖φ x‖ = 1)
    (hψn : ∀ x ∈ (L₀.complement : Set SphereThree), ‖ψ x‖ = 1)
    {c c' : Fin (numCycles E.next) → ℤ} {k : ℤ}
    (hφs : ∀ j θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 →
      φ (torusProj 0 (τ j (θ, w))) = (Circle.exp (c j * θ) : ℂ) * (w / (‖w‖ : ℂ)))
    (hψs : ∀ j θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → ψ (torusProj 0 (τ j (θ, w))) =
      (Circle.exp (c' j * θ) : ℂ) * (w / (‖w‖ : ℂ)) ^ (-1 : ℤ))
    (hφw : ∀ (z : ℂ) (t : ℝ), √(1 + 4 * s) < 2 * A * ‖z‖ → φ (torusProj 0 (z, t)) =
      (Circle.exp (2 * π * (k * t)) : ℂ) * (z / (‖z‖ : ℂ)) ^ (n : ℤ))
    (hψw : ∀ (z : ℂ) (t : ℝ), √(1 + 4 * s) < 2 * A * ‖z‖ → ψ (torusProj 0 (z, t)) =
      (Circle.exp (2 * π * (k * t)) : ℂ) * (z / (‖z‖ : ℂ)) ^ (-(n : ℤ)))
    (j : Fin (numCycles E.next)) :
    c j + c' j = 2 * k * Function.minimalPeriod E.next (cycleMin E.next j) := by
  classical
  set X := (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ
  have hXc : X ⊆ (L₀.complement : Set SphereThree) := fun x hx =>
    (L₀.mem_complement x).2 fun i θ h => hx ((mem_iUnion_circleTube_image_iff T₀).2
      ⟨i, θ, 0, mem_ball_self one_pos, (T₀.core i θ).trans h⟩)
  have hXo : X ⊆ offAxis := fun x hx => by_contra fun h => by
    obtain ⟨θ, hθ⟩ := hL₀.range_axis.ge h
    exact (L₀.mem_complement x).1 (hXc hx) 0 θ hθ
  have hmem : ∀ i θ, ∀ w : ℂ, ‖w‖ = 1 → T₀ i (θ, w) ∈ X := fun i θ w hw h => by
    obtain ⟨i', θ', w', hw', he⟩ := (mem_iUnion_circleTube_image_iff T₀).1 h
    obtain ⟨-, hww, -⟩ := T₀.injective he
    rw [mem_ball_zero_iff, hww, hw] at hw'
    exact lt_irrefl _ hw'
  -- the product of the two maps over the power of the height
  set g : SphereThree → Circle := fun x =>
    Circle.exp (φ x * ψ x).arg * axisAngle x ^ (-(2 * k))
  have hg : ContinuousOn g X := by
    have h1 : ContinuousOn (fun x => φ x * ψ x) X := (hφ.mono hXc).mul (hψ.mono hXc)
    refine ContinuousOn.mul (IsInducing.subtypeVal.continuousOn_iff.2 (h1.congr fun x hx => ?_))
      ((continuous_zpow _).comp_continuousOn (continuousOn_axisAngle.mono hXo))
    show (Circle.exp (φ x * ψ x).arg : ℂ) = φ x * ψ x
    have h := Complex.norm_mul_exp_arg_mul_I (φ x * ψ x)
    rwa [norm_mul, hφn x (hXc hx), hψn x (hXc hx), one_mul, Complex.ofReal_one, one_mul,
      ← Circle.coe_exp] at h
  have hval : ∀ {x : SphereThree} {u : Circle} {t : ℝ}, φ x * ψ x = (u : ℂ) →
      axisAngle x = Circle.exp t → g x = u * Circle.exp (((-(2 * k) : ℤ) : ℝ) * t) := by
    intro x u t hx hax
    simp only [g, hx, Circle.exp_arg, hax, Circle.exp_intCast_mul]
  -- on the strands and on the wall
  have hstrand : ∀ (l : Fin (numCycles E.next)) (θ : ℝ) (u : Circle), g (T₀ l.succ (θ, (u : ℂ))) =
      Circle.exp (((c l + c' l : ℤ) : ℝ) * θ) *
        Circle.exp (((-(2 * k) : ℤ) : ℝ) * (2 * π * (τ l (θ, (u : ℂ))).2)) := by
    intro l θ u
    rw [hT₀s]
    refine hval ?_ (axisAngle_torusProj 0 _)
    rw [hφs l θ u (Circle.coe_ne_zero u) (by rw [Circle.norm_coe]; norm_num),
      hψs l θ u (Circle.coe_ne_zero u) (by rw [Circle.norm_coe]; norm_num), Circle.norm_coe,
      Complex.ofReal_one, div_one, zpow_neg_one, Int.cast_add, add_mul, Circle.exp_add,
      Circle.coe_mul]
    field_simp
  have haxis : ∀ (θ : ℝ) (u : Circle), g (T₀ 0 (θ, (u : ℂ))) = 1 := by
    intro θ u
    set t := (u : ℂ).arg / (2 * π)
    have ht : Circle.exp (2 * π * t) = u := by
      rw [show 2 * π * t = (u : ℂ).arg by simp only [t]; field_simp, Circle.exp_arg]
    set r := (A * ‖radialShrink s (u : ℂ)‖)⁻¹
    have hr : r = √(1 + s) / A := by
      simp only [r]
      rw [norm_radialShrink_eq hs, Circle.norm_coe, one_pow, mul_one, ← mul_div_assoc, inv_div,
        mul_one]
    have hr0 : 0 < r := by rw [hr]; positivity
    have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
    have hb : √(1 + 4 * s) < 2 * A * ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ := by
      rw [hn, hr, show 2 * A * (√(1 + s) / A) = √(2 ^ 2 * (1 + s)) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]; field_simp]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hp := axisTube_eq_torusProj A s hA hs θ (Circle.coe_ne_zero u) (t := t)
      (by rw [ht, Circle.norm_coe, Complex.ofReal_one, div_one])
    rw [hT₀, hp, hval (u := Circle.exp (2 * π * (k * t)) * Circle.exp (2 * π * (k * t))) ?_
      (axisAngle_torusProj 0 _), ← Circle.exp_add, ← Circle.exp_add]
    · rw [show 2 * π * (k * t) + 2 * π * (k * t) + ((-(2 * k) : ℤ) : ℝ) * (2 * π * t) = 0 by
        push_cast; ring, Circle.exp_zero]
    · rw [hφw _ _ hb, hψw _ _ hb, Circle.coe_mul, hn, zpow_neg,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')]
      field_simp
  -- it winds about no component
  have hmer : ∀ i (f : C(Circle, Circle)),
      (∀ u : Circle, f u = g (T₀.circleTube i (1, (u : ℂ)))) → Circle.degree f = 0 := by
    intro i f hf
    have hf' : ∀ u : Circle, f u = g (T₀ i (0, (u : ℂ))) := fun u => by
      rw [hf, ← Circle.exp_zero, T₀.circleTube_exp]
    induction i using Fin.cases with
    | zero =>
      exact (congrArg Circle.degree (ContinuousMap.ext fun u => (hf' u).trans (haxis 0 u))).trans
        (Circle.degree_const 1)
    | succ l =>
      refine degree_eq_of_eq_zpow_mul_exp (l := 0)
        (Λ := fun u => ((-(2 * k) : ℤ) : ℝ) * (2 * π * (τ l (0, (u : ℂ))).2))
        (continuous_const.mul (continuous_const.mul (continuous_snd.comp
          ((hτ.contDiff l).continuous.comp (continuous_const.prodMk continuous_subtype_val)))))
        fun u => ?_
      rw [hf', hstrand, mul_zero, Circle.exp_zero, zpow_zero]
  -- so it winds along no parallel
  have hpc : Continuous fun z : Circle => g (T₀.circleTube j.succ (z, 1)) :=
    hg.comp_continuous
      ((T₀.isOpenEmbedding_circleTube j.succ).continuous.comp
        (continuous_id.prodMk continuous_const))
      fun z => hmem j.succ _ 1 (by simp)
  have hdeg := degree_parallel_eq_zero T₀ hg hmer j.succ ⟨_, hpc⟩ fun _ => rfl
  rw [Circle.degree_eq_of_lift (F := fun θ : ℝ => ((c j + c' j : ℤ) : ℝ) * θ +
      ((-(2 * k) : ℤ) : ℝ) * (2 * π * (τ j (θ, 1)).2))
    ((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_const.mul
      (continuous_snd.comp ((hτ.contDiff j).continuous.comp
        (continuous_id.prodMk continuous_const))))))
    (d := c j + c' j - 2 * k * Function.minimalPeriod E.next (cycleMin E.next j))
    (fun θ => ?lift) (t := 0) ?turn] at hdeg
  · linarith
  case lift =>
    show _ = g (T₀.circleTube j.succ (Circle.exp θ, 1))
    rw [T₀.circleTube_exp, ← Circle.coe_one, hstrand, Circle.coe_one, ← Circle.exp_add]
  case turn =>
    show ((c j + c' j : ℤ) : ℝ) * (0 + 2 * π) + _ = _
    rw [hτ.add_two_pi]
    push_cast
    ring

end FloerLinks.GrigsbyNi

end
