/-
The boundary of the model 1-handlebody retracts onto a circle round each hole.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.HandleCalculus.Model.Basic

/-!
# The fundamental group of the boundary of the model

* `HandleCalculus.Model.exists_circle_retraction`: with a hole, the boundary of the model
  retracts onto a circle.
* `HandleCalculus.Model.infinite_fundamentalGroup_frontier`: with a hole, its fundamental group
  is infinite.
-/

open Set Metric Topology
open Surface.StandardModel

noncomputable section

namespace HandleCalculus.Model

/-- With a hole, the boundary of the model retracts onto the rim of the first hole: the angle
round the centre of that hole is defined on the whole boundary. -/
theorem exists_circle_retraction {k : ℕ} (hk : 0 < k) :
    ∃ (r : C(frontier (Trisection.model k), Circle)) (ι : C(Circle, frontier (Trisection.model k))),
      ∀ u, r (ι u) = u := by
  set i₀ : Fin k := ⟨0, hk⟩
  set c : ℝ := -1 + (2 * (i₀ : ℝ) + 1) / k with hc
  set ρ : ℝ := 1 / (3 * (k : ℝ)) with hρ
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hρ0 : 0 < ρ := by positivity
  have hc' : c = -1 + 1 / k := by simp [hc, i₀]
  have hc2 : c ^ 2 < 1 := by
    have h0 : 0 < 1 / (k : ℝ) := by positivity
    have h1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk'
    rw [hc']; nlinarith
  have hne : ∀ q ∈ frontier (Trisection.model k),
      ((q 0 - c : ℝ) : ℂ) + (q 1 : ℂ) * Complex.I ≠ 0 := by
    intro q hq h0
    have hre : q 0 - c = 0 := by simpa using congrArg Complex.re h0
    have him : q 1 = 0 := by simpa using congrArg Complex.im h0
    rw [frontier_model] at hq
    have hh : q 2 ^ 2 + q 3 ^ 2 = profile k (q 0) (q 1) := sub_eq_zero.1 hq
    have hneg : profile k (q 0) (q 1) < 0 := by
      have hq0 : q 0 = c := by linarith
      rw [hq0, him]
      unfold profile
      refine mul_neg_of_pos_of_neg (by nlinarith) ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun j hj => ?_)
      · rw [← hc, ← hρ]; nlinarith
      · have hj' : (j : ℕ) ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hj')
        have e : c - (-1 + (2 * (j : ℝ) + 1) / k) = -(2 * (j : ℝ) / k) := by
          rw [hc']; ring
        rw [e]
        have h2 : 2 / (k : ℝ) ≤ 2 * (j : ℝ) / k := by gcongr; linarith
        have h3 : 1 / (3 * (k : ℝ)) < 2 / k := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        nlinarith [show 0 < 1 / (3 * (k : ℝ)) by positivity]
    nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
  let z : C(frontier (Trisection.model k), ℂ) :=
    ⟨fun q => ((q.1 0 - c : ℝ) : ℂ) + (q.1 1 : ℂ) * Complex.I, by fun_prop⟩
  have hz : ∀ q, ‖z q‖ ≠ 0 := fun q => norm_ne_zero_iff.2 (hne q.1 q.2)
  have hι : ∀ u : Circle, point ⟨c + ρ * (u : ℂ).re, ρ * (u : ℂ).im⟩ 0 0 ∈
      frontier (Trisection.model k) := fun u => by
    rw [frontier_model]
    show height k (point _ 0 0) = 0
    rw [height_point]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_sub,
      neg_eq_zero]
    unfold profile
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
    rw [← hc, ← hρ]
    have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe u
      rw [Complex.normSq_apply] at this
      nlinarith
    linear_combination ρ ^ 2 * hu
  refine ⟨⟨fun q => ⟨z q / (‖z q‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [hz q])⟩, ?_⟩,
    ⟨fun u => ⟨_, hι u⟩, ?_⟩, fun u => ?_⟩
  · exact Continuous.subtype_mk ((z.continuous).div
      (Complex.continuous_ofReal.comp z.continuous.norm)
      fun q => Complex.ofReal_ne_zero.2 (hz q)) _
  · unfold point
    fun_prop
  · have he : z ⟨_, hι u⟩ = (ρ : ℂ) * (u : ℂ) := by
      apply Complex.ext <;> simp [z, point]
    apply Subtype.ext
    show z ⟨_, hι u⟩ / (‖z ⟨_, hι u⟩‖ : ℂ) = (u : ℂ)
    rw [he, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ0.le]
    field_simp
    exact div_self (Complex.ofReal_ne_zero.2 hρ0.ne')

/-- With a hole, the fundamental group of the boundary of the model is infinite. -/
theorem infinite_fundamentalGroup_frontier {k : ℕ} (hk : 0 < k) :
    ∃ x : frontier (Trisection.model k),
      Infinite (FundamentalGroup (frontier (Trisection.model k)) x) := by
  obtain ⟨r, ι, h⟩ := exists_circle_retraction hk
  refine ⟨ι 1, ?_⟩
  have hid : r.comp ι = ContinuousMap.id Circle := ContinuousMap.ext h
  have hinj : Function.Injective (FundamentalGroup.map ι (1 : Circle)) := by
    refine Function.LeftInverse.injective (g := FundamentalGroup.mapOfEq r (h 1)) fun γ => ?_
    induction γ using Quotient.inductionOn with
    | h γ =>
      rw [FundamentalGroup.mapOfEq_apply]
      show ((Path.Homotopic.Quotient.mk γ).map ι |>.map r).cast _ _ = Path.Homotopic.Quotient.mk γ
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast _ (h 1).symm (h 1).symm]
      refine congrArg _ ?_
      apply Path.ext
      funext t
      exact h (γ t)
  have : Infinite (FundamentalGroup Circle 1) :=
    Infinite.of_injective _ (Circle.fundamentalGroupEquiv 1).symm.injective
  exact Infinite.of_injective _ hinj

end HandleCalculus.Model

end
