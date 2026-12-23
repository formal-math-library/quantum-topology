import Canon.Lemmas.FurtherProofs.ReflectionComparison.PlaneCell
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Extensions of loops of dimension three over the ball

The unit ball of `ℂ²` is a quotient of the product of the circle, the interval and the disc by
`(l, r, c) ↦ (c, r √(1 - |c|²) l)`.  A loop of dimension three that extends over the ball is
homotopic to the constant loop.

## Main results

* `FurtherProofs.ReflectionComparison.exists_ball_extension`: maps out of the ball.
* `FurtherProofs.ReflectionComparison.homotopic_const_of_ball`: loops that extend over the ball.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FurtherProofs.ReflectionComparison

/-- The unit ball of `ℂ²`. -/
def ballTwo : Set (ℂ × ℂ) :=
  {q | Complex.normSq q.1 + Complex.normSq q.2 ≤ 1}

/-- The norm of a point of the disc. -/
theorem normSq_le_one (c : Metric.closedBall (0 : ℂ) 1) : Complex.normSq c ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 c.2)

/-- The polar coordinates of the ball. -/
def polar (z : Circle × I × Metric.closedBall (0 : ℂ) 1) : ballTwo :=
  ⟨(z.2.2, ((z.2.1 * √(1 - Complex.normSq z.2.2) : ℝ) : ℂ) * z.1), by
    have h := sub_nonneg.2 (normSq_le_one z.2.2)
    change Complex.normSq z.2.2 + Complex.normSq (_ * _) ≤ 1
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Circle.normSq_coe, mul_one, mul_mul_mul_comm,
      Real.mul_self_sqrt h]
    nlinarith [mul_le_one₀ z.2.1.2.2 z.2.1.2.1 z.2.1.2.2]⟩

/-- The polar coordinates are continuous. -/
theorem continuous_polar : Continuous polar := by
  refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.mul ?_ (by fun_prop))) _
  have h : Continuous fun z : Circle × I × Metric.closedBall (0 : ℂ) 1 =>
      Complex.normSq (z.2.2 : ℂ) := Complex.continuous_normSq.comp (by fun_prop)
  exact Complex.continuous_ofReal.comp (Continuous.mul (by fun_prop)
    (Real.continuous_sqrt.comp (continuous_const.sub h)))

/-- Every point of the ball has polar coordinates. -/
theorem surjective_polar : Function.Surjective polar := by
  rintro ⟨⟨c, a⟩, h⟩
  change Complex.normSq c + Complex.normSq a ≤ 1 at h
  have hc : Complex.normSq c ≤ 1 := by linarith [Complex.normSq_nonneg a]
  have hcb : c ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    rw [Complex.normSq_eq_norm_sq] at hc
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 hc
  by_cases ha : a = 0
  · refine ⟨(1, 0, ⟨c, hcb⟩), Subtype.ext (Prod.ext rfl ?_)⟩
    simp [polar, ha]
  · have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hs : ‖a‖ ≤ √(1 - Complex.normSq c) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Complex.normSq_eq_norm_sq]
      linarith
    have hs0 := (ha'.trans_le hs)
    refine ⟨(⟨a / ‖a‖, by simp [Submonoid.unitSphere, ha]⟩,
      ⟨‖a‖ / √(1 - Complex.normSq c), by positivity, (div_le_one hs0).2 hs⟩, ⟨c, hcb⟩),
      Subtype.ext (Prod.ext rfl ?_)⟩
    change ((‖a‖ / √(1 - Complex.normSq c) * √(1 - Complex.normSq c) : ℝ) : ℂ) * (a / ‖a‖) = a
    rw [div_mul_cancel₀ _ hs0.ne', mul_div_cancel₀]
    simpa using ha

/-- The points with the same polar coordinates. -/
theorem eq_of_polar_eq {z z' : Circle × I × Metric.closedBall (0 : ℂ) 1} (h : polar z = polar z') :
    z.2.2 = z'.2.2 ∧ (Complex.normSq z.2.2 ≠ 1 → z.2.1 = z'.2.1 ∧ (z.2.1 ≠ 0 → z.1 = z'.1)) := by
  obtain ⟨l, r, c⟩ := z
  obtain ⟨l', r', c'⟩ := z'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
  have h1' : c = c' := Subtype.ext h1
  subst h1'
  refine ⟨rfl, fun hc => ?_⟩
  have hs : √(1 - Complex.normSq c) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2
    (lt_of_le_of_ne (normSq_le_one c) hc))).ne'
  change ((r * √(1 - Complex.normSq c) : ℝ) : ℂ) * l =
    ((r' * √(1 - Complex.normSq c) : ℝ) : ℂ) * l' at h2
  have hr : r = r' := by
    have h3 := congrArg norm h2
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg r.2.1 (Real.sqrt_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg r'.2.1 (Real.sqrt_nonneg _))] at h3
    exact Subtype.ext (mul_right_cancel₀ hs h3)
  subst hr
  refine ⟨rfl, fun hr0 => Subtype.ext (mul_left_cancel₀ ?_ h2)⟩
  exact Complex.ofReal_ne_zero.2 (mul_ne_zero (fun e => hr0 (Subtype.ext e)) hs)

/-- **Maps out of the ball.** -/
theorem exists_ball_extension {X : Type*} [TopologicalSpace X]
    (g : C(Circle × I × Metric.closedBall (0 : ℂ) 1, X)) (b : X)
    (hb : ∀ l r (c : Metric.closedBall (0 : ℂ) 1), Complex.normSq c = 1 → g (l, r, c) = b)
    (h0 : ∀ l l' c, g (l, 0, c) = g (l', 0, c)) :
    ∃ G : C(ballTwo, X), ∀ z, G (polar z) = g z := by
  have hq : IsQuotientMap (⟨polar, continuous_polar⟩ : C(_, ballTwo)) :=
    continuous_polar.isClosedMap.isQuotientMap continuous_polar surjective_polar
  have hf : Function.FactorsThrough g (⟨polar, continuous_polar⟩ : C(_, ballTwo)) := by
    rintro ⟨l, r, c⟩ ⟨l', r', c'⟩ h
    obtain ⟨h1, h2⟩ := eq_of_polar_eq h
    change c = c' at h1
    subst h1
    by_cases hc : Complex.normSq (c : ℂ) = 1
    · exact (hb l r c hc).trans (hb l' r' c hc).symm
    obtain ⟨h3, h4⟩ := h2 hc
    change r = r' at h3
    subst h3
    by_cases hr : r = 0
    · subst hr
      exact h0 l l' c
    · exact congrArg (fun x => g (x, r, c)) (h4 hr)
  exact ⟨hq.lift g hf, fun z => DFunLike.congr_fun (hq.lift_comp g hf) z⟩

/-- The segment from a point of the sphere to the point `(1, 0)` lies in the ball. -/
theorem segment_mem_ballTwo (s : I) (t : Fin 3 → I) :
    ((1 - (s : ℝ) : ℝ) * (cubeSphere t).1 + (s : ℝ), (1 - (s : ℝ) : ℝ) * (cubeSphere t).2) ∈
      ballTwo := by
  have h := normSq_cubeSphere t
  have h1 : (cubeSphere t).1.re ≤ 1 := by
    rw [Complex.normSq_apply, Complex.normSq_apply] at h
    nlinarith [mul_self_nonneg (cubeSphere t).1.im, mul_self_nonneg (cubeSphere t).2.re,
      mul_self_nonneg (cubeSphere t).2.im]
  change Complex.normSq _ + Complex.normSq _ ≤ 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, add_zero] at h ⊢
  linear_combination (1 - (s : ℝ)) ^ 2 * h +
    2 * mul_nonneg (mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)) (sub_nonneg.2 h1)

/-- The sphere lies in the ball. -/
theorem cubeSphere_mem_ballTwo (t : Fin 3 → I) : cubeSphere t ∈ ballTwo :=
  (normSq_cubeSphere t).le

/-- **A loop that extends over the ball is homotopic to the constant loop.** -/
theorem homotopic_const_of_ball {X : Type*} [TopologicalSpace X] {x : X} (γ : GenLoop (Fin 3) X x)
    (G : C(ballTwo, X)) (hG : ∀ t, G ⟨cubeSphere t, cubeSphere_mem_ballTwo t⟩ = γ t) :
    GenLoop.Homotopic γ GenLoop.const := by
  have hpt : (fun _ => 0 : Fin 3 → I) ∈ Cube.boundary (Fin 3) := ⟨0, Or.inl rfl⟩
  have hbase : ∀ z : ballTwo, z.1 = (1, 0) → G z = x := fun z hz =>
    (congrArg G (Subtype.ext (hz.trans (cubeSphere_of_mem_boundary hpt).symm))).trans
      ((hG _).trans (γ.2 _ hpt))
  refine ⟨{ toFun := fun p => G ⟨_, segment_mem_ballTwo p.1 p.2⟩
            continuous_toFun := G.continuous.comp (Continuous.subtype_mk ?_ _)
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · have h := continuous_cubeSphere.comp (continuous_snd (X := I) (Y := Fin 3 → I))
    have h1 : Continuous fun p : I × (Fin 3 → I) => (cubeSphere p.2).1 := continuous_fst.comp h
    have h2 : Continuous fun p : I × (Fin 3 → I) => (cubeSphere p.2).2 := continuous_snd.comp h
    fun_prop
  · refine (congrArg G (Subtype.ext (Prod.ext ?_ ?_))).trans (hG t)
    · simp
    · simp
  · exact hbase _ (Prod.ext (by simp) (by simp))
  · refine (hbase _ ?_).trans (γ.2 t ht).symm
    refine Prod.ext ?_ ?_
    · simp [cubeSphere_of_mem_boundary ht]
    · simp [cubeSphere_of_mem_boundary ht]

end FurtherProofs.ReflectionComparison
