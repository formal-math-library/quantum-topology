/-
Small null-homotopic circles and a meridian on the torus of two angles.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Small circles on the torus

The circle of radius one half about the point of angles `0` and `h` is smoothly embedded and
shrinks to a point, so every class has degree zero along it; for suitable heights two of them and
the meridian at the angle zero are disjoint and miss a fixed point.

## Main definitions

* `FloerTheory.TorusSmallCircles.dotCircle`, `FloerTheory.TorusSmallCircles.zeroMeridian`,
  `FloerTheory.TorusSmallCircles.farPoint`: the circles and the point.

## Main results

* `FloerTheory.TorusSmallCircles.isSmoothEmbedding_dotCircle`,
  `FloerTheory.TorusSmallCircles.isSmoothEmbedding_zeroMeridian`: they are smoothly embedded.
* `FloerTheory.TorusSmallCircles.degree_dotCircle`: the degree along a small circle is zero.
-/

open scoped Manifold ContDiff Real Topology
open Set Topology HeegaardFloer FloerAnalysis Bruschlinsky

noncomputable section

namespace FloerTheory.TorusSmallCircles

/-- The small circle of radius one half about the point of angles `0` and `h`. -/
def dotCircle (h : ℝ) (u : Circle) : AngleTorus :=
  AngleTorus.proj ((h : ℂ) * Complex.I + (1 / 2 : ℂ) * (u : ℂ))

/-- The meridian at the angle zero. -/
def zeroMeridian (u : Circle) : AngleTorus := AngleTorus.mk u 1

/-- A point off the three circles. -/
def farPoint : AngleTorus := AngleTorus.mk 1 (Circle.exp (11 / 2))

/-- The second angle along a small circle. -/
theorem dotCircle_snd (h : ℝ) (u : Circle) :
    (dotCircle h u).2 = Circle.exp (h + (u : ℂ).im / 2) := by
  show Circle.exp _ = _
  congr 1
  simp
  ring

/-- Two angles less than a full turn apart give different points. -/
theorem exp_ne_exp {a b : ℝ} (h0 : a < b) (h1 : b < a + 2 * π) : Circle.exp a ≠ Circle.exp b := by
  intro he
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  rcases le_or_gt 0 m with h | h
  · have : (0 : ℝ) ≤ m * (2 * π) := mul_nonneg (Int.cast_nonneg h) (by positivity)
    linarith
  · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith [Real.pi_pos]

/-- The imaginary part of a point of the circle is at most one in absolute value. -/
theorem abs_im_le (u : Circle) : |(u : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe u)

/-- The small circles at the heights `4` and `2` are disjoint. -/
theorem disjoint_dotCircles : Disjoint (range (dotCircle 4)) (range (dotCircle 2)) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hu := abs_le.1 (abs_im_le u)
  have hv' := abs_le.1 (abs_im_le v)
  exact exp_ne_exp (by linarith) (by linarith [Real.pi_gt_three])
    ((dotCircle_snd 2 v).symm.trans ((congrArg (fun p : AngleTorus => p.2) hv).trans
      (dotCircle_snd 4 u)))

/-- A small circle at a height between `1` and `5` misses the meridian. -/
theorem disjoint_dotCircle_meridian {h : ℝ} (h0 : 1 ≤ h) (h1 : h ≤ 5) :
    Disjoint (range (dotCircle h)) (range zeroMeridian) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hu := abs_le.1 (abs_im_le u)
  refine exp_ne_exp (a := 0) (b := h + (u : ℂ).im / 2) (by linarith)
    (by linarith [Real.pi_gt_three]) ?_
  rw [Circle.exp_zero, ← dotCircle_snd]
  exact congrArg (fun p : AngleTorus => p.2) hv

/-- The point is off the small circles at heights between `1` and `4`. -/
theorem farPoint_notMem {h : ℝ} (h0 : 1 ≤ h) (h1 : h ≤ 4) :
    farPoint ∉ range (dotCircle h) := by
  rintro ⟨u, hu⟩
  have hu' := abs_le.1 (abs_im_le u)
  exact exp_ne_exp (a := h + (u : ℂ).im / 2) (b := 11 / 2) (by linarith)
    (by linarith [Real.pi_gt_three])
    ((dotCircle_snd h u).symm.trans (congrArg (fun p : AngleTorus => p.2) hu))

/-- The point is off the meridian. -/
theorem farPoint_notMem_meridian : farPoint ∉ range zeroMeridian := by
  rintro ⟨u, hu⟩
  refine exp_ne_exp (a := 0) (b := 11 / 2) (by norm_num) (by linarith [Real.pi_gt_three]) ?_
  rw [Circle.exp_zero]
  exact congrArg (fun p : AngleTorus => p.2) hu

/-- A small circle is injective. -/
theorem injective_dotCircle (h : ℝ) : Function.Injective (dotCircle h) := by
  intro u v huv
  have e1 : Circle.exp ((u : ℂ).re / 2) = Circle.exp ((v : ℂ).re / 2) := by
    have := congrArg (fun p : AngleTorus => p.1) huv
    simpa [dotCircle, AngleTorus.proj, AngleTorus.mk, div_eq_inv_mul] using this
  have e2 : Circle.exp (h + (u : ℂ).im / 2) = Circle.exp (h + (v : ℂ).im / 2) := by
    rw [← dotCircle_snd, ← dotCircle_snd, huv]
  have key : ∀ {a b : ℝ}, |a - b| < 2 * π → Circle.exp a = Circle.exp b → a = b := by
    intro a b hab he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact exp_ne_exp hlt (by linarith [(abs_lt.1 hab).1]) he
    · exact exp_ne_exp hlt (by linarith [(abs_lt.1 hab).2]) he.symm
  have hre : ∀ w : Circle, |(w : ℂ).re| ≤ 1 := fun w =>
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe w)
  have hr := key (abs_lt.2 ⟨by linarith [(abs_le.1 (hre u)).1, (abs_le.1 (hre v)).2,
    Real.pi_gt_three], by linarith [(abs_le.1 (hre u)).2, (abs_le.1 (hre v)).1,
    Real.pi_gt_three]⟩) e1
  have hi := key (abs_lt.2 ⟨by linarith [(abs_le.1 (abs_im_le u)).1, (abs_le.1 (abs_im_le v)).2,
    Real.pi_gt_three], by linarith [(abs_le.1 (abs_im_le u)).2, (abs_le.1 (abs_im_le v)).1,
    Real.pi_gt_three]⟩) e2
  exact Circle.ext (Complex.ext (by linarith) (by linarith))

/-- A small circle is smoothly embedded. -/
theorem isSmoothEmbedding_dotCircle (h : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (dotCircle h) := by
  refine Grid.isSmoothEmbedding_of_velocity (injective_dotCircle h)
    (AngleTorus.contMDiff_of_eq_proj
      (φ := fun θ : ℝ => (h : ℂ) * Complex.I + (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (fun θ => by rw [dotCircle, Circle.coe_exp]) ?_) fun s => ?_
  · exact contDiff_const.add (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
  · have hd : HasDerivAt (fun θ : ℝ => (h : ℂ) * Complex.I +
        (1 / 2 : ℂ) * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        ((1 / 2 : ℂ) * ((s : ℂ) * Complex.I)) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
      exact ((h1.const_mul (s : ℂ)).const_mul _).const_add _
    rw [velocity, AngleTorus.deriv_chartAt_of_eq_proj
      (φ := fun θ : ℝ => (h : ℂ) * Complex.I +
        (1 / 2 : ℂ) * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (fun θ => by rw [dotCircle, Circle.coe_mul, Circle.coe_exp]) hd]
    simp

/-- The meridian is smoothly embedded. -/
theorem isSmoothEmbedding_zeroMeridian :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ zeroMeridian :=
  Grid.isSmoothEmbedding_of_velocity (fun _ _ h => congrArg (fun p : AngleTorus => p.1) h)
    (AngleTorus.contMDiff_fst 1) fun s => by
      show deriv (fun θ : ℝ => chartAt ℂ (AngleTorus.mk s 1)
        (AngleTorus.mk (s * Circle.exp θ) 1)) 0 ≠ 0
      rw [AngleTorus.deriv_chartAt_fst]
      exact one_ne_zero

/-- The winding along a small circle vanishes: it shrinks to a point. -/
theorem degree_dotCircle (h : ℝ) :
    degree (⟨dotCircle h, (isSmoothEmbedding_dotCircle h).isEmbedding.continuous⟩ :
      C(Circle, AngleTorus)) = 0 := by
  let p : C(Circle, AngleTorus) := ContinuousMap.const Circle (AngleTorus.proj (h * Complex.I))
  refine LinearMap.ext fun a => ?_
  rw [degree_eq_of_homotopic (γ' := p) ⟨{
      toFun := fun q => AngleTorus.proj
        ((h : ℂ) * Complex.I + ((1 - (q.1 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) * (q.2 : ℂ)))
      continuous_toFun := AngleTorus.continuous_proj.comp (by fun_prop)
      map_zero_left := fun u => by simp [dotCircle]
      map_one_left := fun u => by simp [p] }⟩ a]
  obtain ⟨w, rfl⟩ := cls_surjective a
  rw [degree_cls, LinearMap.zero_apply]
  exact Circle.degree_const (w (AngleTorus.proj (h * Complex.I)))

end FloerTheory.TorusSmallCircles
