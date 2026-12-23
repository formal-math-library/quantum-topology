/-
Classes of discs between two circles in the plane without a point.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.Cylinder.Turns
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Region
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Discs between two circles of the cylinder

The circles with the centres `-1` and `1` through `i` and `-i` go once round the plane without `0`.
In the coordinates `sinh ρ` and `α` of the point `e ^ (ρ + i α)` they are the graphs of `-cos α` and
`cos α`.  So the classes of discs between them from a common point to another correspond to the
numbers of turns.

## Main definitions

* `FurtherNotions.KahlerFloer.Cylinder.plane`, `FurtherNotions.KahlerFloer.Cylinder.circle`: the cylinder
  and the circles.

## Main results

* `FurtherNotions.KahlerFloer.Cylinder.eq_of_hasTurns`: the number of turns determines the class.
* `FurtherNotions.KahlerFloer.Cylinder.exists_class`: each number occurs.
-/

open Complex Metric Set HeegaardFloer
open FurtherNotions.KahlerFloer.Lens (power)

noncomputable section

namespace FurtherNotions.KahlerFloer.Cylinder

/-- The plane without `0`. -/
def plane : TopologicalSpace.Opens (Fin 1 → ℂ) where
  carrier := {ζ | ζ 0 ≠ 0}
  is_open' := isOpen_ne_fun (continuous_apply 0) continuous_const

/-- The coordinate of a point. -/
def coordinate : C(plane, ℂ) := ⟨fun ζ => ζ.1 0, (continuous_apply 0).comp continuous_subtype_val⟩

theorem coordinate_ne_zero (ζ : plane) : coordinate ζ ≠ 0 := ζ.2

/-- The circle with the centre `σ` through `i` and `-i`. -/
def circle (σ : ℝ) : Set plane := {ζ | power σ (ζ.1 0) = 0}

/-- The exponential as a map to the plane without `0`. -/
def wrap : C(ℂ, plane) := ⟨fun w => ⟨fun _ => exp w, exp_ne_zero w⟩, by fun_prop⟩

/-- The circles in the coordinates of the exponential. -/
theorem wrap_mem_circle_iff {σ : ℝ} (hσ : σ ^ 2 = 1) {w : ℂ} :
    wrap w ∈ circle σ ↔ Real.sinh w.re = σ * Real.cos w.im := by
  have h : power σ (exp w) = 2 * Real.exp w.re * (Real.sinh w.re - σ * Real.cos w.im) := by
    have h1 := Real.cos_sq_add_sin_sq w.im
    have h2 : Real.exp w.re * Real.exp (-w.re) = 1 := by rw [← Real.exp_add]; simp
    rw [power, exp_re, exp_im, Real.sinh_eq]
    linear_combination Real.exp w.re ^ 2 * h1 + hσ + h2
  show power σ (exp w) = 0 ↔ _
  rw [h, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

/-! ### A function with the values `1` and `-1` on the two arcs -/

/-- A function on the disc that is `-1` on the right arc, `1` on the left arc and continuous off the
corners. -/
def weight (p : closedBall (0 : ℂ) 1) : ℝ := -2 * (p : ℂ).re / ‖1 + (p : ℂ) ^ 2‖

theorem sq_norm_add_sq (w : ℂ) : ‖1 + w ^ 2‖ ^ 2 = (1 - ‖w‖ ^ 2) ^ 2 + (2 * w.re) ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, add_re, add_im, one_re, one_im, sq, mul_re, mul_im]
  ring

theorem abs_weight_le (p : closedBall (0 : ℂ) 1) : |weight p| ≤ 1 := by
  rw [weight, abs_div, abs_norm]
  refine div_le_one_of_le₀ (abs_le_of_sq_le_sq ?_ (norm_nonneg _)) (norm_nonneg _)
  rw [sq_norm_add_sq]
  nlinarith [sq_nonneg (1 - ‖(p : ℂ)‖ ^ 2)]

theorem eq_corner {p : closedBall (0 : ℂ) 1} (h : 1 + (p : ℂ) ^ 2 = 0) : p = south ∨ p = north := by
  have h1 : ((p : ℂ) + I) * (p - I) = 0 := by linear_combination h - I_sq
  rcases mul_eq_zero.1 h1 with h | h
  · exact .inl (Subtype.ext (eq_neg_of_add_eq_zero_left h))
  · exact .inr (Subtype.ext (sub_eq_zero.1 h))

/-- The values on the arcs. -/
theorem weight_eq {p : closedBall (0 : ℂ) 1} (hp : ‖(p : ℂ)‖ = 1) : (p = south ∨ p = north) ∨
    (0 < (p : ℂ).re ∧ weight p = -1) ∨ ((p : ℂ).re < 0 ∧ weight p = 1) := by
  have h1 : ‖1 + (p : ℂ) ^ 2‖ = |2 * (p : ℂ).re| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_norm_add_sq, hp, sq_abs]
    ring
  rcases lt_trichotomy (p : ℂ).re 0 with h | h | h
  · refine .inr (.inr ⟨h, ?_⟩)
    rw [weight, h1, abs_of_neg (by linarith), neg_mul, div_self (by simpa using h.ne)]
  · rw [h, mul_zero, abs_zero, norm_eq_zero] at h1
    exact .inl (eq_corner h1)
  · refine .inr (.inl ⟨h, ?_⟩)
    rw [weight, h1, abs_of_pos (by linarith), neg_mul, neg_div, div_self (by simpa using h.ne')]

/-- The product with a function that vanishes at the corners is continuous. -/
theorem continuous_weight_mul {A : Type*} [TopologicalSpace A] {p : A → closedBall (0 : ℂ) 1}
    (hp : Continuous p) {k : A → ℝ} (hk : Continuous k)
    (h0 : ∀ a, p a = south ∨ p a = north → k a = 0) : Continuous fun a => weight (p a) * k a := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases h : 1 + (p a : ℂ) ^ 2 = 0
  · have h1 : k a = 0 := h0 a (eq_corner h)
    have h2 : Filter.Tendsto (fun b => |k b|) (nhds a) (nhds 0) := by
      simpa [h1] using hk.abs.tendsto a
    rw [ContinuousAt, h1, mul_zero]
    refine squeeze_zero_norm (fun b => ?_) h2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le _)
  · refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ (norm_ne_zero_iff.2 h)) hk.continuousAt
    all_goals fun_prop

/-! ### Classes -/

variable {x y : plane}

/-- **Discs with logarithms that agree at the corners are homotopic.** -/
theorem homotopicWith_wrap {L M : C(closedBall (0 : ℂ) 1, ℂ)}
    (hL : IsWhitneyDisk (circle (-1)) (circle 1) x y (wrap.comp L))
    (hM : IsWhitneyDisk (circle (-1)) (circle 1) x y (wrap.comp M)) (h0 : L south = M south)
    (h1 : L north = M north) : ContinuousMap.HomotopicWith (wrap.comp L) (wrap.comp M)
      (IsWhitneyDisk (circle (-1)) (circle 1) x y) := by
  let A : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun q =>
    (1 - q.1) * (L q.2).im + q.1 * (M q.2).im
  let K : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun q =>
    Real.cos (A q) - (1 - q.1) * Real.cos (L q.2).im - q.1 * Real.cos (M q.2).im
  let P : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun q =>
    weight q.2 * K q + ((1 - q.1) * Real.sinh (L q.2).re + q.1 * Real.sinh (M q.2).re)
  have hLM : ∀ q : unitInterval × closedBall (0 : ℂ) 1, L q.2 = M q.2 →
      A q = (L q.2).im ∧ K q = 0 ∧ P q = Real.sinh (L q.2).re := fun q hq => by
    have hA : A q = (L q.2).im := by
      simp only [A, ← hq]
      ring
    have hK : K q = 0 := by
      simp only [K, hA, ← hq]
      ring
    refine ⟨hA, hK, ?_⟩
    simp only [P, hK, ← hq]
    ring
  have hA : Continuous A := by fun_prop
  have hK : Continuous K := by fun_prop
  have hP : Continuous P := by
    refine (continuous_weight_mul continuous_snd hK fun q hq => (hLM q ?_).2.1).add (by fun_prop)
    rcases hq with hq | hq <;> rw [hq] <;> assumption
  have hFc : Continuous fun q => (Real.arsinh (P q) + A q * I : ℂ) :=
    (continuous_ofReal.comp hP.arsinh).add ((continuous_ofReal.comp hA).mul continuous_const)
  obtain ⟨F, hF⟩ : ∃ F : C(unitInterval × closedBall (0 : ℂ) 1, ℂ), ∀ q,
      F q = Real.arsinh (P q) + A q * I := ⟨⟨_, hFc⟩, fun _ => rfl⟩
  have hFL : ∀ q, L q.2 = M q.2 → F q = L q.2 := fun q hq => by
    rw [hF, (hLM q hq).1, (hLM q hq).2.2, Real.arsinh_sinh, re_add_im]
  have hcorner : ∀ t p, p = south ∨ p = north → F (t, p) = L p := fun t p hp => hFL (t, p) <| by
    rcases hp with rfl | rfl <;> assumption
  have harc : ∀ (σ : ℝ) (hσ : σ ^ 2 = 1) t p, weight p = σ → wrap (L p) ∈ circle σ →
      wrap (M p) ∈ circle σ → wrap (F (t, p)) ∈ circle σ := fun σ hσ t p hp hl hm => by
    rw [wrap_mem_circle_iff hσ] at *
    simp only [hF, P, K, hp, hl, hm, Complex.add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero,
      add_zero, Real.sinh_arsinh, Complex.add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    ring
  have hends : ∀ p, F (0, p) = L p ∧ F (1, p) = M p := fun p => by
    constructor <;> rw [hF] <;> simp [P, K, A, Real.arsinh_sinh, re_add_im]
  refine ⟨{
    toContinuousMap := wrap.comp F
    map_zero_left := fun p => congrArg wrap (hends p).1
    map_one_left := fun p => congrArg wrap (hends p).2
    prop' := fun t => ⟨fun p hp => ?_, fun p hp => ?_, fun p hp hr => ?_, fun p hp hr => ?_⟩ }⟩
  · exact (congrArg wrap (hcorner t p (.inl (Subtype.ext hp)))).trans (hL.1 p hp)
  · exact (congrArg wrap (hcorner t p (.inr (Subtype.ext hp)))).trans (hL.2.1 p hp)
  · rcases weight_eq hp with h | h | h
    · exact (congrArg wrap (hcorner t p h)) ▸ hL.2.2.1 p hp hr
    · exact harc _ (by norm_num) t p h.2 (hL.2.2.1 p hp hr) (hM.2.2.1 p hp hr)
    · exact absurd h.1 hr.not_gt
  · rcases weight_eq hp with h | h | h
    · exact (congrArg wrap (hcorner t p h)) ▸ hL.2.2.2 p hp hr
    · exact absurd h.1 hr.not_gt
    · exact harc _ (by norm_num) t p h.2 (hL.2.2.2 p hp hr) (hM.2.2.2 p hp hr)

/-- **The number of turns determines the class.** -/
theorem eq_of_hasTurns {φ ψ : WhitneyClass (circle (-1)) (circle 1) x y} {n : ℤ}
    (h : HasTurns coordinate φ n) (h' : HasTurns coordinate ψ n) : φ = ψ := by
  obtain ⟨u, hu, L, rfl, hL, hn⟩ := h
  obtain ⟨v, hv, M, rfl, hM, hn'⟩ := h'
  have hc : exp (L south - M south) = 1 := by
    rw [exp_sub, hL, hM, hu.1 _ rfl, hv.1 _ rfl, div_self (coordinate_ne_zero x)]
  have hw : ∀ {u : C(closedBall (0 : ℂ) 1, plane)} {L : C(closedBall (0 : ℂ) 1, ℂ)},
      (∀ p, exp (L p) = coordinate (u p)) → wrap.comp L = u := fun h =>
    ContinuousMap.ext fun p => Subtype.ext (funext fun k => by
      rw [Subsingleton.elim k 0]
      exact h p)
  obtain rfl := hw hL
  obtain rfl := hw (u := v) (L := M + .const _ (L south - M south)) fun p => by
    rw [← hM p, ContinuousMap.add_apply, ContinuousMap.const_apply, exp_add, hc, mul_one]
  refine Quot.sound (homotopicWith_wrap hu hv ?_ ?_)
  · exact (add_sub_cancel _ _).symm
  · show L north = M north + (L south - M south)
    linear_combination hn - hn'

/-- The logarithms of the common points. -/
theorem log_of_mem_inter (hx : x ∈ circle (-1) ∩ circle 1) :
    log (coordinate x) = (log (coordinate x)).im * I ∧ Real.cos (log (coordinate x)).im = 0 := by
  have h : wrap (log (coordinate x)) = x := Subtype.ext (funext fun k => by
    rw [Subsingleton.elim k 0]
    exact exp_log x.2)
  rw [← h, mem_inter_iff, wrap_mem_circle_iff (by norm_num),
    wrap_mem_circle_iff (by norm_num)] at hx
  have h1 : Real.sinh (log (coordinate x)).re = 0 := by linarith [hx.1, hx.2]
  refine ⟨Complex.ext ?_ ?_, by linarith [hx.1, hx.2]⟩ <;> simp [Real.sinh_eq_zero.1 h1]

/-- **Each number of turns occurs.** -/
theorem exists_class (hx : x ∈ circle (-1) ∩ circle 1) (hy : y ∈ circle (-1) ∩ circle 1) (n : ℤ) :
    ∃ φ : WhitneyClass (circle (-1)) (circle 1) x y, HasTurns coordinate φ n := by
  obtain ⟨ha, ha0⟩ := log_of_mem_inter hx
  obtain ⟨hb, hb0⟩ := log_of_mem_inter hy
  set a := (log (coordinate x)).im
  set b := (log (coordinate y)).im
  rw [← Real.cos_add_int_mul_two_pi _ n] at hb0
  let A : closedBall (0 : ℂ) 1 → ℝ := fun p =>
    a * ((1 - (p : ℂ).im) / 2) + (b + n * (2 * Real.pi)) * ((1 + (p : ℂ).im) / 2)
  have hA : Continuous A := by fun_prop
  have h0 : A south = a := by simp [A, south]
  have h1 : A north = b + n * (2 * Real.pi) := by simp [A, north]
  have hk : Continuous fun p => weight p * Real.cos (A p) :=
    continuous_weight_mul continuous_id (by fun_prop) fun p hp => by
      rcases hp with hp | hp
      · rw [show p = south from hp, h0, ha0]
      · rw [show p = north from hp, h1, hb0]
  obtain ⟨L, hL⟩ : ∃ L : C(closedBall (0 : ℂ) 1, ℂ), ∀ p,
      L p = Real.arsinh (weight p * Real.cos (A p)) + A p * I :=
    ⟨⟨_, (continuous_ofReal.comp hk.arsinh).add ((continuous_ofReal.comp hA).mul continuous_const)⟩,
      fun _ => rfl⟩
  have hLs : L south = log (coordinate x) := by
    rw [hL, h0, ha0, mul_zero, Real.arsinh_zero, ofReal_zero, zero_add, ← ha]
  have hLn : L north = log (coordinate y) + n * (2 * Real.pi * I) := by
    rw [hL, h1, hb0, mul_zero, Real.arsinh_zero, hb]
    push_cast
    ring
  have hs : wrap (L south) = x := Subtype.ext (funext fun k => by
    rw [Subsingleton.elim k 0]
    exact (congrArg exp hLs).trans (exp_log x.2))
  have ht : wrap (L north) = y := Subtype.ext (funext fun k => by
    rw [Subsingleton.elim k 0]
    exact (congrArg exp hLn).trans ((exp_periodic.int_mul n _).trans (exp_log y.2)))
  have harc : ∀ (σ : ℝ) (hσ : σ ^ 2 = 1) p, weight p = σ → wrap (L p) ∈ circle σ :=
    fun σ hσ p hp => by simp [wrap_mem_circle_iff hσ, hL, hp]
  have hu : IsWhitneyDisk (circle (-1)) (circle 1) x y (wrap.comp L) := by
    refine ⟨fun p hp => (congrArg (wrap ∘ L) (Subtype.ext hp)).trans hs,
      fun p hp => (congrArg (wrap ∘ L) (Subtype.ext hp)).trans ht, fun p hp hr => ?_,
      fun p hp hr => ?_⟩
    all_goals
      rw [ContinuousMap.comp_apply]
      rcases weight_eq hp with (rfl | rfl) | h | h
    · exact hs ▸ hx.1
    · exact ht ▸ hy.1
    · exact harc _ (by norm_num) p h.2
    · exact absurd h.1 hr.not_gt
    · exact hs ▸ hx.2
    · exact ht ▸ hy.2
    · exact absurd h.1 hr.not_gt
    · exact harc _ (by norm_num) p h.2
  refine ⟨Quot.mk _ ⟨_, hu⟩, _, hu, L, rfl, fun p => rfl, ?_⟩
  rw [hLs, hLn]
  ring

end FurtherNotions.KahlerFloer.Cylinder
