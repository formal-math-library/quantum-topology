/-
Moving a point of the cylinder on a round circle.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.InstantonFloer.Webs.CircleWeb
import Canon.Lemmas.FurtherTheorems.DottedFoams.SlabFamilies

/-!
# Moving a point on the cylinder over a circle

A flow of time that fixes `0` and `1`, and rotations of space by an angle that dies out at both
times, are families of diffeomorphisms of `[0, 1] × ℝ³` fixing the boundary.  Together they move
each inner point of the cylinder on the unit circle to each other one.

## Main results

* `FurtherTheorems.DottedFoams.isSlabFamily_hurry`: the flow of time is such a family.
* `FurtherTheorems.DottedFoams.isSlabFamily_twist`: the rotations are such a family.
* `FurtherTheorems.DottedFoams.exists_timeFlow_eq`, `exists_spin_eq`: they move points as wished.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherTheorems.DottedFoams

open InstantonWeb CircleWeb FoamSphere GaugeAnalysis.FoamIsotopy

/-- A flow of time that fixes `0` and `1`. -/
def timeFlow (s t : ℝ) : ℝ :=
  t / (t + (1 - t) * Real.exp (-s))

/-- The denominator of the flow is positive between `0` and `1`. -/
theorem timeFlow_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    0 < t + (1 - t) * Real.exp (-s) := by
  have := Real.exp_pos (-s)
  rcases eq_or_lt_of_le ht.1 with rfl | h
  · simpa
  · nlinarith [ht.2]

/-- The flow keeps the interval. -/
theorem timeFlow_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) : timeFlow s t ∈ Icc (0 : ℝ) 1 := by
  have hp := timeFlow_pos ht s
  have := Real.exp_pos (-s)
  refine ⟨div_nonneg ht.1 hp.le, (div_le_one hp).2 ?_⟩
  nlinarith [ht.2]

/-- Flowing back undoes the flow. -/
theorem timeFlow_neg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    timeFlow (-s) (timeFlow s t) = t := by
  have hp := timeFlow_pos ht s
  have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have h1 : 1 - timeFlow s t = (1 - t) * Real.exp (-s) / (t + (1 - t) * Real.exp (-s)) := by
    rw [timeFlow, eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne']
    ring
  have h2 : timeFlow s t + (1 - timeFlow s t) * Real.exp s =
      1 / (t + (1 - t) * Real.exp (-s)) := by
    rw [h1, timeFlow, div_mul_eq_mul_div, ← add_div, mul_assoc, he]
    ring_nf
  rw [timeFlow, neg_neg, h2, timeFlow]
  field_simp

/-- The flow is smooth. -/
theorem contDiffOn_timeFlow :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => timeFlow p.1 p.2) (univ ×ˢ Icc 0 1) := by
  refine contDiff_snd.contDiffOn.div (ContDiff.contDiffOn ?_) fun p hp => (timeFlow_pos hp.2 _).ne'
  exact contDiff_snd.add ((contDiff_const.sub contDiff_snd).mul
    (Real.contDiff_exp.comp contDiff_fst.neg))

/-- The flow of time joins any two inner times. -/
theorem exists_timeFlow_eq {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) :
    ∃ a, timeFlow a t = t' := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 - t' := by linarith [ht'.2]
  refine ⟨-Real.log (t * (1 - t') / (t' * (1 - t))), ?_⟩
  rw [timeFlow, neg_neg, Real.exp_log (div_pos (mul_pos ht.1 h2) (mul_pos ht'.1 h1))]
  have := ht.1.ne'
  have := ht'.1.ne'
  field_simp
  ring

/-- The rotation about the third axis. -/
def spin (α : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2]

/-- Rotations are smooth in the angle and the point. -/
theorem contDiff_spin : ContDiff ℝ ∞ fun p : ℝ × Space => spin p.1 p.2 := by
  have hx (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × Space => p.2 i :=
    (contDiff_euclidean.1 contDiff_id i).comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × Space => Real.cos p.1 := ContDiff.cos contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × Space => Real.sin p.1 := ContDiff.sin contDiff_fst
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hc.mul (hx 0)).sub (hs.mul (hx 1))
  · exact (hs.mul (hx 0)).add (hc.mul (hx 1))
  · exact hx 2

/-- Turning back undoes a rotation. -/
theorem spin_neg (α : ℝ) (x : Space) : spin (-α) (spin α x) = x := by
  have h := Real.sin_sq_add_cos_sq α
  ext i
  fin_cases i
  · simp [spin]
    linear_combination x 0 * h
  · simp [spin]
    linear_combination x 1 * h
  · simp [spin]

/-- Rotations keep the unit circle. -/
theorem spin_mem_circleSet (α : ℝ) (x : Space) : spin α x ∈ circleSet ↔ x ∈ circleSet := by
  refine and_congr_right fun _ => ?_
  have e : (spin α x) 0 ^ 2 + (spin α x) 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    change (Real.cos α * x 0 - Real.sin α * x 1) ^ 2 +
      (Real.sin α * x 0 + Real.cos α * x 1) ^ 2 = _
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq α
  rw [e]

/-- A rotation joins any two points of the unit circle. -/
theorem exists_spin_eq {x y : Space} (hx : x ∈ circleSet) (hy : y ∈ circleSet) :
    ∃ θ, spin θ x = y := by
  have key {x : Space} (hx : x ∈ circleSet) : ∃ u, x 0 = Real.cos u ∧ x 1 = Real.sin u := by
    let z : ℂ := ⟨x 0, x 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
      linear_combination hx.2
    have hc := Complex.norm_mul_cos_arg z
    have hs := Complex.norm_mul_sin_arg z
    rw [hz, one_mul] at hc hs
    exact ⟨z.arg, hc.symm, hs.symm⟩
  obtain ⟨u, hu, hu'⟩ := key hx
  obtain ⟨v, hv, hv'⟩ := key hy
  refine ⟨v - u, space_ext ?_ ?_ (hx.1.trans hy.1.symm)⟩
  · change Real.cos (v - u) * x 0 - Real.sin (v - u) * x 1 = y 0
    rw [hu, hu', hv, ← Real.cos_add, sub_add_cancel]
  · change Real.sin (v - u) * x 0 + Real.cos (v - u) * x 1 = y 1
    rw [hu, hu', hv', ← Real.sin_add, sub_add_cancel]

/-- The unit circle is connected. -/
theorem isPreconnected_circleSet : IsPreconnected circleSet := by
  have h : circleSet = range fun θ => spin θ (vec 1 0 0) :=
    Subset.antisymm (fun _ hx => exists_spin_eq right_mem_circle hx)
      (range_subset_iff.2 fun θ => (spin_mem_circleSet θ _).2 right_mem_circle)
  have hc := contDiff_spin.continuous.comp (Continuous.prodMk_left (vec 1 0 0))
  exact h ▸ isPreconnected_range hc

/-- The family that lets time flow. -/
def hurry (a : ℝ) (p : ℝ × SpaceTime) : SpaceTime :=
  (timeFlow (p.1 * a) p.2.1, p.2.2)

/-- The family that turns space by an angle which dies out at the times `0` and `1`. -/
def twist (b : ℝ) (p : ℝ × SpaceTime) : SpaceTime :=
  (p.2.1, spin (p.1 * b * (p.2.1 * (1 - p.2.1))) p.2.2)

/-- Changes of time by the flow are diffeomorphisms of the slab fixing its boundary. -/
theorem isSlabFamily_hurry (a : ℝ) : IsSlabFamily (hurry a) (hurry (-a)) := by
  have hc (a : ℝ) : ContDiffOn ℝ ∞ (hurry a) (univ ×ˢ Foam.slab) :=
    (contDiffOn_timeFlow.comp (((contDiff_fst.mul contDiff_const).prodMk
      (contDiff_fst.comp contDiff_snd)).contDiffOn) fun p hp => ⟨mem_univ _, hp.2.1⟩).prodMk
      (contDiff_snd.comp contDiff_snd).contDiffOn
  have hi (a s : ℝ) {q : SpaceTime} (hq : q ∈ Foam.slab) : hurry (-a) (s, hurry a (s, q)) = q := by
    simp only [hurry, mul_neg, timeFlow_neg hq.1]
  refine ⟨hc a, hc (-a), fun s q hq => ⟨timeFlow_mem hq.1 _, mem_univ _⟩,
    fun s q hq => ⟨timeFlow_mem hq.1 _, mem_univ _⟩, fun s q hq => hi a s hq,
    fun s q hq => ?_, fun s q hq hb => Prod.ext ?_ rfl⟩
  · simpa using hi (-a) s hq
  · rcases hb with hb | hb <;> simp [hurry, timeFlow, hb]

/-- The twists are smooth. -/
theorem contDiff_twist (b : ℝ) : ContDiff ℝ ∞ (twist b) := by
  have hτ : ContDiff ℝ ∞ fun p : ℝ × SpaceTime => p.2.1 := contDiff_fst.comp contDiff_snd
  have hα : ContDiff ℝ ∞ fun p : ℝ × SpaceTime => p.1 * b * (p.2.1 * (1 - p.2.1)) :=
    (contDiff_fst.mul contDiff_const).mul (hτ.mul (contDiff_const.sub hτ))
  have h := contDiff_spin.comp (hα.prodMk (contDiff_snd.comp contDiff_snd))
  exact hτ.prodMk h

/-- The opposite twist undoes a twist. -/
theorem twist_neg (b s : ℝ) (q : SpaceTime) : twist (-b) (s, twist b (s, q)) = q := by
  simp only [twist, mul_neg, neg_mul, spin_neg]

/-- The twists are diffeomorphisms of the slab fixing its boundary. -/
theorem isSlabFamily_twist (b : ℝ) : IsSlabFamily (twist b) (twist (-b)) where
  smooth_left := (contDiff_twist b).contDiffOn
  smooth_right := (contDiff_twist (-b)).contDiffOn
  mapsTo_left _ _ hq := ⟨hq.1, mem_univ _⟩
  mapsTo_right _ _ hq := ⟨hq.1, mem_univ _⟩
  left_inv s q _ := twist_neg b s q
  right_inv s q _ := by simpa using twist_neg (-b) s q
  fixed s q _ hb := by
    have h : q.1 * (1 - q.1) = 0 := by rcases hb with hb | hb <;> simp [hb]
    refine Prod.ext rfl ?_
    simp only [twist, h, mul_zero]
    ext i
    fin_cases i <;> simp [spin]

end FurtherTheorems.DottedFoams
