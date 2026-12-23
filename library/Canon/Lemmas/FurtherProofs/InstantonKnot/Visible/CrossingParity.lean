/-
The parity of the crossings of a closed curve with a fibre of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Circles
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The parity of crossings

A map to the circle has an angle along a closed curve, which grows by the degree in each period.
The curve crosses a transverse fibre where the angle passes a whole number, so it does so an odd
number of times exactly when the degree is odd.  The numbers passed are counted by the jumps of the
whole part of the angle.

## Main results

* `FurtherProofs.InstantonKnot.odd_ncard_iff`: the crossings of a function.
* `FurtherProofs.InstantonKnot.exists_contDiff_angle`: the angle along a circle.
* `FurtherProofs.InstantonKnot.IsCircles.odd_ncard_iff`: the crossings of a closed curve.
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

section Line

/-- A function on the line that is constant next to each point has one value next to all points. -/
theorem exists_forall_eventually_eq {α : Type*} {f : ℝ → α}
    (h : ∀ x, ∃ v, ∀ᶠ y in 𝓝[≠] x, f y = v) : ∃ v, ∀ x, ∀ᶠ y in 𝓝[≠] x, f y = v := by
  choose v hv using h
  have hc : IsLocallyConstant v := (IsLocallyConstant.iff_eventually_eq v).2 fun x => by
    have h1 := (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_compl_singleton).2 (hv x)
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with y hy
    rcases eq_or_ne y x with rfl | hne
    · rfl
    · obtain ⟨z, hz, hz'⟩ := ((hv y).and ((hy hne).filter_mono nhdsWithin_le_nhds)).exists
      exact hz.symm.trans hz'
  exact ⟨v 0, fun x => (hv x).mono fun y hy => hy.trans (hc.apply_eq_of_preconnectedSpace x 0)⟩

open scoped Classical in
/-- The whole part of a function jumps by one where the function passes a whole number, and is
constant next to the other points. -/
theorem exists_floor_eq {θ : ℝ → ℝ} (hθ : Continuous θ) {a x : ℝ}
    (h : ∀ m : ℤ, θ x = a + m → ∃ U ∈ 𝓝 x, StrictMonoOn θ U ∨ StrictAntiOn θ U) :
    ∃ v : ZMod 2, ∀ᶠ t in 𝓝[≠] x, (¬∃ m : ℤ, θ t = a + m) ∧
      (⌊θ t - a⌋ : ZMod 2) = v + if (∃ m : ℤ, θ x = a + m) ∧ x < t then 1 else 0 := by
  have key : ∀ {t : ℝ} (k : ℤ), a + k < θ t → θ t < a + k + 1 →
      (¬∃ m : ℤ, θ t = a + m) ∧ ⌊θ t - a⌋ = k := fun {t} k h1 h2 =>
    ⟨fun ⟨m, hm⟩ => by
      rw [hm] at h1 h2
      have h1 : k < m := by exact_mod_cast (by linarith : (k : ℝ) < m)
      have h2 : m < k + 1 := by exact_mod_cast (by linarith : (m : ℝ) < k + 1)
      omega, Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩⟩
  by_cases hx : ∃ m : ℤ, θ x = a + m
  · obtain ⟨m, hm⟩ := hx
    obtain ⟨U, hU, hmono⟩ := h m hm
    have hxU := mem_of_mem_nhds hU
    have h1 : ∀ᶠ t in 𝓝 x, t ∈ U ∧ θ t ∈ Ioo (a + m - 1) (a + m + 1) :=
      (eventually_mem_set.2 hU).and (hθ.continuousAt.eventually_mem
        (Ioo_mem_nhds (by linarith) (by linarith)))
    have hlt : ∀ {t}, θ t ∈ Ioo (a + m - 1) (a + m + 1) → θ t < θ x →
        (¬∃ m : ℤ, θ t = a + m) ∧ (⌊θ t - a⌋ : ZMod 2) = m + 1 := fun {t} ht h2 => by
      obtain ⟨h3, h4⟩ := key (t := t) (m - 1) (by push_cast; linarith [ht.1])
        (by push_cast; linarith)
      exact ⟨h3, by rw [h4]; push_cast; rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]⟩
    have hgt : ∀ {t}, θ t ∈ Ioo (a + m - 1) (a + m + 1) → θ x < θ t →
        (¬∃ m : ℤ, θ t = a + m) ∧ (⌊θ t - a⌋ : ZMod 2) = m := fun {t} ht h2 => by
      obtain ⟨h3, h4⟩ := key (t := t) m (by linarith) ht.2
      exact ⟨h3, by rw [h4]⟩
    rcases hmono with h2 | h2
    · refine ⟨m + 1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ⟨htU, ht⟩ (hne : t ≠ x)
      rcases hne.lt_or_gt with h3 | h3
      · rw [if_neg fun h => h3.not_gt h.2, add_zero]
        exact hlt ht (h2 htU hxU h3)
      · rw [if_pos ⟨⟨m, hm⟩, h3⟩, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        exact hgt ht (h2 hxU htU h3)
    · refine ⟨m, ?_⟩
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ⟨htU, ht⟩ (hne : t ≠ x)
      rcases hne.lt_or_gt with h3 | h3
      · rw [if_neg fun h => h3.not_gt h.2, add_zero]
        exact hgt ht (h2 htU hxU h3)
      · rw [if_pos ⟨⟨m, hm⟩, h3⟩]
        exact hlt ht (h2 hxU htU h3)
  · refine ⟨⌊θ x - a⌋, ?_⟩
    have h1 := (Int.floor_le (θ x - a)).lt_of_ne fun e => hx ⟨_, by rw [e]; ring⟩
    have h2 := hθ.continuousAt.eventually_mem (Ioo_mem_nhds (a := a + ⌊θ x - a⌋)
      (b := a + ⌊θ x - a⌋ + 1) (by linarith) (by linarith [Int.lt_floor_add_one (θ x - a)]))
    filter_upwards [nhdsWithin_le_nhds h2] with t ht
    obtain ⟨h3, h4⟩ := key _ ht.1 ht.2
    exact ⟨h3, by rw [h4, if_neg fun h => hx h.1, add_zero]⟩

/-- **The crossings of a function.**  A function which grows by `n` in each period and is monotone
where it passes a number modulo one does so an odd number of times in a period exactly when `n` is
odd. -/
theorem odd_ncard_iff {θ : ℝ → ℝ} {n : ℤ} (hθ : Continuous θ) (h1 : ∀ t, θ (t + 1) = θ t + n)
    {a : ℝ} (h : ∀ t, ∀ m : ℤ, θ t = a + m → ∃ U ∈ 𝓝 t, StrictMonoOn θ U ∨ StrictAntiOn θ U) :
    {t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, θ t = a + m}.Finite ∧
      (Odd {t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, θ t = a + m}.ncard ↔ Odd n) := by
  classical
  set F := {t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, θ t = a + m} with hF
  have hfin : F.Finite := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).induction_on
      (p := fun s => (s ∩ {t | ∃ m : ℤ, θ t = a + m}).Finite) (by simp)
      (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst))
      (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht)
      fun x _ => ?_).subset fun t ht => ⟨Ico_subset_Icc_self ht.1, ht.2⟩
    obtain ⟨v, hv⟩ := exists_floor_eq hθ (h x)
    refine ⟨_, nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hv), (finite_singleton x).subset ?_⟩
    rintro t ⟨ht, ht'⟩
    by_contra hne
    exact (ht hne).1 ht'
  refine ⟨hfin, ?_⟩
  have hfr : ∀ x, (∃ m : ℤ, θ (Int.fract x) = a + m) ↔ ∃ m : ℤ, θ x = a + m := fun x => by
    have hp : Periodic (fun t => θ t - n * t) 1 := fun t => by
      simp only [h1]
      ring
    have h2 := hp.int_mul ⌊x⌋ (Int.fract x)
    simp only [mul_one, Int.fract_add_floor] at h2
    have h3 : θ x = θ (Int.fract x) + n * ⌊x⌋ := by
      rw [Int.fract] at h2 ⊢
      linarith
    exact ⟨fun ⟨m, hm⟩ => ⟨m + n * ⌊x⌋, by rw [h3, hm]; push_cast; ring⟩,
      fun ⟨m, hm⟩ => ⟨m - n * ⌊x⌋, by push_cast; linarith⟩⟩
  let G : ℝ → ZMod 2 := fun t => ⌊θ t - a⌋ + ∑ z ∈ hfin.toFinset, (⌊t - z⌋ : ZMod 2)
  obtain ⟨v, hv⟩ := exists_forall_eventually_eq (f := G) fun x => by
    obtain ⟨v, hv⟩ := exists_floor_eq hθ (h x)
    choose u hu using fun z : ℝ => exists_floor_eq continuous_id' (a := z) (x := x)
      fun _ _ => ⟨univ, univ_mem, Or.inl (strictMono_id.strictMonoOn _)⟩
    refine ⟨v + ∑ z ∈ hfin.toFinset, u z, ?_⟩
    filter_upwards [hv, (eventually_all_finset hfin.toFinset).2 fun z _ => hu z] with t h2 h3
    have h4 : ∀ z ∈ hfin.toFinset, (∃ m : ℤ, x = z + m) ↔ z = Int.fract x := fun z hz => by
      refine ⟨fun ⟨m, hm⟩ => ?_, fun e => ⟨⌊x⌋, by rw [e, Int.fract_add_floor]⟩⟩
      rw [hm, Int.fract_add_intCast, Int.fract_eq_self.2 ((hfin.mem_toFinset).1 hz).1]
    have h5 : ∑ z ∈ hfin.toFinset, (if (∃ m : ℤ, x = z + m) ∧ x < t then (1 : ZMod 2) else 0) =
        if (∃ m : ℤ, θ x = a + m) ∧ x < t then 1 else 0 := by
      rw [Finset.sum_congr rfl fun z hz => by rw [h4 z hz]]
      by_cases hxt : x < t <;> simp [hxt, hF, hfr, Int.fract_nonneg, Int.fract_lt_one]
    simp only [G]
    rw [h2.2, Finset.sum_congr rfl fun z hz => (h3 z hz).2, Finset.sum_add_distrib, h5]
    linear_combination CharTwo.add_self_eq_zero
      (if (∃ m : ℤ, θ x = a + m) ∧ x < t then (1 : ZMod 2) else 0)
  have hG : ∀ t, G (t + 1) = G t + (n + F.ncard : ℤ) := fun t => by
    have h2 : θ (t + 1) - a = θ t - a + n := by
      rw [h1]
      ring
    have h3 : ∀ z, t + 1 - z = t - z + 1 := fun z => by ring
    simp only [G, h2, h3, Int.floor_add_intCast, Int.floor_add_one, Int.cast_add, Int.cast_one,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_one, Int.cast_natCast,
      ncard_eq_toFinset_card F hfin]
    ring
  have h2 : Tendsto (fun t : ℝ => t + 1) (𝓝[≠] 0) (𝓝[≠] 1) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_add_const 1).tendsto' 0 1 (zero_add 1)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => by simpa using ht⟩
  obtain ⟨t, ht, ht'⟩ := ((hv 0).and (h2.eventually (hv 1))).exists
  rw [hG, ht, add_eq_left, ZMod.intCast_zmod_eq_zero_iff_dvd] at ht'
  rw [← Nat.not_even_iff_odd, ← Int.not_even_iff_odd, ← Int.even_coe_nat,
    Int.even_add.1 (even_iff_two_dvd.2 ht')]

/-- A smooth function is monotone next to a point where its derivative is not zero. -/
theorem exists_strictMonoOn {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {t : ℝ} (ht : deriv θ t ≠ 0) :
    ∃ U ∈ 𝓝 t, StrictMonoOn θ U ∨ StrictAntiOn θ U := by
  have hc : ContinuousAt (deriv θ) t := (hθ.continuous_deriv (by simp)).continuousAt
  rcases ht.lt_or_gt with h | h
  · obtain ⟨r, hr, h1⟩ := Metric.mem_nhds_iff.1 (hc.eventually_lt_const h)
    exact ⟨_, Metric.ball_mem_nhds t hr, Or.inr (strictAntiOn_of_deriv_neg (convex_ball t r)
      hθ.continuous.continuousOn fun s hs => h1 (interior_subset hs))⟩
  · obtain ⟨r, hr, h1⟩ := Metric.mem_nhds_iff.1 (hc.eventually_const_lt h)
    exact ⟨_, Metric.ball_mem_nhds t hr, Or.inl (strictMonoOn_of_deriv_pos (convex_ball t r)
      hθ.continuous.continuousOn fun s hs => h1 (interior_subset hs))⟩

/-- One turn of the circle. -/
theorem bijOn_circleExp : BijOn (fun t : ℝ => Circle.exp (2 * Real.pi * t)) (Ico 0 1) univ := by
  refine ⟨mapsTo_univ _ _, (Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)).comp
    (mul_right_injective₀ Real.two_pi_pos.ne').injOn fun t ht => ⟨by have := ht.1; positivity,
      mul_lt_of_lt_one_right Real.two_pi_pos ht.2⟩, fun z _ => ?_⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  refine ⟨Int.fract ((2 * Real.pi)⁻¹ * s), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    Circle.exp_eq_exp.2 ⟨-⌊(2 * Real.pi)⁻¹ * s⌋, ?_⟩⟩
  rw [Int.fract, mul_sub, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  push_cast
  ring

end Line

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {w : Set N}
  {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {E : N → ℂ} {e : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {m : ℤ}

/-- A map to the circle has a degree along every smooth circle. -/
theorem exists_hasDegree_circle (hE : IsCircleMap E) (e : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) :
    ∃ m, HasDegree E (fun t => e (Circle.exp (2 * Real.pi * t))) m :=
  exists_hasDegree (c := fun t => e (Circle.exp (2 * Real.pi * t)))
    (hE.contMDiff.continuous.comp (e.contMDiff.continuous.comp (by fun_prop)))
    (fun _ => hE.norm_eq_one _) fun t => by simp only [mul_add, mul_one, Circle.exp_add_two_pi]

/-- The angle of a map to the circle along a smooth circle is smooth, and its derivative is the
value of the angular form on the velocity. -/
theorem exists_contDiff_angle (hE : IsCircleMap E)
    (h : HasDegree E (fun t => e (Circle.exp (2 * Real.pi * t))) m) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ (t + 1) = θ t + m) ∧
      (∀ t, E (e (Circle.exp (2 * Real.pi * t))) = exp (2 * Real.pi * θ t * I)) ∧
      ∀ t : ℝ, Manifold.angularForm (𝓡 3) E (e (Circle.exp (2 * Real.pi * t)))
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => e (Circle.exp s)) (2 * Real.pi * t) (1 : ℝ)) =
          (2 * Real.pi)⁻¹ * deriv θ t := by
  obtain ⟨θ, hθ, h1, hθE⟩ := h
  have he : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => e (Circle.exp s) :=
    e.contMDiff.comp contMDiff_circleExp
  have hs : ContDiff ℝ ∞ θ := contMDiff_iff_contDiff.1
    (Manifold.contMDiff_of_contMDiff_exp _ hθ ((hE.contMDiff.comp (he.comp
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t).contMDiff)).congr
        fun t => (hθE t).symm))
  refine ⟨θ, hs, h1, hθE, fun t => ?_⟩
  have h2 : (fun s => exp (2 * Real.pi * θ ((2 * Real.pi)⁻¹ * s) * I)) =
      E ∘ fun s : ℝ => e (Circle.exp s) := funext fun s => by
    refine (hθE _).symm.trans ?_
    simp only [mul_inv_cancel_left₀ Real.two_pi_pos.ne', comp_apply]
  have h3 := Manifold.angularForm_exp_apply 𝓘(ℝ, ℝ) (x := 2 * Real.pi * t)
    (((hs.differentiable (by simp)).comp (differentiable_id.const_mul (2 * Real.pi)⁻¹))
      _).mdifferentiableAt ![1]
  have h4 : deriv (fun s => θ ((2 * Real.pi)⁻¹ * s)) (2 * Real.pi * t) =
      (2 * Real.pi)⁻¹ * deriv θ t := by
    rw [deriv_comp_mul_left, inv_mul_cancel_left₀ Real.two_pi_pos.ne', smul_eq_mul]
  rw [mfderiv_eq_fderiv] at h3
  refine Eq.trans ?_ (h3.trans h4)
  simp only [comp_apply, id, h2]
  unfold Manifold.angularForm
  rw [mfderiv_comp _ (hE.contMDiff.mdifferentiable (by simp) _) (he.mdifferentiable (by simp) _)]
  rfl

/-- The crossings of one smooth circle with a transverse fibre. -/
theorem odd_ncard_range_iff (he : Injective e) (hE : IsCircleMap E)
    (h : ∀ t : ℝ, E (e (Circle.exp t)) = 1 → Manifold.angularForm (𝓡 3) E (e (Circle.exp t))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => e (Circle.exp s)) t (1 : ℝ)) ≠ 0)
    (hm : HasDegree E (fun t => e (Circle.exp (2 * Real.pi * t))) m) :
    (range e ∩ {y | E y = 1}).Finite ∧ (Odd (range e ∩ {y | E y = 1}).ncard ↔ Odd m) := by
  obtain ⟨θ, hθ, h1, hθE, hd⟩ := exists_contDiff_angle hE hm
  have h2 : ∀ t, E (e (Circle.exp (2 * Real.pi * t))) = 1 ↔ ∃ j : ℤ, θ t = 0 + j := fun t => by
    have h3 := CircleLattice.turn_eq_turn_iff (s := θ t) (t := 0)
    rw [hθE]
    simpa [CircleLattice.turn] using h3
  have h3 := odd_ncard_iff hθ.continuous h1 (a := 0) fun t j hj =>
    exists_strictMonoOn hθ fun h0 => h _ ((h2 t).2 ⟨j, hj⟩) (by rw [hd, h0, mul_zero])
  have h4 : range e ∩ {y | E y = 1} = (e ∘ fun t : ℝ => Circle.exp (2 * Real.pi * t)) ''
      {t ∈ Ico (0 : ℝ) 1 | ∃ j : ℤ, θ t = 0 + j} := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      obtain ⟨t, ht, rfl⟩ := bijOn_circleExp.surjOn (mem_univ z)
      exact ⟨t, ⟨ht, (h2 t).1 hy⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem_range_self _, (h2 t).2 ht.2⟩
  rw [h4, ((he.comp_injOn bijOn_circleExp.injOn).mono fun t ht => ht.1).ncard_image]
  exact ⟨h3.1.image _, h3.2⟩

variable [T2Space N]

/-- The circles of a closed curve are its components. -/
theorem IsCircles.exists_range_eq {n' : ℕ} {c' : Fin n' → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}
    (hc : IsCircles w c) (hc' : IsCircles w c') (k : Fin n) :
    ∃ l, range (c' l) = range (c k) := by
  have key : ∀ {n n' : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}
      {c' : Fin n' → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}, IsCircles w c → IsCircles w c' →
      ∀ k, ∃ l, range (c k) ⊆ range (c' l) := fun {n n' c c'} hc hc' k => by
    have h1 : range (c k) ⊆ ⋃ l, range (c' l) :=
      (subset_iUnion _ k).trans (hc.eq_iUnion.symm.trans hc'.eq_iUnion).subset
    have hcl : ∀ j, IsClosed (range (c' j)) := fun j =>
      (isCompact_range (c' j).contMDiff.continuous).isClosed
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h1 (mem_range_self 1))
    have h2 : Disjoint (range (c' l)) (⋃ j : {j // j ≠ l}, range (c' j)) :=
      disjoint_iUnion_right.2 fun j => hc'.pairwise_disjoint j.2.symm
    refine ⟨l, (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range
      (c k).contMDiff.continuous) _ (⋃ j : {j // j ≠ l}, range (c' j)) (hcl l)
      (isClosed_iUnion_of_finite fun j => hcl j) (fun x hx => ?_)
      (by rw [h2.inter_eq, inter_empty])).resolve_right
      fun h => disjoint_left.1 h2 hl (h (mem_range_self 1))⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h1 hx)
    rcases eq_or_ne j l with rfl | hne
    · exact Or.inl hj
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hne⟩, hj⟩)
  obtain ⟨l, hl⟩ := key hc hc' k
  obtain ⟨k', hk'⟩ := key hc' hc l
  have h : k = k' := by_contra fun hne => disjoint_left.1 (hc.pairwise_disjoint hne)
    (mem_range_self 1) (hk' (hl (mem_range_self 1)))
  exact ⟨l, (h ▸ hk').antisymm hl⟩

/-- **The crossings of a closed curve.**  A closed curve crosses a transverse fibre of a map to the
circle an odd number of times exactly when the degrees of the map along its circles have an odd
sum. -/
theorem IsCircles.odd_ncard_iff (hc : IsCircles w c) (hE : IsCircleMap E)
    (h : IsTransverseCurve (𝓡 3) E w) {m : Fin n → ℤ}
    (hm : ∀ k, HasDegree E (fun t => c k (Circle.exp (2 * Real.pi * t))) (m k)) :
    Odd (w ∩ {y | E y = 1}).ncard ↔ Odd (∑ k, m k) := by
  obtain ⟨n', c', he, hd, hw, ht⟩ := h
  have hcurve : ∀ e : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯,
      Continuous (fun t : ℝ => e (Circle.exp (2 * Real.pi * t))) ∧
        Periodic (fun t : ℝ => e (Circle.exp (2 * Real.pi * t))) 1 ∧
          range (fun t : ℝ => e (Circle.exp (2 * Real.pi * t))) = range e := fun e =>
    ⟨e.contMDiff.continuous.comp (by fun_prop),
      fun t => by simp only [mul_add, mul_one, Circle.exp_add_two_pi],
      Surjective.range_comp (fun z => (bijOn_circleExp.surjOn (mem_univ z)).imp fun _ h => h.2) e⟩
  have key : ∀ k, (range (c k) ∩ {y | E y = 1}).Finite ∧
      (Odd (range (c k) ∩ {y | E y = 1}).ncard ↔ Odd (m k)) := fun k => by
    obtain ⟨l, hl⟩ := hc.exists_range_eq ⟨he, hd, hw, fun k t => (ht k t).1⟩ k
    obtain ⟨m', hm'⟩ := exists_hasDegree_circle hE (c' l)
    obtain ⟨h1, h2, h3⟩ := hcurve (c k)
    obtain ⟨h1', h2', h3'⟩ := hcurve (c' l)
    have h4 : (m k).natAbs = m'.natAbs := (hm k).natAbs_eq h1 h2
      ((hc.isEmbedding k).injective.comp_injOn bijOn_circleExp.injOn) h1' h2'
      ((he l).injective.comp_injOn bijOn_circleExp.injOn) (h3'.trans (hl.trans h3.symm)) hm'
    rw [← Int.natAbs_odd, h4, Int.natAbs_odd, ← hl]
    exact odd_ncard_range_iff (he l).injective hE (fun t => (ht l t).2) hm'
  have h1 : Even (∑ k, (((range (c k) ∩ {y | E y = 1}).ncard : ℤ) - m k)) :=
    Finset.even_sum _ fun k _ => by
      rw [Int.even_sub', Int.odd_coe_nat, (key k).2]
  rw [Finset.sum_sub_distrib, Int.even_sub'] at h1
  rw [hc.eq_iUnion, iUnion_inter, ncard_iUnion_of_finite (fun k => (key k).1)
    fun k l hkl => (hc.pairwise_disjoint hkl).mono inter_subset_left inter_subset_left,
    finsum_eq_sum_of_fintype, ← h1]
  exact_mod_cast Iff.rfl

end FurtherProofs.InstantonKnot
