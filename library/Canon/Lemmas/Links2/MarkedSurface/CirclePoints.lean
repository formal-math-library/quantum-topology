/-
Any two sets of `n` points of the unit circle are exchanged by a homeomorphism of the closed disc.
-/
import Canon.Lemmas.Topology.CylinderBall
import Canon.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Finite sets of points of the unit circle

Two finite sets of points of the unit circle with the same number of elements are exchanged by a
homeomorphism of the circle, and then by a homeomorphism of the closed unit disc.  The homeomorphism
of the circle is built from a piecewise linear function of the angle.

## Main statements

* `Published2.CirclePoints.exists_homeomorph_image_eq`: the homeomorphism of the circle.
* `Published2.CirclePoints.exists_homeomorph_closedBall`: the homeomorphism of the closed disc.
-/

open Set Metric Function

namespace Published2.CirclePoints

/-- The length of the part of the interval from `a` to `b` that lies before `t` increases with
`t`. -/
theorem min_sub_min_mono {a b : ℝ} (h : a ≤ b) {s t : ℝ} (hst : s ≤ t) :
    min b s - min a s ≤ min b t - min a t := by
  rcases le_total b s with h1 | h1 <;> rcases le_total a s with h2 | h2 <;>
    rcases le_total b t with h3 | h3 <;> rcases le_total a t with h4 | h4 <;>
    simp [h1, h2, h3, h4] <;> linarith

/-- The piecewise linear function that goes from `a k` to `a (k + 1)` while its argument goes from
`k / n` to `(k + 1) / n`. -/
noncomputable def interpolate (a : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a 0 + ∑ k ∈ Finset.range n,
    n * (a (k + 1) - a k) * (min (((k + 1 : ℕ) : ℝ) / n) t - min ((k : ℝ) / n) t)

/-- The piecewise linear function is continuous. -/
theorem continuous_interpolate (a : ℕ → ℝ) (n : ℕ) : Continuous (interpolate a n) := by
  unfold interpolate
  fun_prop

/-- The values of the piecewise linear function at its break points. -/
theorem interpolate_div (a : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n) (hn : n ≠ 0) :
    interpolate a n (j / n) = a j := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have key : ∀ k ∈ Finset.range n, n * (a (k + 1) - a k) *
      (min (((k + 1 : ℕ) : ℝ) / n) ((j : ℝ) / n) - min ((k : ℝ) / n) ((j : ℝ) / n)) =
      if k < j then a (k + 1) - a k else 0 := by
    intro k _
    split_ifs with h
    · have h1 : ((k + 1 : ℕ) : ℝ) / n ≤ j / n := by gcongr; exact h
      have h2 : (k : ℝ) / n ≤ j / n := by gcongr
      rw [min_eq_left h1, min_eq_left h2]
      push_cast
      field_simp
      ring
    · have h1 : (j : ℝ) / n ≤ (k + 1 : ℕ) / n := by gcongr; omega
      have h2 : (j : ℝ) / n ≤ k / n := by gcongr; omega
      rw [min_eq_right h1, min_eq_right h2, sub_self, mul_zero]
  rw [interpolate, Finset.sum_congr rfl key, ← Finset.sum_filter]
  have : (Finset.range n).filter (· < j) = Finset.range j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.sum_range_sub]
  ring

/-- The piecewise linear function through increasing values is strictly increasing between `0` and
`1`. -/
theorem strictMonoOn_interpolate {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k < n, a k < a (k + 1)) (hn : n ≠ 0) :
    StrictMonoOn (interpolate a n) (Icc 0 1) := by
  intro s hs t ht hst
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hmono : ∀ k : ℕ, min (((k + 1 : ℕ) : ℝ) / n) s - min ((k : ℝ) / n) s ≤
      min (((k + 1 : ℕ) : ℝ) / n) t - min ((k : ℝ) / n) t := fun k =>
    min_sub_min_mono (by gcongr; omega) hst.le
  have htel : ∀ u ∈ Icc (0 : ℝ) 1, ∑ k ∈ Finset.range n,
      (min (((k + 1 : ℕ) : ℝ) / n) u - min ((k : ℝ) / n) u) = u := by
    intro u hu
    rw [Finset.sum_range_sub fun k : ℕ => min ((k : ℝ) / n) u, div_self hn'.ne', min_eq_right hu.2]
    simp [hu.1]
  obtain ⟨k, hk, hlt⟩ : ∃ k ∈ Finset.range n, min (((k + 1 : ℕ) : ℝ) / n) s - min ((k : ℝ) / n) s <
      min (((k + 1 : ℕ) : ℝ) / n) t - min ((k : ℝ) / n) t := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [htel s hs, htel t ht]
    exact hst
  refine add_lt_add_right (Finset.sum_lt_sum (fun i hi => ?_) ⟨k, hk, ?_⟩) _
  · exact mul_le_mul_of_nonneg_left (hmono i)
      (mul_nonneg hn'.le (sub_nonneg.2 (ha i (Finset.mem_range.1 hi)).le))
  · exact mul_lt_mul_of_pos_left hlt (mul_pos hn' (sub_pos.2 (ha k (Finset.mem_range.1 hk))))

/-- A strictly increasing angle that goes once around takes every point of the circle once, except
that the two ends agree. -/
theorem exp_comp_eq_iff {f : unitInterval → ℝ} (hf : StrictMono f)
    (h1 : f 1 = f 0 + 2 * Real.pi) (s t : unitInterval) :
    Circle.exp (f s) = Circle.exp (f t) ↔ s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hpi := Real.pi_pos
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hs := hf.monotone (unitInterval.nonneg' (t := s))
    have hs' := hf.monotone (unitInterval.le_one' (t := s))
    have ht := hf.monotone (unitInterval.nonneg' (t := t))
    have ht' := hf.monotone (unitInterval.le_one' (t := t))
    have hm1 : (m : ℝ) ≤ 1 := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith
    have hm2 : (-1 : ℝ) ≤ m := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith
    have hm3 : m = 0 ∨ m = 1 ∨ m = -1 := by
      have h5 : m ≤ 1 := by exact_mod_cast hm1
      have h6 : -1 ≤ m := by exact_mod_cast hm2
      omega
    rcases hm3 with rfl | rfl | rfl
    · exact Or.inl (hf.injective (by simpa using hm))
    · refine Or.inr (Or.inr ⟨hf.injective ?_, hf.injective ?_⟩) <;> push_cast at hm <;> linarith
    · refine Or.inr (Or.inl ⟨hf.injective ?_, hf.injective ?_⟩) <;> push_cast at hm <;> linarith
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [h1, Circle.exp_add_two_pi]
    · rw [h1, Circle.exp_add_two_pi]

/-- A continuous angle that goes once around takes every point of the circle. -/
theorem surjective_exp_comp {f : unitInterval → ℝ} (hf : Continuous f)
    (h1 : f 1 = f 0 + 2 * Real.pi) : Surjective fun t => Circle.exp (f t) := by
  intro z
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  have h := toIcoMod_mem_Ico Real.two_pi_pos (f 0) x
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hf
    (show toIcoMod Real.two_pi_pos (f 0) x ∈ Icc (f 0) (f 1) from ⟨h.1, by linarith [h.2]⟩)
  refine ⟨t, Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (f 0) x, ?_⟩⟩
  rw [ht, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  push_cast
  ring

/-- The points of the circle with given angles, in increasing order and less than a full turn apart,
are sent to the roots of unity by a homeomorphism of the circle. -/
theorem exists_homeomorph_exp {a : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0) (ha : ∀ k < n, a k < a (k + 1))
    (h1 : a n = a 0 + 2 * Real.pi) :
    ∃ φ : Circle ≃ₜ Circle, ∀ k ≤ n, φ (Circle.exp (a k)) = Circle.exp (2 * Real.pi * (k / n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  let f : unitInterval → ℝ := fun t => interpolate a n t
  let g : unitInterval → ℝ := fun t => 2 * Real.pi * t
  have hf : StrictMono f := fun s t hst => strictMonoOn_interpolate ha hn s.2 t.2 hst
  have hg : StrictMono g := fun s t hst => mul_lt_mul_of_pos_left hst Real.two_pi_pos
  have hf1 : f 1 = f 0 + 2 * Real.pi := by
    have e0 := interpolate_div a (Nat.zero_le n) hn
    have e1 := interpolate_div a le_rfl hn
    rw [Nat.cast_zero, zero_div] at e0
    rw [div_self hn'.ne'] at e1
    exact e1.trans (h1.trans (congrArg (· + 2 * Real.pi) e0.symm))
  have hg1 : g 1 = g 0 + 2 * Real.pi := by simp [g]
  have hfc : Continuous f := (continuous_interpolate a n).comp continuous_subtype_val
  have hgc : Continuous g := by fun_prop
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_apply_eq_iff (Circle.exp.continuous.comp hfc)
    (Circle.exp.continuous.comp hgc) (surjective_exp_comp hfc hf1) (surjective_exp_comp hgc hg1)
    fun s t => (exp_comp_eq_iff hf hf1 s t).trans (exp_comp_eq_iff hg hg1 s t).symm
  refine ⟨φ, fun k hk => ?_⟩
  have h := hφ ⟨k / n, by positivity, div_le_one_of_le₀ (Nat.cast_le.2 hk) hn'.le⟩
  have hk' : f ⟨k / n, by positivity, div_le_one_of_le₀ (Nat.cast_le.2 hk) hn'.le⟩ = a k :=
    interpolate_div a hk hn
  rw [Function.comp_apply, hk'] at h
  exact h

/-- The points of a finite subset of the circle have increasing angles less than a full turn
apart. -/
theorem exists_angles {V : Finset Circle} (hV : V.Nonempty) : ∃ a : ℕ → ℝ,
    (∀ k < V.card, a k < a (k + 1)) ∧ a V.card = a 0 + 2 * Real.pi ∧
      ∀ z, z ∈ V ↔ ∃ k < V.card, Circle.exp (a k) = z := by
  classical
  let T : Finset ℝ := V.image fun z : Circle => Complex.arg z
  have hT : T.card = V.card := Finset.card_image_of_injective _ Circle.injective_arg
  have hpos : 0 < V.card := hV.card_pos
  let e := T.orderEmbOfFin hT
  have he : ∀ i, -Real.pi < e i ∧ e i ≤ Real.pi := fun i => by
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (T.orderEmbOfFin_mem hT i)
    exact hz ▸ Complex.arg_mem_Ioc z
  let a : ℕ → ℝ := fun k => if h : k < V.card then e ⟨k, h⟩ else e ⟨0, hpos⟩ + 2 * Real.pi
  have ha : ∀ k (h : k < V.card), a k = e ⟨k, h⟩ := fun k h => dif_pos h
  have ha' : a V.card = e ⟨0, hpos⟩ + 2 * Real.pi := dif_neg (lt_irrefl _)
  refine ⟨a, fun k hk => ?_, ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · rcases Nat.lt_or_ge (k + 1) V.card with h | h
    · rw [ha k hk, ha _ h]
      exact e.strictMono (Nat.lt_succ_self k)
    · rw [ha k hk, show k + 1 = V.card by omega, ha']
      linarith [(he ⟨k, hk⟩).2, (he ⟨0, hpos⟩).1]
  · rw [ha', ha 0 hpos]
  · have hz' : Complex.arg z ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)
    obtain ⟨i, hi⟩ := hz'
    exact ⟨i, i.2, by rw [ha i i.2, hi, Circle.exp_arg]⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 (T.orderEmbOfFin_mem hT ⟨k, hk⟩)
    rwa [ha k hk, ← hz', Circle.exp_arg]

/-- **Finite sets of points of the circle.** Two finite subsets of the circle with the same number
of elements are exchanged by a homeomorphism of the circle. -/
theorem exists_homeomorph_image_eq {V W : Finset Circle} (h : V.card = W.card) :
    ∃ φ : Circle ≃ₜ Circle, φ '' V = W := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · rw [Finset.card_empty, eq_comm, Finset.card_eq_zero] at h
    exact ⟨Homeomorph.refl _, by simp [h]⟩
  have hW : W.Nonempty := by rw [← Finset.card_pos, ← h]; exact hV.card_pos
  obtain ⟨a, ha, ha1, haV⟩ := exists_angles hV
  obtain ⟨b, hb, hb1, hbW⟩ := exists_angles hW
  obtain ⟨φ, hφ⟩ := exists_homeomorph_exp hV.card_pos.ne' ha ha1
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_exp hW.card_pos.ne' hb hb1
  have key : ∀ k < V.card, ψ.symm (φ (Circle.exp (a k))) = Circle.exp (b k) := fun k hk => by
    rw [hφ k hk.le, h, ← hψ k (h ▸ hk.le), Homeomorph.symm_apply_apply]
  refine ⟨φ.trans ψ.symm, Subset.antisymm ?_ fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (haV z).1 hz
    exact (hbW _).2 ⟨k, h ▸ hk, (key k hk).symm⟩
  · obtain ⟨k, hk, rfl⟩ := (hbW z).1 hz
    exact ⟨_, (haV _).2 ⟨k, h ▸ hk, rfl⟩, key k (h ▸ hk)⟩

/-- A finite set of points of the closed unit disc that lie on the unit circle, as a set of points
of the circle. -/
theorem exists_finset_circle {V : Finset (closedBall (0 : ℂ) 1)} (hV : ∀ z ∈ V, ‖(z : ℂ)‖ = 1) :
    ∃ V' : Finset Circle, V'.card = V.card ∧
      ∀ z : closedBall (0 : ℂ) 1, z ∈ V ↔ ∃ w ∈ V', (w : ℂ) = z := by
  let c : V → Circle := fun z => ⟨z.1.1, mem_sphere_zero_iff_norm.2 (hV z.1 z.2)⟩
  have hc : Injective c := fun z w h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  refine ⟨V.attach.map ⟨c, hc⟩, by simp, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · exact ⟨c ⟨z, hz⟩, Finset.mem_map.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  · rintro ⟨w, hw, hwz⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
    rw [show z = v.1 from Subtype.ext hwz.symm]
    exact v.2

/-- **Finite sets of points on the rim of the disc.** Two finite sets of points of the unit circle
with the same number of elements are exchanged by a homeomorphism of the closed unit disc. -/
theorem exists_homeomorph_closedBall {V W : Finset (closedBall (0 : ℂ) 1)} (h : V.card = W.card)
    (hV : ∀ z ∈ V, ‖(z : ℂ)‖ = 1) (hW : ∀ z ∈ W, ‖(z : ℂ)‖ = 1) :
    ∃ φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, φ '' V = W := by
  obtain ⟨V', hV', hVV'⟩ := exists_finset_circle hV
  obtain ⟨W', hW', hWW'⟩ := exists_finset_circle hW
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image_eq (V := V') (W := W') (by rw [hV', hW', h])
  let ψ : Circle ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun z => ⟨(z : ℂ), z.2⟩
      invFun := fun z => ⟨(z : ℂ), z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Φ := Homeomorph.radialExtensionClosedBall ((ψ.symm.trans φ).trans ψ)
  have hΦ : ∀ (w : Circle) (z : closedBall (0 : ℂ) 1), (w : ℂ) = z → (Φ z : ℂ) = φ w := by
    rintro w z hwz
    exact (congrArg _ hwz.symm).trans (Homeomorph.radialExtension_of_mem_sphere _ (ψ w))
  refine ⟨Φ, Subset.antisymm ?_ fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := (hVV' z).1 hz
    exact (hWW' _).2 ⟨φ w, Finset.mem_coe.1 (hφ ▸ mem_image_of_mem φ hw), (hΦ w z hwz).symm⟩
  · obtain ⟨w, hw, hwz⟩ := (hWW' z).1 hz
    obtain ⟨v, hv, rfl⟩ : w ∈ φ '' V' := hφ ▸ hw
    refine ⟨⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, (hVV' _).2 ⟨v, hv, rfl⟩,
      Subtype.ext ((hΦ v _ rfl).trans hwz)⟩

end Published2.CirclePoints
