/-
The collar of the boundary circle in the Moore space of a cyclic group.
-/
import Canon.Lemmas.Links3.CyclicMoore.Cells
import Canon.Lemmas.Topology.DeformsInto
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The boundary circle of the Moore space and its collar

In the Moore space of `ℤ / m`, for `m ≥ 1`, the points of norm at least `1 / 2` are stretched onto
the boundary, which is a circle with the `m`-th power as coordinate.  So they form a space of the
homotopy type of a circle, in which the circle of the points of norm `1 / 2` is the map
`u ↦ u ^ m`.

## Main results

* `Published3.CyclicMoore.collarEquiv`: the homotopy equivalence of the collar with the circle.
-/

open Metric Set Topology Function
open scoped unitInterval

noncomputable section

namespace Published3.CyclicMoore

variable {m : ℕ}

/-- The power map of the circle. -/
def circlePow (m : ℕ) : C(Circle, Circle) := ⟨fun u => u ^ m, by fun_prop⟩

theorem circlePow_surjective [NeZero m] : Surjective (circlePow m) := fun w => by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  refine ⟨Circle.exp (Complex.arg w / m), ?_⟩
  change Circle.exp (Complex.arg w / m) ^ m = w
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hm, Circle.exp_arg]

/-- The point of the closed disc given by a point of the circle. -/
def ofCircle : C(Circle, closedBall (0 : ℂ) 1) :=
  ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩, by fun_prop⟩

@[simp] theorem coe_ofCircle (u : Circle) : (ofCircle u : ℂ) = u := rfl

/-- Two points of the circle with the same power have the same class. -/
theorem factorsThrough_circlePow : FactorsThrough ((proj m).comp ofCircle) (circlePow m) :=
  fun u v h => (proj_eq_iff m).2 (Or.inr ⟨u.norm_coe, v.norm_coe, by
    simpa [circlePow] using congrArg ((↑) : Circle → ℂ) h⟩)

theorem isQuotientMap_circlePow [NeZero m] : IsQuotientMap (circlePow m) :=
  IsQuotientMap.of_surjective_continuous circlePow_surjective (circlePow m).continuous

/-- The boundary circle of the Moore space: the class of the `m`-th roots of a point. -/
def root (m : ℕ) [NeZero m] : C(Circle, Space m) :=
  isQuotientMap_circlePow.lift ((proj m).comp ofCircle) factorsThrough_circlePow

variable [NeZero m]

theorem root_pow (u : Circle) : root m (u ^ m) = proj m (ofCircle u) :=
  congrArg (fun f : C(Circle, Space m) => f u)
    (isQuotientMap_circlePow.lift_comp ((proj m).comp ofCircle) factorsThrough_circlePow)

theorem radius_root (w : Circle) : radius m (root m w) = 1 := by
  obtain ⟨u, rfl⟩ := circlePow_surjective (m := m) w
  exact (congrArg (radius m) (root_pow u)).trans u.norm_coe

theorem power_root (w : Circle) : power m (root m w) = w := by
  obtain ⟨u, rfl⟩ := circlePow_surjective (m := m) w
  exact (congrArg (power m) (root_pow u)).trans (Circle.coe_pow u m).symm

/-- The stretching of the closed disc: at the end every point of norm at least `1 / 2` is on the
boundary. -/
def stretchDisc : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun p => clamp (((1 - (p.1 : ℝ)) + p.1 * (max (1 / 2) ‖(p.2 : ℂ)‖)⁻¹) • (p.2 : ℂ)), by
    have h : Continuous fun p : I × closedBall (0 : ℂ) 1 =>
        ((1 - (p.1 : ℝ)) + p.1 * (max (1 / 2) ‖(p.2 : ℂ)‖)⁻¹) • (p.2 : ℂ) := by
      fun_prop (disch := intro; positivity)
    exact clamp.continuous.comp h⟩

theorem norm_stretchDisc {z : closedBall (0 : ℂ) 1} (hz : 1 / 2 ≤ ‖(z : ℂ)‖) (t : I) :
    (stretchDisc (t, z) : ℂ) = ((1 - (t : ℝ)) + t * ‖(z : ℂ)‖⁻¹) • (z : ℂ) ∧
      ‖(stretchDisc (t, z) : ℂ)‖ = (1 - t) * ‖(z : ℂ)‖ + t := by
  have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hz0 : 0 < ‖(z : ℂ)‖ := by linarith
  have ht := t.2
  have hpos : 0 ≤ (1 - (t : ℝ)) + t * ‖(z : ℂ)‖⁻¹ :=
    add_nonneg (sub_nonneg.2 ht.2) (mul_nonneg ht.1 (by positivity))
  have hn : ‖((1 - (t : ℝ)) + t * ‖(z : ℂ)‖⁻¹) • (z : ℂ)‖ = (1 - t) * ‖(z : ℂ)‖ + t := by
    rw [norm_smul, Real.norm_of_nonneg hpos, add_mul, mul_assoc, inv_mul_cancel₀ hz0.ne', mul_one]
  have h : (stretchDisc (t, z) : ℂ) = ((1 - (t : ℝ)) + t * ‖(z : ℂ)‖⁻¹) • (z : ℂ) := by
    change (clamp _ : ℂ) = _
    rw [max_eq_right hz, coe_clamp]
    rw [hn]
    nlinarith [ht.1, ht.2]
  exact ⟨h, h ▸ hn⟩

omit [NeZero m] in
theorem factorsThrough_stretchDisc : FactorsThrough ((proj m).comp stretchDisc)
    (Prod.map id (proj m) : I × closedBall (0 : ℂ) 1 → I × Space m) := by
  rintro ⟨t, u⟩ ⟨t', v⟩ e
  obtain ⟨rfl, h⟩ : t = t' ∧ proj m u = proj m v := Prod.mk.inj e
  rcases (proj_eq_iff m).1 h with rfl | ⟨hu, hv, huv⟩
  · rfl
  · have e : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → stretchDisc (t, w) = w := fun w hw =>
      Subtype.ext (by rw [(norm_stretchDisc (by rw [hw]; norm_num) t).1, hw]; simp)
    change proj m (stretchDisc (t, u)) = proj m (stretchDisc (t, v))
    rw [e u hu, e v hv, h]

omit [NeZero m] in
theorem isQuotientMap_cylinder :
    IsQuotientMap (Prod.map id (proj m) : I × closedBall (0 : ℂ) 1 → I × Space m) :=
  IsQuotientMap.of_surjective_continuous (surjective_id.prodMap (proj_surjective m)) (by fun_prop)

/-- The stretching of the Moore space towards its boundary circle. -/
def stretch (m : ℕ) : C(I × Space m, Space m) :=
  (isQuotientMap_cylinder (m := m)).lift (f := ⟨Prod.map id (proj m), by fun_prop⟩)
    ((proj m).comp stretchDisc) factorsThrough_stretchDisc

omit [NeZero m] in
theorem stretch_proj (t : I) (z : closedBall (0 : ℂ) 1) :
    stretch m (t, proj m z) = proj m (stretchDisc (t, z)) :=
  congrArg (fun f : C(I × closedBall (0 : ℂ) 1, Space m) => f (t, z))
    ((isQuotientMap_cylinder (m := m)).lift_comp (f := ⟨Prod.map id (proj m), by fun_prop⟩)
      ((proj m).comp stretchDisc) factorsThrough_stretchDisc)

/-- The collar of the boundary circle: the points of norm at least `1 / 2`. -/
abbrev Collar (m : ℕ) : Type := {p : Space m // 1 / 2 ≤ radius m p}

omit [NeZero m] in
theorem power_ne_zero (p : Collar m) : power m p ≠ 0 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨z, rfl⟩ := proj_surjective m p
  rw [radius_proj] at hp
  exact pow_ne_zero m (norm_pos_iff.1 (by linarith))

/-- The direction of the power of a point of the collar. -/
def direction (m : ℕ) : C(Collar m, Circle) :=
  ⟨fun p => ⟨(‖power m p‖⁻¹ : ℝ) • power m p, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (power_ne_zero p))])⟩,
    by
      have h : Continuous fun p : Collar m => (‖power m p‖⁻¹ : ℝ) • power m p := by
        fun_prop (disch := exact fun p => norm_ne_zero_iff.2 (power_ne_zero p))
      exact h.subtype_mk _⟩

/-- **The collar is a circle up to homotopy**, by the direction of the power of a point. -/
def collarEquiv (m : ℕ) [NeZero m] : ContinuousMap.HomotopyEquiv (Collar m) Circle where
  toFun := direction m
  invFun := ⟨fun w => ⟨root m w, by rw [radius_root]; norm_num⟩, by fun_prop⟩
  left_inv := ContinuousMap.Homotopic.symm ⟨{
    toFun := fun q => ⟨stretch m (q.1, q.2), by
      obtain ⟨t, p, hp⟩ := q
      obtain ⟨z, rfl⟩ := proj_surjective m p
      rw [radius_proj] at hp
      rw [stretch_proj, radius_proj, (norm_stretchDisc hp t).2]
      nlinarith [t.2.1, t.2.2]⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun ⟨p, hp⟩ => Subtype.ext (by
      obtain ⟨z, rfl⟩ := proj_surjective m p
      rw [radius_proj] at hp
      change stretch m (0, proj m z) = proj m z
      rw [stretch_proj]
      exact congrArg (proj m) (Subtype.ext ((norm_stretchDisc hp 0).1.trans (by simp))))
    map_one_left := fun ⟨p, hp⟩ => Subtype.ext (by
      obtain ⟨z, rfl⟩ := proj_surjective m p
      have hp' := hp
      rw [radius_proj] at hp'
      change stretch m (1, proj m z) = root m (direction m ⟨proj m z, hp⟩)
      obtain ⟨h, hn⟩ := norm_stretchDisc hp' 1
      refine ext_of_radius_eq_one ?_ (radius_root _) ?_
      · rw [stretch_proj, radius_proj, hn]
        simp
      · rw [power_root, stretch_proj, power_proj, h]
        change _ = (‖(z : ℂ) ^ m‖⁻¹ : ℝ) • (z : ℂ) ^ m
        simp [mul_pow]) }⟩
  right_inv := by
    convert ContinuousMap.Homotopic.refl _
    refine ContinuousMap.ext fun w => Circle.ext ?_
    change (w : ℂ) = (‖power m (root m w)‖⁻¹ : ℝ) • power m (root m w)
    rw [power_root, Circle.norm_coe, inv_one, one_smul]

end Published3.CyclicMoore

end
