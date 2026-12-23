/-
Flat structures on the circle.
-/
import Canon.Lemmas.Links2.LocalGauges.Parallel
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Flat structures on the circle

A function `D` from the real line to a group with `D (t + 1) = c * D t` gives a flat structure on
the circle `ℝ / ℤ`: on the complement of a point, the gauge is `D` of a lift to the line.

* `Published2.LocalGauges.circle`: this flat structure.
* `Published2.LocalGauges.circle_isParallel`: `D` of a lift of a path is parallel along the path.
-/

open Filter Topology unitInterval

universe v

namespace Published2.LocalGauges

variable {G : Type v} [Group G]

/-- A function with `D (t + 1) = c * D t` changes by a power of `c` under integral translations. -/
theorem apply_add_intCast {D : ℝ → G} {c : G} (hD : ∀ t, D (t + 1) = c * D t) (t : ℝ) (n : ℤ) :
    D (t + n) = c ^ n * D t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, show t + ((n + 1 : ℤ) : ℝ) = t + (n : ℤ) + 1 by push_cast; ring, hD, ih,
      ← mul_assoc, (Commute.self_zpow c n).eq]
  | pred n ih =>
    have h := hD (t + ((-n - 1 : ℤ) : ℝ))
    rw [show t + ((-n - 1 : ℤ) : ℝ) + 1 = t + ((-n : ℤ) : ℝ) by push_cast; ring, ih] at h
    rw [zpow_sub_one, ← (Commute.self_zpow c (-n)).inv_left.eq, mul_assoc, h, inv_mul_cancel_left]

/-- If two continuous real functions give the same point of the circle, the quotient of their
images under `D` is locally constant. -/
theorem eventually_mul_inv_eq {D : ℝ → G} {c : G} (hD : ∀ t, D (t + 1) = c * D t) {T : Type*}
    [TopologicalSpace T] {f g : T → ℝ} {t : T} (hf : ContinuousAt f t) (hg : ContinuousAt g t)
    (h : ∀ s, (f s : AddCircle (1 : ℝ)) = g s) :
    ∀ᶠ s in 𝓝 t, D (f s) * (D (g s))⁻¹ = D (f t) * (D (g t))⁻¹ := by
  have hint : ∀ s, ∃ n : ℤ, f s = g s + n := fun s => by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := f s - g s)).1
      (by rw [AddCircle.coe_sub, h, sub_self])
    exact ⟨n, by rw [← sub_eq_iff_eq_add', ← hn]; simp⟩
  filter_upwards [(hf.sub hg).eventually (Metric.ball_mem_nhds _ one_pos)] with s hs
  obtain ⟨n, hn⟩ := hint t
  obtain ⟨m, hm⟩ := hint s
  have hmn : m = n := by
    have h := Metric.mem_ball.1 hs
    rw [Pi.sub_apply, Pi.sub_apply, hm, hn, add_sub_cancel_left, add_sub_cancel_left,
      Real.dist_eq] at h
    have h' : |m - n| < 1 := by exact_mod_cast h
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h')
  rw [hm, hn, apply_add_intCast hD, apply_add_intCast hD, mul_inv_cancel_right,
    mul_inv_cancel_right, hmn]

/-- The lift to the interval from `r` to `r + 1` is continuous away from `r`. -/
theorem continuousAt_lift (r : ℝ) {x : AddCircle (1 : ℝ)} (hx : x ≠ r) :
    ContinuousAt (fun y => (AddCircle.equivIco 1 r y : ℝ)) x :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 r hx)

/-- The flat structure on the circle `ℝ / ℤ` given by a function `D` on the line with
`D (t + 1) = c * D t`: on the complement of the point `r` the gauge is the value of `D` at the
lift to the interval from `r` to `r + 1`. -/
noncomputable def circle (D : ℝ → G) (c : G) (hD : ∀ t, D (t + 1) = c * D t) :
    LocalGauges ℝ (AddCircle (1 : ℝ)) G where
  baseSet r := {(r : AddCircle (1 : ℝ))}ᶜ
  isOpen_baseSet _ := isOpen_compl_singleton
  exists_mem_baseSet x := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨t + 1 / 2, fun h => ?_⟩
    have h' : (t : AddCircle (1 : ℝ)) = ((t + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := h
    rw [AddCircle.coe_add] at h'
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 (left_eq_add.1 h')
    rw [zsmul_eq_mul, mul_one] at hn
    have : (2 * n : ℤ) = 1 := by
      have : (2 * n : ℝ) = 1 := by rw [hn]; norm_num
      exact_mod_cast this
    omega
  gauge r x := D (AddCircle.equivIco 1 r x)
  isLocallyConstant r r' := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    exact eventually_mul_inv_eq hD
      ((continuousAt_lift r x.2.1).comp continuous_subtype_val.continuousAt)
      ((continuousAt_lift r' x.2.2).comp continuous_subtype_val.continuousAt)
      fun y => by simp

/-- The function `D` of a lift of a path to the line is parallel along the path. -/
theorem circle_isParallel {D : ℝ → G} {c : G} (hD : ∀ t, D (t + 1) = c * D t)
    {x y : AddCircle (1 : ℝ)} (γ : Path x y) (Γ : C(I, ℝ))
    (hΓ : ∀ t, (Γ t : AddCircle (1 : ℝ)) = γ t) : (circle D c hD).IsParallel γ fun t => D (Γ t) :=
  fun r => (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
    have hγ : Continuous fun s : γ ⁻¹' {(r : AddCircle (1 : ℝ))}ᶜ => γ s :=
      γ.continuous.comp continuous_subtype_val
    have hc : ContinuousAt (fun s : γ ⁻¹' {(r : AddCircle (1 : ℝ))}ᶜ =>
        (AddCircle.equivIco 1 r (γ s) : ℝ)) t :=
      (continuousAt_lift r t.2).tendsto.comp (hγ.tendsto t)
    exact eventually_mul_inv_eq hD (Γ.continuous.comp continuous_subtype_val).continuousAt hc
      fun s => by simp [hΓ]

end Published2.LocalGauges
