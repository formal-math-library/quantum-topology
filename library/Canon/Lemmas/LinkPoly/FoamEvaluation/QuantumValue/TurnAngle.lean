/-
Exterior angles between directions of the plane.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Separation.Lemmas

/-!
# Exterior angles

The exterior angle between two directions of the plane depends continuously on them as long as they
are not opposite, so it is additive along segments of directions.

## Main definitions

* `GlFoam.turnAngle`: the exterior angle between two directions.

## Main results

* `GlFoam.turnAngle_eq_add_sub`: the change of the exterior angle when both directions move.
* `GlFoam.turnAngle_eq_sub`: in a half-plane exterior angles are differences.
-/

namespace GlFoam

open Complex Set

/-- The exterior angle between two directions, in `(-π, π]`. -/
noncomputable def turnAngle (u v : ℝ × ℝ) : ℝ :=
  (equivRealProd.symm v / equivRealProd.symm u).arg

/-- A direction is not zero as a complex number. -/
theorem symm_equivRealProd_ne_zero {a : ℝ × ℝ} (ha : a ≠ 0) : equivRealProd.symm a ≠ 0 := fun h =>
  ha <| by
    rw [← equivRealProd.apply_symm_apply a, h]
    rfl

/-- A direction does not turn to itself. -/
theorem turnAngle_self {a : ℝ × ℝ} (ha : a ≠ 0) : turnAngle a a = 0 := by
  rw [turnAngle, div_self (symm_equivRealProd_ne_zero ha), arg_one]

/-- Up to full turns the exterior angle is the difference of the angles. -/
theorem coe_turnAngle {a b : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (turnAngle a b : Real.Angle) = (equivRealProd.symm b).arg - (equivRealProd.symm a).arg :=
  arg_div_coe_angle (symm_equivRealProd_ne_zero hb) (symm_equivRealProd_ne_zero ha)

/-- The exterior angle is continuous where the directions are not opposite. -/
theorem continuousOn_turnAngle {f g : ℝ → ℝ × ℝ} {s : Set ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ x ∈ s, f x ≠ 0) (h : ∀ x ∈ s, ∀ t : ℝ, 0 ≤ t → g x ≠ -(t • f x)) :
    ContinuousOn (fun x => turnAngle (f x) (g x)) s := by
  intro x hx
  have hfx := symm_equivRealProd_ne_zero (h0 x hx)
  have hc : ∀ {k : ℝ → ℝ × ℝ}, Continuous k → ContinuousAt (fun x => equivRealProd.symm (k x)) x :=
    fun hk => (equivRealProdCLM.symm.continuous.comp hk).continuousAt
  refine ContinuousAt.continuousWithinAt
    ((continuousAt_arg (by_contra fun h1 => ?_)).comp ((hc hg).div (hc hf) hfx))
  rw [mem_slitPlane_iff_not_le_zero, not_not, Complex.le_def] at h1
  set z := equivRealProd.symm (g x) / equivRealProd.symm (f x) with hz
  refine h x hx (-z.re) (neg_nonneg.2 h1.1) (equivRealProdCLM.symm.injective ?_)
  have h2 : equivRealProd.symm (g x) = z * equivRealProd.symm (f x) := (div_mul_cancel₀ _ hfx).symm
  have h3 : z = (z.re : ℂ) := Complex.ext rfl h1.2
  rw [neg_smul, neg_neg, map_smul, real_smul, ← h3]
  exact h2

/-- **The change of an exterior angle.**  If the directions `x` move from `u₀` to `u` and the
directions `y` from `w₀` to `w`, and no `y` is opposite to an `x`, then the exterior angle changes
by the angle from `w₀` to `w` less that from `u₀` to `u`. -/
theorem turnAngle_eq_add_sub {u₀ u w₀ w : ℝ × ℝ} (hu : (0 : ℝ × ℝ) ∉ segment ℝ u₀ u)
    (h : ∀ x ∈ segment ℝ u₀ u, ∀ y ∈ segment ℝ w₀ w, ∀ t : ℝ, 0 ≤ t → y ≠ -(t • x)) :
    turnAngle u w = turnAngle u₀ w₀ + turnAngle w₀ w - turnAngle u₀ u := by
  have hw : (0 : ℝ × ℝ) ∉ segment ℝ w₀ w := fun h0 =>
    h u₀ (left_mem_segment _ _ _) 0 h0 0 le_rfl (by simp)
  have hmem : ∀ (a b : ℝ × ℝ), ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b s ∈ segment ℝ a b :=
    fun a b s hs => segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ hs
  -- the directions of a segment that misses `0` are not opposite to its start
  have key : ∀ {a b : ℝ × ℝ}, (0 : ℝ × ℝ) ∉ segment ℝ a b → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
      AffineMap.lineMap a b s ≠ -(t • a) := fun {a b} h0 s hs t ht h1 => h0 <| by
    have h2 := convex_segment a b (hmem a b s hs) (left_mem_segment ℝ a b)
      (a := 1 / (1 + t)) (b := t / (1 + t)) (by positivity) (by positivity) (by field_simp)
    rw [h1] at h2
    convert h2 using 1
    module
  let f : ℝ → ℝ := fun s => turnAngle (AffineMap.lineMap u₀ u s) (AffineMap.lineMap w₀ w s) -
    turnAngle w₀ (AffineMap.lineMap w₀ w s) + turnAngle u₀ (AffineMap.lineMap u₀ u s)
  have hc : ∀ a b : ℝ × ℝ, Continuous fun s : ℝ => AffineMap.lineMap a b s := fun a b =>
    AffineMap.lineMap_continuous
  have hne : ∀ {a b : ℝ × ℝ}, (0 : ℝ × ℝ) ∉ segment ℝ a b → ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap a b s ≠ 0 := fun h0 s hs h1 => h0 (h1 ▸ hmem _ _ s hs)
  have hu₀ : u₀ ≠ 0 := fun h0 => hu (h0 ▸ left_mem_segment _ _ _)
  have hw₀ : w₀ ≠ 0 := fun h0 => hw (h0 ▸ left_mem_segment _ _ _)
  have hf : ContinuousOn f (Icc 0 1) :=
    ((continuousOn_turnAngle (hc _ _) (hc _ _) (hne hu) fun s hs =>
      h _ (hmem _ _ s hs) _ (hmem _ _ s hs)).sub
      (continuousOn_turnAngle continuous_const (hc _ _) (fun _ _ => hw₀) (key hw))).add
      (continuousOn_turnAngle continuous_const (hc _ _) (fun _ _ => hu₀) (key hu))
  have hint : f '' Icc 0 1 ⊆ range fun k : ℤ => turnAngle u₀ w₀ + 2 * Real.pi * k := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 : (f s : Real.Angle) = turnAngle u₀ w₀ := by
      simp only [f, Real.Angle.coe_add, Real.Angle.coe_sub, coe_turnAngle, hne hu s hs, hne hw s hs,
        hu₀, hw₀, ne_eq, not_false_eq_true]
      abel
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
    exact ⟨k, by dsimp only; linarith⟩
  have h1 := (Set.countable_range _).isTotallyDisconnected _ hint (isPreconnected_Icc.image f hf)
    (mem_image_of_mem f (right_mem_Icc.2 zero_le_one))
    (mem_image_of_mem f (left_mem_Icc.2 zero_le_one))
  simp only [f, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, turnAngle_self, hu₀, hw₀,
    ne_eq, not_false_eq_true] at h1
  linarith

/-- In an open half-plane, given by a linear form, the exterior angle between two directions is the
difference of their angles with a third one. -/
theorem turnAngle_eq_sub {m u w : ℝ × ℝ} {a b : ℝ} (hm : 0 < a * m.1 + b * m.2)
    (hu : 0 < a * u.1 + b * u.2) (hw : 0 < a * w.1 + b * w.2) :
    turnAngle u w = turnAngle m w - turnAngle m u := by
  have hpos : ∀ v : ℝ × ℝ, 0 < a * v.1 + b * v.2 → ∀ x ∈ segment ℝ m v, 0 < a * x.1 + b * x.2 := by
    rintro v hv _ ⟨s, t, hs, ht, hst, rfl⟩
    have h1 : a * (s • m + t • v).1 + b * (s • m + t • v).2 =
        s * (a * m.1 + b * m.2) + t * (a * v.1 + b * v.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h1]
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      simpa [hst] using hv
    · positivity
  have h0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  rw [turnAngle_eq_add_sub (u₀ := m) (w₀ := m), turnAngle_self h0, zero_add]
  · intro h
    simpa using hpos u hu 0 h
  · rintro x hx y hy t ht rfl
    have h1 := hpos u hu x hx
    have h2 := hpos w hw _ hy
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
    nlinarith

end GlFoam
