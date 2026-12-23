/-
The part of a four-manifold in which a tube joins two holes.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutCylinder

/-!
# Tubes

Two holes of the cylinder over a cut three-manifold are joined by a tube.  The result contains the
cylinder over the closed three-manifold `N` with one hole.  It lies in the product of the circle and
`N`: over the half circle this is the cylinder, and over the other half only the part next to one
fibre of the map `E` to the circle remains.

## Main definitions

* `FurtherProofs.PropertyP.holeFunction`: a function which vanishes at a hole.
* `FurtherProofs.PropertyP.tubeRegion`: the part of the product.
* `FurtherProofs.PropertyP.tubeLabel`: the functions whose square roots define the covering.

## Main results

* `FurtherProofs.PropertyP.holeFunction_exp`: the function in polar coordinates.
* `FurtherProofs.PropertyP.isPreconnected_tubeRegion`: the part is connected.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function which on the unit circle vanishes for `t = 0` and `e = 1` only. -/
def holeFunction (t : ℝ) (e : ℂ) : ℂ := (1 - t) - (1 + t) * e

/-- On the circle the function has, up to a square root of `e`, the coordinates `t * cos (φ / 2)`
and `sin (φ / 2)`. -/
theorem holeFunction_exp (t φ : ℝ) : holeFunction t (Complex.exp (φ * Complex.I)) =
    -2 * Complex.exp (φ / 2 * Complex.I) * ⟨t * Real.cos (φ / 2), Real.sin (φ / 2)⟩ := by
  have h1 : (⟨t * Real.cos (φ / 2), Real.sin (φ / 2)⟩ : ℂ) =
      t * Complex.cos (φ / 2) + Complex.sin (φ / 2) * Complex.I := by
    rw [Complex.mk_eq_add_mul_I]
    push_cast
    rfl
  have h2 : Complex.exp (φ * Complex.I) = Complex.exp (φ / 2 * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (φ / 2 * Complex.I) * Complex.exp (-(φ / 2) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [h1, h2, holeFunction, Complex.cos, Complex.sin]
  linear_combination ((t : ℂ) - 1) * h3 + Complex.exp (φ / 2 * Complex.I) *
    (Complex.exp (-(φ / 2) * Complex.I) - Complex.exp (φ / 2 * Complex.I)) * Complex.I_sq

theorem im_holeFunction_exp (t φ : ℝ) :
    (holeFunction t (Complex.exp (φ * Complex.I))).im = -((1 + t) * Real.sin φ) := by
  rw [holeFunction, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]


section Region

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b E : N → ℂ}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem stackHole_singleton (p : ℝ × N) :
    stackHole [(0, E)] p = holeFunction p.1 (E p.2) := by simp [stackHole, holeFunction]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem stackHole_pair (F : N → ℂ) (p : ℝ × N) :
    stackHole [(0, E), (0, F)] p = holeFunction p.1 (E p.2) * holeFunction p.1 (F p.2) := by
  simp [stackHole, holeFunction]

theorem contMDiff_tubeHole (hE : IsCircleMap E) : ContMDiff ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
    fun p : Circle × N => holeFunction (p.1 : ℂ).im (E p.2) := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞
      fun p : Circle × N => ((p.1 : ℂ).im, p.2) :=
    ((Complex.imCLM.contDiff.contMDiff.comp contMDiff_circle_coe).comp contMDiff_fst).prodMk
      contMDiff_snd
  refine ((contMDiff_stackHole (L := [(0, E)]) (by simpa using hE)).comp h1).congr fun p => ?_
  exact (stackHole_singleton (E := E) ((p.1 : ℂ).im, p.2)).symm

/-- The half cylinder over `N`, together with the product of the circle and the part of `N` next to
the angle `-2 * δ`, without the hole at the angle `0`. -/
def tubeRegion (hE : IsCircleMap E) (δ : ℝ) : Opens (Circle × N) where
  carrier := {p | (0 < (p.1 : ℂ).re ∨
    Real.cos (δ / 4) < (E p.2 * Complex.exp (2 * δ * Complex.I)).re) ∧
      holeFunction (p.1 : ℂ).im (E p.2) ≠ 0}
  is_open' := by
    refine ((isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_fst))).union (isOpen_lt continuous_const
        (Complex.continuous_re.comp ((hE.contMDiff.continuous.comp continuous_snd).mul
          continuous_const)))).inter ?_
    exact isOpen_ne_fun (contMDiff_tubeHole hE).continuous continuous_const

/-- The functions whose square roots define the covering. -/
def tubeLabel (a b E : N → ℂ) : Fin 2 → Circle × N → ℂ :=
  ![fun p => a p.2 * holeFunction (p.1 : ℂ).im (E p.2) * p.1, fun p => b p.2]

theorem isLabelling_tube (H : IsStack a b [(0, E)]) (δ : ℝ) :
    IsLabelling ((𝓡 1).prod (𝓡 3)) (tubeLabel a b E) (tubeRegion H.isCircleMap δ) where
  contMDiffOn := by
    refine Fin.forall_fin_two.2 ⟨?_, (H.right.contMDiff.comp contMDiff_snd).contMDiffOn⟩
    exact contMDiffOn_complex_mul (contMDiffOn_complex_mul
      (H.left.contMDiff.comp contMDiff_snd).contMDiffOn
        (contMDiff_tubeHole H.isCircleMap).contMDiffOn)
          (contMDiff_circle_coe.comp contMDiff_fst).contMDiffOn
  ne_zero := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p _ => ?_⟩
    · refine mul_ne_zero (mul_ne_zero ?_ hp.2) (Circle.coe_ne_zero _)
      exact norm_ne_zero_iff.1 (H.left.norm_eq_one p.2 ▸ one_ne_zero)
    · exact norm_ne_zero_iff.1 (H.right.norm_eq_one p.2 ▸ one_ne_zero)

theorem finrank_tube : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4 := by
  simp

/-- The region is connected. -/
theorem isPreconnected_tubeRegion [ConnectedSpace N] (hE : IsCircleMap E) {δ : ℝ}
    (hδ : δ ∈ Ioo 0 1) (h : ∃ y, E y ≠ 1) : IsPreconnected (tubeRegion hE δ : Set (Circle × N)) := by
  obtain ⟨y₁, hy₁⟩ := h
  have h0 : ∀ {t : ℝ} {y}, holeFunction t (E y) = 0 → t = 0 ∧ E y = 1 := fun {t y} h => by
    have h1 : t = 0 := eq_of_hole_eq_zero (c := 0) (hE.norm_eq_one y) (by simpa [holeFunction] using h)
    rw [h1] at h
    simp [holeFunction, sub_eq_zero] at h
    exact ⟨h1, h.symm⟩
  have hne : ∀ y, Real.cos (δ / 4) < (E y * Complex.exp (2 * δ * Complex.I)).re → E y ≠ 1 := by
    intro y hy h1
    have h2 : (E y * Complex.exp (2 * δ * Complex.I)).re = Real.cos (2 * δ) := by
      rw [h1, one_mul]
      exact_mod_cast Complex.exp_ofReal_mul_I_re (2 * δ)
    rw [h2] at hy
    exact hy.not_gt (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hδ.1])
      (by linarith [hδ.2, Real.two_le_pi]) (by linarith [hδ.1]))
  have hr : IsPreconnected {z : Circle | 0 < (z : ℂ).re} := by
    have h1 : {z : Circle | 0 < (z : ℂ).re} = Circle.exp '' Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      ext z
      constructor
      · intro hz
        exact ⟨Complex.arg z, abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)),
          Circle.exp_arg z⟩
      · rintro ⟨t, ht, rfl⟩
        show 0 < (Circle.exp t : ℂ).re
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo ht
    rw [h1]
    exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn
  have hc : IsPreconnected (univ : Set Circle) := by
    rw [← Circle.exp_surjective.range_eq]
    exact isPreconnected_range Circle.exp.continuous
  have hs : ∀ z : Circle, IsPreconnected (({z} : Set Circle) ×ˢ (univ : Set N)) := fun z =>
    isPreconnected_singleton.prod isPreconnected_univ
  set z₀ : Circle := Circle.exp (Real.pi / 4)
  have hz₀ : 0 < (z₀ : ℂ).re ∧ (z₀ : ℂ).im ≠ 0 := by
    simp only [z₀, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    constructor <;> positivity
  have hm : ∀ z : Circle, 0 < (z : ℂ).re → (z : ℂ).im ≠ 0 →
      ({z} : Set Circle) ×ˢ (univ : Set N) ⊆ tubeRegion hE δ := by
    rintro z hz hz' ⟨_, y⟩ ⟨rfl, -⟩
    exact ⟨Or.inl hz, fun h => hz' (h0 h).1⟩
  have hm' : ∀ y, E y ≠ 1 → {z : Circle | 0 < (z : ℂ).re} ×ˢ ({y} : Set N) ⊆ tubeRegion hE δ := by
    rintro y hy ⟨z, _⟩ ⟨hz, rfl⟩
    exact ⟨Or.inl hz, fun h => hy (h0 h).2⟩
  have hu : ∀ (y : N) {A : Set Circle}, IsPreconnected A → z₀ ∈ A →
      IsPreconnected (({z₀} : Set Circle) ×ˢ (univ : Set N) ∪ A ×ˢ {y}) := fun y A hA hz =>
    IsPreconnected.union (z₀, y) (mk_mem_prod rfl trivial) (mk_mem_prod hz rfl) (hs z₀)
      (hA.prod isPreconnected_singleton)
  refine isPreconnected_of_forall (z₀, y₁) ?_
  rintro ⟨z, y⟩ hp
  by_cases hz : 0 < (z : ℂ).re
  · by_cases hy : E y = 1
    · have hz' : (z : ℂ).im ≠ 0 := fun h => hp.2 (by simp [holeFunction, h, hy])
      exact ⟨_, union_subset (union_subset (hm _ hz₀.1 hz₀.2) (hm' _ hy₁)) (hm _ hz hz'),
        Or.inl (Or.inl (mk_mem_prod rfl trivial)), Or.inr (mk_mem_prod rfl trivial),
          IsPreconnected.union (z, y₁) (Or.inr (mk_mem_prod hz rfl)) (mk_mem_prod rfl trivial)
            (hu y₁ hr hz₀.1) (hs z)⟩
    · exact ⟨_, union_subset (hm _ hz₀.1 hz₀.2) (hm' _ hy), Or.inl (mk_mem_prod rfl trivial),
        Or.inr (mk_mem_prod hz rfl), hu y hr hz₀.1⟩
  · have hy := hp.1.resolve_left hz
    refine ⟨{z₀} ×ˢ univ ∪ univ ×ˢ {y}, union_subset (hm _ hz₀.1 hz₀.2) ?_,
      Or.inl (mk_mem_prod rfl trivial), Or.inr (mk_mem_prod trivial rfl), hu y hc trivial⟩
    rintro ⟨z, _⟩ ⟨-, rfl⟩
    exact ⟨Or.inr hy, fun h => hne _ hy (h0 h).2⟩

end Region

end FurtherProofs.PropertyP
