/-
The product cylinder over the great circle of the three-sphere is locally flat.
-/
import Canon.Topology.Knot.Concordance.TopologicallySlice
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The product cylinder over the great circle

The great circle `γ z = (Re z, Im z, 0, 0)` of the unit sphere `S³` of `ℝ⁴` is the round unknot.
Its product cylinder `cyl (i, z, t) = (γ z, t)` in `S³ × [0, 1]` is a locally flat embedding
relative to the boundary `S³ × {0, 1}` (`GreatCircleCylinder.isLocallyFlatEmbedding_cyl`): the
charts are built from the stereographic projections from the two poles `± e₀` of the circle and,
in the interval direction, from the logarithm of the odds.
-/

namespace GreatCircleCylinder

open Set Topology

/-- The unit sphere `S³` of `ℝ⁴`. -/
abbrev S3 : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.sphere 0 1

/-- The `i`-th coordinate of a point of `S³`. -/
noncomputable def co (x : S3) (i : Fin 4) : ℝ := (x : EuclideanSpace ℝ (Fin 4)) i

/-- Each coordinate of `S³` is continuous. -/
lemma continuous_co (i : Fin 4) : Continuous fun x : S3 => co x i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- The coordinates of a point of `S³` have squares summing to one. -/
lemma co_sq (x : S3) : co x 0 ^ 2 + co x 1 ^ 2 + co x 2 ^ 2 + co x 3 ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
    Fin.sum_univ_four] at h
  simpa [co, Real.norm_eq_abs, sq_abs] using h

/-- Four reals with squares summing to one give a point of `S³`. -/
lemma mem_sphere_of {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    WithLp.toLp 2 ![a, b, c, d] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- The point `(a, b, c, d)` of `S³`, when `a² + b² + c² + d² = 1`. -/
noncomputable def mk4 (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : S3 :=
  ⟨WithLp.toLp 2 ![a, b, c, d], mem_sphere_of h⟩

/-- A map into `ℝ⁴` given by four continuous coordinates is continuous. -/
lemma continuous_vec4 {Y : Type*} [TopologicalSpace Y] {f₀ f₁ f₂ f₃ : Y → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous fun y => WithLp.toLp 2 ![f₀ y, f₁ y, f₂ y, f₃ y] := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simpa

/-- The point `(Re z, Im z, 0, 0)` of `S³`, for `z` on the unit circle. -/
noncomputable def γpt (z : Circle) : S3 :=
  mk4 (z : ℂ).re (z : ℂ).im 0 0 (by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    nlinarith)

/-- The great circle `γ z = (Re z, Im z, 0, 0)`, the round unknot as a one-component link. -/
noncomputable def γ : Fin 1 × Circle → S3 := fun p => γpt p.2

/-- The product cylinder `(i, z, t) ↦ (γ z, t)` over the great circle. -/
noncomputable def cyl : Fin 1 × Circle × unitInterval → S3 × unitInterval :=
  fun p => (γ (p.1, p.2.1), p.2.2)

/-- A point of `S³` whose last two coordinates vanish lies on the great circle. -/
lemma mem_range_γpt {x : S3} (h₂ : co x 2 = 0) (h₃ : co x 3 = 0) : x ∈ range γpt := by
  have hs := co_sq x
  rw [h₂, h₃] at hs
  have hw : (⟨co x 0, co x 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    have hn : ‖(⟨co x 0, co x 1⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    have h0 := norm_nonneg (⟨co x 0, co x 1⟩ : ℂ)
    nlinarith
  refine ⟨(⟨_, hw⟩ : Submonoid.unitSphere ℂ), Subtype.ext (PiLp.ext fun i => ?_)⟩
  fin_cases i
  · rfl
  · rfl
  · exact h₂.symm
  · exact h₃.symm

/-- A point of `S³ × [0, 1]` is on the cylinder exactly when its last two coordinates in `S³`
vanish. -/
lemma mem_range_cyl (p : S3 × unitInterval) :
    p ∈ range cyl ↔ co p.1 2 = 0 ∧ co p.1 3 = 0 := by
  constructor
  · rintro ⟨⟨i, z, t⟩, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₂, h₃⟩
    obtain ⟨z, hz⟩ := mem_range_γpt h₂ h₃
    exact ⟨(0, z, p.2), Prod.ext hz rfl⟩

/-- The great circle is continuous. -/
lemma continuous_γpt : Continuous γpt := by
  refine IsInducing.subtypeVal.continuous_iff.2 ?_
  exact continuous_vec4 (Complex.continuous_re.comp continuous_subtype_val)
    (Complex.continuous_im.comp continuous_subtype_val) continuous_const continuous_const

/-- The great circle is injective. -/
lemma γpt_injective : Function.Injective γpt := by
  intro z w h
  have h₀ : co (γpt z) 0 = co (γpt w) 0 := by rw [h]
  have h₁ : co (γpt z) 1 = co (γpt w) 1 := by rw [h]
  exact Circle.ext (Complex.ext h₀ h₁)

/-- The cylinder is injective. -/
lemma cyl_injective : Function.Injective cyl := by
  rintro ⟨i, z, t⟩ ⟨j, w, s⟩ h
  have h₁ : γpt z = γpt w := congrArg Prod.fst h
  have h₂ : t = s := congrArg Prod.snd h
  rw [Subsingleton.elim i j, γpt_injective h₁, h₂]

/-- The cylinder is a topological embedding: a continuous injection of a compact space into a
Hausdorff space. -/
lemma isEmbedding_cyl : IsEmbedding cyl :=
  (((continuous_γpt.comp (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)).isClosedEmbedding cyl_injective).isEmbedding

/-- The stereographic coordinate `x_j / (1 - σ x₀)` of `x ∈ S³`, projected from `σ e₀`. -/
noncomputable def st (σ : ℝ) (x : S3) (j : Fin 4) : ℝ := co x j / (1 - σ * co x 0)

/-- Off the pole `σ e₀` the denominator `1 - σ x₀` of the projection does not vanish. -/
lemma one_sub_ne {σ : ℝ} (hσ : σ ^ 2 = 1) {x : S3} (hx : co x 0 ≠ σ) :
    1 - σ * co x 0 ≠ 0 := by
  intro h
  apply hx
  calc co x 0 = σ ^ 2 * co x 0 := by rw [hσ, one_mul]
    _ = σ * (σ * co x 0) := by ring
    _ = σ := by rw [show σ * co x 0 = 1 by linarith, mul_one]

/-- The inverse stereographic projection from `σ e₀`:
`(a, b, c) ↦ (σ (s - 1), 2a, 2b, 2c) / (s + 1)` with `s = a² + b² + c²`. -/
noncomputable def stInv (σ : ℝ) (hσ : σ ^ 2 = 1) (a b c : ℝ) : S3 :=
  mk4 (σ * (a ^ 2 + b ^ 2 + c ^ 2 - 1) / (a ^ 2 + b ^ 2 + c ^ 2 + 1))
    (2 * a / (a ^ 2 + b ^ 2 + c ^ 2 + 1)) (2 * b / (a ^ 2 + b ^ 2 + c ^ 2 + 1))
    (2 * c / (a ^ 2 + b ^ 2 + c ^ 2 + 1)) (by
      have hs : a ^ 2 + b ^ 2 + c ^ 2 + 1 ≠ 0 := by positivity
      rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div,
        div_eq_one_iff_eq (pow_ne_zero 2 hs)]
      linear_combination (a ^ 2 + b ^ 2 + c ^ 2 - 1) ^ 2 * hσ)

/-- The inverse projection misses the pole `σ e₀`. -/
lemma stInv_ne {σ : ℝ} (hσ : σ ^ 2 = 1) (a b c : ℝ) : co (stInv σ hσ a b c) 0 ≠ σ := by
  intro h
  have hs : a ^ 2 + b ^ 2 + c ^ 2 + 1 ≠ 0 := by positivity
  change σ * (a ^ 2 + b ^ 2 + c ^ 2 - 1) / (a ^ 2 + b ^ 2 + c ^ 2 + 1) = σ at h
  rw [div_eq_iff hs] at h
  have h2 : 2 * σ = 0 := by linear_combination h.symm
  have h0 : σ = 0 := by linarith
  rw [h0] at hσ
  norm_num at hσ

/-- The denominator `1 - σ x₀` at the inverse projection of `(a, b, c)` is `2 / (s + 1)`. -/
lemma one_sub_stInv {σ : ℝ} (hσ : σ ^ 2 = 1) (a b c : ℝ) :
    1 - σ * co (stInv σ hσ a b c) 0 = 2 / (a ^ 2 + b ^ 2 + c ^ 2 + 1) := by
  have hs : a ^ 2 + b ^ 2 + c ^ 2 + 1 ≠ 0 := by positivity
  change 1 - σ * (σ * (a ^ 2 + b ^ 2 + c ^ 2 - 1) / (a ^ 2 + b ^ 2 + c ^ 2 + 1)) = _
  rw [← mul_div_assoc, ← mul_assoc, ← sq, hσ, one_mul, eq_div_iff hs, sub_mul,
    div_mul_cancel₀ _ hs]
  ring

/-- Projection after inverse projection, first coordinate. -/
lemma st_stInv₁ {σ : ℝ} (hσ : σ ^ 2 = 1) (a b c : ℝ) : st σ (stInv σ hσ a b c) 1 = a := by
  have hs : a ^ 2 + b ^ 2 + c ^ 2 + 1 ≠ 0 := by positivity
  rw [st, one_sub_stInv]
  change 2 * a / (a ^ 2 + b ^ 2 + c ^ 2 + 1) / (2 / (a ^ 2 + b ^ 2 + c ^ 2 + 1)) = a
  field_simp

/-- Projection after inverse projection, second coordinate. -/
lemma st_stInv₂ {σ : ℝ} (hσ : σ ^ 2 = 1) (a b c : ℝ) : st σ (stInv σ hσ a b c) 2 = b := by
  have hs : a ^ 2 + b ^ 2 + c ^ 2 + 1 ≠ 0 := by positivity
  rw [st, one_sub_stInv]
  change 2 * b / (a ^ 2 + b ^ 2 + c ^ 2 + 1) / (2 / (a ^ 2 + b ^ 2 + c ^ 2 + 1)) = b
  field_simp

/-- Projection after inverse projection, third coordinate. -/
lemma st_stInv₃ {σ : ℝ} (hσ : σ ^ 2 = 1) (a b c : ℝ) : st σ (stInv σ hσ a b c) 3 = c := by
  have hs : a ^ 2 + b ^ 2 + c ^ 2 + 1 ≠ 0 := by positivity
  rw [st, one_sub_stInv]
  change 2 * c / (a ^ 2 + b ^ 2 + c ^ 2 + 1) / (2 / (a ^ 2 + b ^ 2 + c ^ 2 + 1)) = c
  field_simp

/-- Inverse projection after projection is the identity off the pole. -/
lemma stInv_st {σ : ℝ} (hσ : σ ^ 2 = 1) {x : S3} (hx : co x 0 ≠ σ) :
    stInv σ hσ (st σ x 1) (st σ x 2) (st σ x 3) = x := by
  have hd := one_sub_ne hσ hx
  have hq := co_sq x
  have hs : st σ x 1 ^ 2 + st σ x 2 ^ 2 + st σ x 3 ^ 2 + 1 = 2 / (1 - σ * co x 0) := by
    simp only [st]
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div,
      div_add_one (pow_ne_zero 2 hd), div_eq_div_iff (pow_ne_zero 2 hd) hd]
    linear_combination (1 - σ * co x 0) * hq + (1 - σ * co x 0) * co x 0 ^ 2 * hσ
  have hs' : st σ x 1 ^ 2 + st σ x 2 ^ 2 + st σ x 3 ^ 2 = 2 / (1 - σ * co x 0) - 1 := by
    linarith
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · change σ * (st σ x 1 ^ 2 + st σ x 2 ^ 2 + st σ x 3 ^ 2 - 1) /
      (st σ x 1 ^ 2 + st σ x 2 ^ 2 + st σ x 3 ^ 2 + 1) = co x 0
    rw [hs', sub_add_cancel]
    field_simp
    linear_combination 2 * co x 0 * hσ
  · change 2 * st σ x 1 / (st σ x 1 ^ 2 + st σ x 2 ^ 2 + st σ x 3 ^ 2 + 1) = co x 1
    rw [hs, st]
    field_simp
  · change 2 * st σ x 2 / (st σ x 1 ^ 2 + st σ x 2 ^ 2 + st σ x 3 ^ 2 + 1) = co x 2
    rw [hs, st]
    field_simp
  · change 2 * st σ x 3 / (st σ x 1 ^ 2 + st σ x 2 ^ 2 + st σ x 3 ^ 2 + 1) = co x 3
    rw [hs, st]
    field_simp

/-- The projection is continuous along a continuous map that avoids the pole. -/
lemma continuous_st {σ : ℝ} (hσ : σ ^ 2 = 1) {Y : Type*} [TopologicalSpace Y] {f : Y → S3}
    (hf : Continuous f) (hne : ∀ y, co (f y) 0 ≠ σ) (j : Fin 4) :
    Continuous fun y => st σ (f y) j :=
  ((continuous_co j).comp hf).div
    (continuous_const.sub (continuous_const.mul ((continuous_co 0).comp hf)))
    fun y => one_sub_ne hσ (hne y)

/-- The inverse projection is continuous. -/
lemma continuous_stInv {σ : ℝ} (hσ : σ ^ 2 = 1) {Y : Type*} [TopologicalSpace Y]
    {f g h : Y → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun y => stInv σ hσ (f y) (g y) (h y) := by
  refine IsInducing.subtypeVal.continuous_iff.2 ?_
  have hs : Continuous fun y => f y ^ 2 + g y ^ 2 + h y ^ 2 + 1 := by fun_prop
  have hs0 : ∀ y, f y ^ 2 + g y ^ 2 + h y ^ 2 + 1 ≠ 0 := fun y => by positivity
  exact continuous_vec4 ((continuous_const.mul (by fun_prop)).div hs hs0)
    ((continuous_const.mul hf).div hs hs0) ((continuous_const.mul hg).div hs hs0)
    ((continuous_const.mul hh).div hs hs0)

/-- Every point of `S³` misses one of the two poles `± e₀`. -/
lemma exists_pole (x : S3) : ∃ σ : ℝ, σ ^ 2 = 1 ∧ co x 0 ≠ σ := by
  by_cases h : co x 0 = 1
  · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
  · exact ⟨1, by norm_num, h⟩

/-- The second coordinate of the inverse projection. -/
lemma co_stInv₂ {σ : ℝ} (hσ : σ ^ 2 = 1) (a b c : ℝ) :
    co (stInv σ hσ a b c) 2 = 2 * b / (a ^ 2 + b ^ 2 + c ^ 2 + 1) := rfl

/-- The third coordinate of the inverse projection. -/
lemma co_stInv₃ {σ : ℝ} (hσ : σ ^ 2 = 1) (a b c : ℝ) :
    co (stInv σ hσ a b c) 3 = 2 * c / (a ^ 2 + b ^ 2 + c ^ 2 + 1) := rfl

/-- The inverse projection of a point of the line `b = c = 0` lies on the great circle. -/
lemma stInv_mem {σ : ℝ} (hσ : σ ^ 2 = 1) (a : ℝ) :
    co (stInv σ hσ a 0 0) 2 = 0 ∧ co (stInv σ hσ a 0 0) 3 = 0 := by
  rw [co_stInv₂, co_stInv₃]
  simp

/-- The log-odds `log t - log (1 - t)`, a homeomorphism of `(0, 1)` onto `ℝ`. -/
noncomputable def lo (t : ℝ) : ℝ := Real.log t - Real.log (1 - t)

/-- The logistic function `1 / (1 + e^{-r})`, inverse to the log-odds. -/
noncomputable def sg (r : ℝ) : ℝ := 1 / (1 + Real.exp (-r))

/-- The logistic function is positive. -/
lemma sg_pos (r : ℝ) : 0 < sg r := by
  unfold sg
  positivity

/-- The logistic function is below one. -/
lemma sg_lt_one (r : ℝ) : sg r < 1 := by
  unfold sg
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-r)]

/-- The log-odds of the logistic function. -/
lemma lo_sg (r : ℝ) : lo (sg r) = r := by
  have hA : 1 + Real.exp (-r) ≠ 0 := by positivity
  have hB : Real.exp (-r) ≠ 0 := (Real.exp_pos (-r)).ne'
  have h1 : 1 - sg r = Real.exp (-r) / (1 + Real.exp (-r)) := by
    rw [sg, eq_div_iff hA, sub_mul, div_mul_cancel₀ _ hA]
    ring
  rw [lo, h1, sg, Real.log_div one_ne_zero hA, Real.log_div hB hA, Real.log_one, Real.log_exp]
  ring

/-- The logistic function of the log-odds, on `(0, 1)`. -/
lemma sg_lo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : sg (lo t) = t := by
  rw [sg, lo, neg_sub, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log h0]
  field_simp
  ring

/-- The log-odds is continuous along a continuous map into `(0, 1)`. -/
lemma continuous_lo {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} (hf : Continuous f)
    (h0 : ∀ y, 0 < f y) (h1 : ∀ y, f y < 1) : Continuous fun y => lo (f y) :=
  (hf.log fun y => (h0 y).ne').sub
    ((continuous_const.sub hf).log fun y => (sub_pos.2 (h1 y)).ne')

/-- The logistic function is continuous. -/
lemma continuous_sg : Continuous sg :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    fun r => by positivity

/-- The time coordinate of `S³ × [0, 1]` is continuous. -/
lemma continuous_t : Continuous fun p : S3 × unitInterval => (p.2 : ℝ) :=
  continuous_subtype_val.comp continuous_snd

/-- The first coordinate in `S³` of a point of `S³ × [0, 1]` is continuous. -/
lemma continuous_x₀ : Continuous fun p : S3 × unitInterval => co p.1 0 :=
  (continuous_co 0).comp continuous_fst

/-- A coordinate of `ℝ⁴` is continuous. -/
lemma continuous_v (i : Fin 4) : Continuous fun v : EuclideanSpace ℝ (Fin 4) => v i :=
  PiLp.continuous_apply 2 _ i

/-- The open set `{x₀ ≠ σ} × (0, 1)` of `S³ × [0, 1]`. -/
def Uint (σ : ℝ) : Set (S3 × unitInterval) :=
  {p | co p.1 0 ≠ σ ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}

/-- The set `{x₀ ≠ σ} × (0, 1)` is open. -/
lemma isOpen_Uint (σ : ℝ) : IsOpen (Uint σ) :=
  (isOpen_ne_fun continuous_x₀ continuous_const).inter
    ((isOpen_lt continuous_const continuous_t).inter (isOpen_lt continuous_t continuous_const))

/-- The chart of `{x₀ ≠ σ} × (0, 1)` onto `ℝ⁴`: `(x, t) ↦ (a, lo t, b, c)` with `(a, b, c)` the
projection of `x` from `σ e₀`. -/
noncomputable def hint (σ : ℝ) (hσ : σ ^ 2 = 1) : Uint σ ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun u := WithLp.toLp 2 ![st σ u.1.1 1, lo u.1.2, st σ u.1.1 2, st σ u.1.1 3]
  invFun v := ⟨(stInv σ hσ (v 0) (v 2) (v 3), ⟨sg (v 1), (sg_pos _).le, (sg_lt_one _).le⟩),
    stInv_ne hσ _ _ _, sg_pos _, sg_lt_one _⟩
  left_inv u := by
    obtain ⟨⟨x, t⟩, hx, ht0, ht1⟩ := u
    exact Subtype.ext (Prod.ext (stInv_st hσ hx) (Subtype.ext (sg_lo ht0 ht1)))
  right_inv v := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact st_stInv₁ hσ _ _ _
    · exact lo_sg _
    · exact st_stInv₂ hσ _ _ _
    · exact st_stInv₃ hσ _ _ _
  continuous_toFun := by
    have hf : Continuous fun u : Uint σ => (u : S3 × unitInterval).1 :=
      continuous_fst.comp continuous_subtype_val
    have hne : ∀ u : Uint σ, co (u : S3 × unitInterval).1 0 ≠ σ := fun u => u.2.1
    exact continuous_vec4 (continuous_st hσ hf hne 1)
      (continuous_lo (continuous_t.comp continuous_subtype_val) (fun u => u.2.2.1)
        (fun u => u.2.2.2))
      (continuous_st hσ hf hne 2) (continuous_st hσ hf hne 3)
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.prodMk
      (continuous_stInv hσ (continuous_v 0) (continuous_v 2) (continuous_v 3))
      (Continuous.subtype_mk (continuous_sg.comp (continuous_v 1)) _)) _

/-- The interior chart carries the cylinder onto the plane `v₂ = v₃ = 0`. -/
lemma hint_image (σ : ℝ) (hσ : σ ^ 2 = 1) :
    hint σ hσ '' {u | (u : S3 × unitInterval) ∈ range cyl} = {v | v 2 = 0 ∧ v 3 = 0} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_ofPred_eq, mem_range_cyl] at hu
    refine ⟨?_, ?_⟩
    · show st σ (u : S3 × unitInterval).1 2 = 0
      rw [st, hu.1, zero_div]
    · show st σ (u : S3 × unitInterval).1 3 = 0
      rw [st, hu.2, zero_div]
  · rintro ⟨h₂, h₃⟩
    refine ⟨(hint σ hσ).symm v, ?_, (hint σ hσ).apply_symm_apply v⟩
    rw [mem_ofPred_eq, mem_range_cyl]
    show co (stInv σ hσ (v 0) (v 2) (v 3)) 2 = 0 ∧ co (stInv σ hσ (v 0) (v 2) (v 3)) 3 = 0
    rw [h₂, h₃]
    exact stInv_mem hσ _

/-- The open set `{x₀ ≠ σ} × [0, 1)` of `S³ × [0, 1]`. -/
def U₀ (σ : ℝ) : Set (S3 × unitInterval) := {p | co p.1 0 ≠ σ ∧ (p.2 : ℝ) < 1}

/-- The set `{x₀ ≠ σ} × [0, 1)` is open. -/
lemma isOpen_U₀ (σ : ℝ) : IsOpen (U₀ σ) :=
  (isOpen_ne_fun continuous_x₀ continuous_const).inter (isOpen_lt continuous_t continuous_const)

/-- The chart of `{x₀ ≠ σ} × [0, 1)` onto the half-space: `(x, t) ↦ (a, b, c, t / (1 - t))`. -/
noncomputable def h₀ (σ : ℝ) (hσ : σ ^ 2 = 1) :
    U₀ σ ≃ₜ {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} where
  toFun u := ⟨WithLp.toLp 2 ![st σ u.1.1 1, st σ u.1.1 2, st σ u.1.1 3,
      (u.1.2 : ℝ) / (1 - u.1.2)], div_nonneg (unitInterval.nonneg _) (sub_pos.2 u.2.2).le⟩
  invFun v := ⟨(stInv σ hσ (v.1 0) (v.1 1) (v.1 2),
      ⟨v.1 3 / (1 + v.1 3), div_nonneg v.2 (by linarith [v.2]),
        (div_le_one (by linarith [v.2])).2 (by linarith)⟩),
    stInv_ne hσ _ _ _, (div_lt_one (by linarith [v.2])).2 (by linarith)⟩
  left_inv u := by
    obtain ⟨⟨x, t⟩, hx, ht⟩ := u
    have ht' : (t : ℝ) < 1 := ht
    have hd : 1 - (t : ℝ) ≠ 0 := (sub_pos.2 ht').ne'
    refine Subtype.ext (Prod.ext (stInv_st hσ hx) (Subtype.ext ?_))
    show (t : ℝ) / (1 - t) / (1 + (t : ℝ) / (1 - t)) = t
    field_simp
    ring
  right_inv v := by
    have hw : 0 < 1 + v.1 3 := by linarith [v.2]
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact st_stInv₁ hσ _ _ _
    · exact st_stInv₂ hσ _ _ _
    · exact st_stInv₃ hσ _ _ _
    · show v.1 3 / (1 + v.1 3) / (1 - v.1 3 / (1 + v.1 3)) = v.1 3
      field_simp
      ring
  continuous_toFun := by
    have hf : Continuous fun u : U₀ σ => (u : S3 × unitInterval).1 :=
      continuous_fst.comp continuous_subtype_val
    have hne : ∀ u : U₀ σ, co (u : S3 × unitInterval).1 0 ≠ σ := fun u => u.2.1
    have ht := continuous_t.comp (continuous_subtype_val (p := fun p => p ∈ U₀ σ))
    exact Continuous.subtype_mk (continuous_vec4 (continuous_st hσ hf hne 1)
      (continuous_st hσ hf hne 2) (continuous_st hσ hf hne 3)
      (ht.div (continuous_const.sub ht) fun u => (sub_pos.2 u.2.2).ne')) _
  continuous_invFun := by
    have hc : ∀ i, Continuous fun v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} => v.1 i :=
      fun i => (continuous_v i).comp continuous_subtype_val
    exact Continuous.subtype_mk (Continuous.prodMk (continuous_stInv hσ (hc 0) (hc 1) (hc 2))
      (Continuous.subtype_mk ((hc 3).div (continuous_const.add (hc 3))
        fun v => (add_pos_of_pos_of_nonneg one_pos v.2).ne') _)) _

/-- The chart at `t = 0` carries the cylinder onto the surface `v₁ = v₂ = 0`. -/
lemma h₀_image (σ : ℝ) (hσ : σ ^ 2 = 1) :
    h₀ σ hσ '' {u | (u : S3 × unitInterval) ∈ range cyl} = {v | v.1 1 = 0 ∧ v.1 2 = 0} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_ofPred_eq, mem_range_cyl] at hu
    refine ⟨?_, ?_⟩
    · show st σ (u : S3 × unitInterval).1 2 = 0
      rw [st, hu.1, zero_div]
    · show st σ (u : S3 × unitInterval).1 3 = 0
      rw [st, hu.2, zero_div]
  · rintro ⟨h₁, h₂⟩
    refine ⟨(h₀ σ hσ).symm v, ?_, (h₀ σ hσ).apply_symm_apply v⟩
    rw [mem_ofPred_eq, mem_range_cyl]
    show co (stInv σ hσ (v.1 0) (v.1 1) (v.1 2)) 2 = 0 ∧
      co (stInv σ hσ (v.1 0) (v.1 1) (v.1 2)) 3 = 0
    rw [h₁, h₂]
    exact stInv_mem hσ _

/-- The chart at `t = 0` carries the boundary `S³ × {0, 1}` onto the hyperplane `v₃ = 0`. -/
lemma h₀_boundary (σ : ℝ) (hσ : σ ^ 2 = 1) :
    h₀ σ hσ '' {u | (u : S3 × unitInterval) ∈ {x : S3 × unitInterval | x.2 = 0 ∨ x.2 = 1}} =
      {v | v.1 3 = 0} := by
  ext v
  constructor
  · rintro ⟨⟨⟨x, t⟩, hx, ht⟩, hB, rfl⟩
    have ht' : (t : ℝ) < 1 := ht
    show (t : ℝ) / (1 - t) = 0
    rcases hB with h | h
    · have h' : (t : ℝ) = 0 := congrArg Subtype.val h
      rw [h', zero_div]
    · have h' : (t : ℝ) = 1 := congrArg Subtype.val h
      linarith
  · intro hv
    have hv' : v.1 3 = 0 := hv
    refine ⟨(h₀ σ hσ).symm v, Or.inl (Subtype.ext ?_), (h₀ σ hσ).apply_symm_apply v⟩
    show v.1 3 / (1 + v.1 3) = 0
    rw [hv', zero_div]

/-- The open set `{x₀ ≠ σ} × (0, 1]` of `S³ × [0, 1]`. -/
def U₁ (σ : ℝ) : Set (S3 × unitInterval) := {p | co p.1 0 ≠ σ ∧ 0 < (p.2 : ℝ)}

/-- The set `{x₀ ≠ σ} × (0, 1]` is open. -/
lemma isOpen_U₁ (σ : ℝ) : IsOpen (U₁ σ) :=
  (isOpen_ne_fun continuous_x₀ continuous_const).inter (isOpen_lt continuous_const continuous_t)

/-- The chart of `{x₀ ≠ σ} × (0, 1]` onto the half-space: `(x, t) ↦ (a, b, c, (1 - t) / t)`. -/
noncomputable def h₁ (σ : ℝ) (hσ : σ ^ 2 = 1) :
    U₁ σ ≃ₜ {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} where
  toFun u := ⟨WithLp.toLp 2 ![st σ u.1.1 1, st σ u.1.1 2, st σ u.1.1 3,
      (1 - (u.1.2 : ℝ)) / u.1.2], div_nonneg (sub_nonneg.2 (unitInterval.le_one _)) u.2.2.le⟩
  invFun v := ⟨(stInv σ hσ (v.1 0) (v.1 1) (v.1 2),
      ⟨1 / (1 + v.1 3), div_nonneg zero_le_one (by linarith [v.2]),
        (div_le_one (by linarith [v.2])).2 (by linarith [v.2])⟩),
    stInv_ne hσ _ _ _, div_pos one_pos (by linarith [v.2])⟩
  left_inv u := by
    obtain ⟨⟨x, t⟩, hx, ht⟩ := u
    have ht' : 0 < (t : ℝ) := ht
    refine Subtype.ext (Prod.ext (stInv_st hσ hx) (Subtype.ext ?_))
    show 1 / (1 + (1 - (t : ℝ)) / t) = t
    field_simp
    ring
  right_inv v := by
    have hw : 0 < 1 + v.1 3 := by linarith [v.2]
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact st_stInv₁ hσ _ _ _
    · exact st_stInv₂ hσ _ _ _
    · exact st_stInv₃ hσ _ _ _
    · show (1 - 1 / (1 + v.1 3)) / (1 / (1 + v.1 3)) = v.1 3
      field_simp
      ring
  continuous_toFun := by
    have hf : Continuous fun u : U₁ σ => (u : S3 × unitInterval).1 :=
      continuous_fst.comp continuous_subtype_val
    have hne : ∀ u : U₁ σ, co (u : S3 × unitInterval).1 0 ≠ σ := fun u => u.2.1
    have ht := continuous_t.comp (continuous_subtype_val (p := fun p => p ∈ U₁ σ))
    exact Continuous.subtype_mk (continuous_vec4 (continuous_st hσ hf hne 1)
      (continuous_st hσ hf hne 2) (continuous_st hσ hf hne 3)
      ((continuous_const.sub ht).div ht fun u => u.2.2.ne')) _
  continuous_invFun := by
    have hc : ∀ i, Continuous fun v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} => v.1 i :=
      fun i => (continuous_v i).comp continuous_subtype_val
    exact Continuous.subtype_mk (Continuous.prodMk (continuous_stInv hσ (hc 0) (hc 1) (hc 2))
      (Continuous.subtype_mk (continuous_const.div (continuous_const.add (hc 3))
        fun v => (add_pos_of_pos_of_nonneg one_pos v.2).ne') _)) _

/-- The chart at `t = 1` carries the cylinder onto the surface `v₁ = v₂ = 0`. -/
lemma h₁_image (σ : ℝ) (hσ : σ ^ 2 = 1) :
    h₁ σ hσ '' {u | (u : S3 × unitInterval) ∈ range cyl} = {v | v.1 1 = 0 ∧ v.1 2 = 0} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_ofPred_eq, mem_range_cyl] at hu
    refine ⟨?_, ?_⟩
    · show st σ (u : S3 × unitInterval).1 2 = 0
      rw [st, hu.1, zero_div]
    · show st σ (u : S3 × unitInterval).1 3 = 0
      rw [st, hu.2, zero_div]
  · rintro ⟨hb, hc⟩
    refine ⟨(h₁ σ hσ).symm v, ?_, (h₁ σ hσ).apply_symm_apply v⟩
    rw [mem_ofPred_eq, mem_range_cyl]
    show co (stInv σ hσ (v.1 0) (v.1 1) (v.1 2)) 2 = 0 ∧
      co (stInv σ hσ (v.1 0) (v.1 1) (v.1 2)) 3 = 0
    rw [hb, hc]
    exact stInv_mem hσ _

/-- The chart at `t = 1` carries the boundary `S³ × {0, 1}` onto the hyperplane `v₃ = 0`. -/
lemma h₁_boundary (σ : ℝ) (hσ : σ ^ 2 = 1) :
    h₁ σ hσ '' {u | (u : S3 × unitInterval) ∈ {x : S3 × unitInterval | x.2 = 0 ∨ x.2 = 1}} =
      {v | v.1 3 = 0} := by
  ext v
  constructor
  · rintro ⟨⟨⟨x, t⟩, hx, ht⟩, hB, rfl⟩
    have ht' : 0 < (t : ℝ) := ht
    show (1 - (t : ℝ)) / t = 0
    rcases hB with h | h
    · have h' : (t : ℝ) = 0 := congrArg Subtype.val h
      linarith
    · have h' : (t : ℝ) = 1 := congrArg Subtype.val h
      rw [h', sub_self, zero_div]
  · intro hv
    have hv' : v.1 3 = 0 := hv
    refine ⟨(h₁ σ hσ).symm v, Or.inr (Subtype.ext ?_), (h₁ σ hσ).apply_symm_apply v⟩
    show 1 / (1 + v.1 3) = 1
    rw [hv', add_zero, div_one]

/-- The product cylinder over the great circle is a locally flat embedding of `S¹ × [0, 1]` in
`S³ × [0, 1]`, relative to the boundary `S³ × {0, 1}`. -/
theorem isLocallyFlatEmbedding_cyl :
    IsLocallyFlatEmbedding {x : S3 × unitInterval | x.2 = 0 ∨ x.2 = 1} cyl := by
  refine ⟨isEmbedding_cyl, ?_⟩
  rintro p -
  obtain ⟨σ, hσ, hne⟩ := exists_pole p.1
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have h0 : 0 < (p.2 : ℝ) := lt_of_le_of_ne (unitInterval.nonneg _)
      fun h => hp (Or.inl (Subtype.ext h.symm))
    have h1 : (p.2 : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one _)
      fun h => hp (Or.inr (Subtype.ext h))
    exact ⟨Uint σ, isOpen_Uint σ, ⟨hne, h0, h1⟩, hint σ hσ, hint_image σ hσ⟩
  · rcases hp with h | h
    · have h1 : (p.2 : ℝ) < 1 := by
        rw [h]
        norm_num
      exact ⟨U₀ σ, isOpen_U₀ σ, ⟨hne, h1⟩, h₀ σ hσ, h₀_image σ hσ, h₀_boundary σ hσ⟩
    · have h0 : 0 < (p.2 : ℝ) := by
        rw [h]
        norm_num
      exact ⟨U₁ σ, isOpen_U₁ σ, ⟨hne, h0⟩, h₁ σ hσ, h₁_image σ hσ, h₁_boundary σ hσ⟩

/-- The link of the example is not degenerate: it is injective, so a genuine knot, and it takes
two different values, `γ 1 = (1, 0, 0, 0)` and `γ (-1) = (-1, 0, 0, 0)`. -/
theorem γ_nondegenerate : Function.Injective γ ∧ γ (0, 1) ≠ γ (0, -1) := by
  refine ⟨fun p q h => Prod.ext (Subsingleton.elim _ _) (γpt_injective h), fun h => ?_⟩
  exact Circle.neg_ne_self 1 (γpt_injective h).symm

end GreatCircleCylinder
