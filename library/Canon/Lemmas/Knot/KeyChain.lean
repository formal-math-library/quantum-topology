/-
Circles and discs in the 3-sphere about the great circle `z₁ = 0`.
-/
import Canon.Lemmas.Knot.SphereStretch
import Canon.Lemmas.Manifold3.SeifertProduct

/-!
# The circles `z₂ = c` of the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with complex coordinates `z₁ = x₀ + i x₁` and
`z₂ = x₂ + i x₃`.  For a real number `c` with `c² < 1` the points with `z₂ = c` form a circle
that goes once around the great circle `z₁ = 0`.

* `Knot.tilt_image_greatCircle_snd`, `Knot.tilt_image_axes`: rotations carry the great circle
  `z₂ = 0` onto the great circle `z₁ = 0`, and the two of them onto the great circles
  `z₂ = z₁` and `z₂ = -z₁`.
* `Knot.exists_isEmbedding_range_eq_setOf_snd_eq`: the circle `z₂ = c` is a simple closed curve.
* `Knot.exists_circles_iUnion_range_eq`: the great circle `z₁ = 0` and the circles
  `z₂ = j / (j + 1)`, `j < n`, are `n + 1` disjoint simple closed curves.
* `Knot.exists_disc_setOf_snd_eq`: the circle `z₂ = c` bounds a disc that meets the great circle
  `z₁ = 0` in one point, and on which `Re z₂ = c`.
* `Knot.nonempty_homeomorph_compl_greatCircle_union_circles`,
  `Knot.nonempty_seifertFibration_compl_greatCircle_union_circles`: the complement of the great
  circle `z₁ = 0` and of the circles `z₂ = j / (j + 1)`, `j < n`, is the product of a punctured
  open disc with the circle, and it admits a Seifert fibration.
-/

namespace Knot

open Topology

/-! ### Rotations of the coordinate circles -/

/-- A homeomorphism carries a set `A` onto a set `B` as soon as its values lie in `B` exactly at
the points of `A`. -/
theorem image_eq_of_forall_mem_iff {M : Type*} [TopologicalSpace M] (e : M ≃ₜ M) {A B : Set M}
    (h : ∀ x, e x ∈ B ↔ x ∈ A) : e '' A = B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).2 hx
  · intro hy
    refine ⟨e.symm y, (h _).1 ?_, e.apply_symm_apply y⟩
    rw [e.apply_symm_apply]
    exact hy

/-- The rotation by the angle `π/2` carries the great circle `z₂ = 0` of the 3-sphere onto the
great circle `z₁ = 0`. -/
theorem tilt_image_greatCircle_snd :
    tilt (Real.pi / 2) '' {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = 0 ∧ x.1 3 = 0} = {x | x.1 0 = 0 ∧ x.1 1 = 0} := by
  apply image_eq_of_forall_mem_iff
  intro x
  show (tiltFun (Real.pi / 2) x).1 0 = 0 ∧ (tiltFun (Real.pi / 2) x).1 1 = 0 ↔
    x.1 2 = 0 ∧ x.1 3 = 0
  simp [tiltFun]

/-- The rotation by the angle `π/4` carries the union of the great circles `z₁ = 0` and `z₂ = 0`
of the 3-sphere onto the union of the great circles `z₂ = z₁` and `z₂ = -z₁`. -/
theorem tilt_image_axes :
    tilt (Real.pi / 4) '' ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | x.1 2 = 0 ∧ x.1 3 = 0}) =
      {x | (x.1 2 = x.1 0 ∧ x.1 3 = x.1 1) ∨ (x.1 2 = -x.1 0 ∧ x.1 3 = -x.1 1)} := by
  apply image_eq_of_forall_mem_iff
  intro x
  have hc : (0 : ℝ) < √2 / 2 := by positivity
  show ((tiltFun (Real.pi / 4) x).1 2 = (tiltFun (Real.pi / 4) x).1 0 ∧
      (tiltFun (Real.pi / 4) x).1 3 = (tiltFun (Real.pi / 4) x).1 1) ∨
    ((tiltFun (Real.pi / 4) x).1 2 = -(tiltFun (Real.pi / 4) x).1 0 ∧
      (tiltFun (Real.pi / 4) x).1 3 = -(tiltFun (Real.pi / 4) x).1 1) ↔
    (x.1 0 = 0 ∧ x.1 1 = 0) ∨ (x.1 2 = 0 ∧ x.1 3 = 0)
  simp only [tiltFun, sphereMk_apply_zero, sphereMk_apply_one, sphereMk_apply_two,
    sphereMk_apply_three, Real.cos_pi_div_four, Real.sin_pi_div_four]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by rw [h1]; ring, by rw [h2]; ring⟩
    · exact Or.inl ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-! ### The circles `z₂ = c` -/

/-- The great circle `z₁ = 0` of the 3-sphere is a simple closed curve: it is the image of the
embedding `u ↦ (0, u)` of the unit circle. -/
theorem exists_isEmbedding_range_eq_greatCircle_snd :
    ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding γ ∧ Set.range γ = {x | x.1 0 = 0 ∧ x.1 1 = 0} := by
  have h01 : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  refine ⟨fun u => roundMap 0 1 h01 1 u, ?_, ?_⟩
  · have hc : Continuous fun u : Circle => roundMap 0 1 h01 1 u := by
      have h1 : Continuous fun u : Circle => ((1 : Circle), u) :=
        continuous_const.prodMk continuous_id
      have h2 := Continuous.comp (continuous_roundMap 0 1 h01) h1
      exact h2
    refine (hc.isClosedEmbedding fun u v he => ?_).isEmbedding
    have e2 : (1 : ℝ) * (u : ℂ).re = 1 * (v : ℂ).re := congrArg (fun x => x.1 2) he
    have e3 : (1 : ℝ) * (u : ℂ).im = 1 * (v : ℂ).im := congrArg (fun x => x.1 3) he
    rw [one_mul, one_mul] at e2 e3
    exact Circle.ext (Complex.ext e2 e3)
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨by simp [roundMap], by simp [roundMap]⟩
    · rintro ⟨h0, h1⟩
      have h := sum_sq_apply_sphere x
      have h0' : x.1 0 = 0 := h0
      have h1' : x.1 1 = 0 := h1
      refine ⟨circleMk (x.1 2) (x.1 3) ?_, ?_⟩
      · rw [h0', h1'] at h
        linarith
      · apply sphere_ext_apply <;> simp [roundMap, h0', h1']

/-- For a real number `c` with `c² < 1` the circle `z₂ = c` of the 3-sphere is a simple closed
curve: it is the image of the embedding `u ↦ (√(1 - c²) u, c)` of the unit circle. -/
theorem exists_isEmbedding_range_eq_setOf_snd_eq {c : ℝ} (hc : c ^ 2 < 1) :
    ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding γ ∧ Set.range γ = {x | x.1 2 = c ∧ x.1 3 = 0} := by
  have hpos : 0 < 1 - c ^ 2 := by linarith
  have hρ : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 hpos
  have hρ2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hpos.le
  have h : √(1 - c ^ 2) ^ 2 + c ^ 2 = 1 := by rw [hρ2]; ring
  refine ⟨fun u => roundMap √(1 - c ^ 2) c h u 1, ?_, ?_⟩
  · have hcont : Continuous fun u : Circle => roundMap √(1 - c ^ 2) c h u 1 := by
      have h1 : Continuous fun u : Circle => (u, (1 : Circle)) :=
        continuous_id.prodMk continuous_const
      have h2 := Continuous.comp (continuous_roundMap √(1 - c ^ 2) c h) h1
      exact h2
    refine (hcont.isClosedEmbedding fun u v he => ?_).isEmbedding
    have e0 : √(1 - c ^ 2) * (u : ℂ).re = √(1 - c ^ 2) * (v : ℂ).re :=
      congrArg (fun x => x.1 0) he
    have e1 : √(1 - c ^ 2) * (u : ℂ).im = √(1 - c ^ 2) * (v : ℂ).im :=
      congrArg (fun x => x.1 1) he
    exact Circle.ext (Complex.ext (mul_left_cancel₀ hρ.ne' e0) (mul_left_cancel₀ hρ.ne' e1))
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨by simp [roundMap], by simp [roundMap]⟩
    · rintro ⟨h2, h3⟩
      have hs := sum_sq_apply_sphere x
      have h2' : x.1 2 = c := h2
      have h3' : x.1 3 = 0 := h3
      refine ⟨circleMk (x.1 0 / √(1 - c ^ 2)) (x.1 1 / √(1 - c ^ 2)) ?_, ?_⟩
      · rw [div_pow, div_pow, ← add_div, hρ2, div_eq_one_iff_eq hpos.ne']
        rw [h2', h3'] at hs
        linarith
      · apply sphere_ext_apply <;> simp only [roundMap, sphereMk_apply_zero, sphereMk_apply_one,
          sphereMk_apply_two, sphereMk_apply_three, circleMk_re, circleMk_im]
        · exact mul_div_cancel₀ _ hρ.ne'
        · exact mul_div_cancel₀ _ hρ.ne'
        · simp [h2']
        · simp [h3']

/-- The numbers `j / (j + 1)`, `j = 0, 1, 2, …`, lie in the interval `[0, 1)`. -/
theorem natCast_div_succ_sq_lt_one (j : ℕ) : ((j : ℝ) / (j + 1)) ^ 2 < 1 := by
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h0 : (0 : ℝ) ≤ (j : ℝ) / (j + 1) := by positivity
  have h2 : (j : ℝ) / (j + 1) < 1 := by
    rw [div_lt_one h1]
    linarith
  nlinarith

/-- The numbers `j / (j + 1)`, `j = 0, 1, 2, …`, are distinct. -/
theorem natCast_div_succ_injective {j k : ℕ} (h : (j : ℝ) / (j + 1) = (k : ℝ) / (k + 1)) :
    j = k := by
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne'] at h
  have h3 : (j : ℝ) = k := by linarith
  exact_mod_cast h3

/-- The union of the great circle `z₁ = 0` of the 3-sphere and of the `n` circles
`z₂ = j / (j + 1)`, `j < n`, is the union of `n + 1` pairwise disjoint simple closed curves. -/
theorem exists_circles_iUnion_range_eq (n : ℕ) :
    ∃ γ : Fin (n + 1) → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (γ i)) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      (⋃ i, Set.range (γ i)) = {x | x.1 0 = 0 ∧ x.1 1 = 0} ∪
        {x | ∃ j < n, x.1 2 = (j : ℝ) / (j + 1) ∧ x.1 3 = 0} := by
  obtain ⟨γ₀, hγ₀, hr₀⟩ := exists_isEmbedding_range_eq_greatCircle_snd
  choose γk hγk hrk using fun j : ℕ =>
    exists_isEmbedding_range_eq_setOf_snd_eq (natCast_div_succ_sq_lt_one j)
  have hring : ∀ j : ℕ, Disjoint {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 0 = 0 ∧ x.1 1 = 0} {x | x.1 2 = (j : ℝ) / (j + 1) ∧ x.1 3 = 0} := by
    intro j
    rw [Set.disjoint_left]
    rintro x ⟨h0, h1⟩ ⟨h2, h3⟩
    have hs := sum_sq_apply_sphere x
    have h0' : x.1 0 = 0 := h0
    have h1' : x.1 1 = 0 := h1
    have h2' : x.1 2 = (j : ℝ) / (j + 1) := h2
    have h3' : x.1 3 = 0 := h3
    have hlt := natCast_div_succ_sq_lt_one j
    rw [h0', h1', h2', h3'] at hs
    linarith
  have hkeys : ∀ j k : ℕ, j ≠ k → Disjoint {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = (j : ℝ) / (j + 1) ∧ x.1 3 = 0} {x | x.1 2 = (k : ℝ) / (k + 1) ∧ x.1 3 = 0} := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro x ⟨h2, -⟩ ⟨h2', -⟩
    have e : x.1 2 = (j : ℝ) / (j + 1) := h2
    have e' : x.1 2 = (k : ℝ) / (k + 1) := h2'
    exact hjk (natCast_div_succ_injective (e.symm.trans e'))
  refine ⟨fun i => Fin.cases γ₀ (fun j => γk j) i, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hγ₀
    · exact hγk j
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    · intro h
      exact absurd rfl h
    · intro _
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [hr₀, hrk]
      exact hring l
    · intro _
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [hr₀, hrk]
      exact (hring k).symm
    · intro h
      simp only [Fin.cases_succ]
      rw [hrk, hrk]
      refine hkeys k l fun hkl => h ?_
      rw [Fin.ext hkl]
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi
        simp only [Fin.cases_zero] at hi
        rw [hr₀] at hi
        exact Or.inl hi
      · intro hi
        simp only [Fin.cases_succ] at hi
        rw [hrk] at hi
        exact Or.inr ⟨j, j.isLt, hi⟩
    · rintro (hx | ⟨j, hj, hx⟩)
      · refine ⟨0, ?_⟩
        simp only [Fin.cases_zero]
        rw [hr₀]
        exact hx
      · refine ⟨Fin.succ ⟨j, hj⟩, ?_⟩
        simp only [Fin.cases_succ]
        rw [hrk]
        exact hx

/-- For a real number `c` with `c² < 1` the circle `z₂ = c` of the 3-sphere bounds a disc: there
is an embedding `D` of the closed unit disc whose restriction to the unit circle parametrises
the circle `z₂ = c`, with `Re z₂ = c` on the whole disc, with `Im z₂ = 0` only on the boundary,
and with `z₁ = 0` only at the centre. -/
theorem exists_disc_setOf_snd_eq {c : ℝ} (hc : c ^ 2 < 1) :
    ∃ D : Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding D ∧ D '' {w | ‖(w : ℂ)‖ = 1} = {x | x.1 2 = c ∧ x.1 3 = 0} ∧
        (∀ w, (D w).1 2 = c) ∧ (∀ w, (D w).1 3 = 0 ↔ ‖(w : ℂ)‖ = 1) ∧
        ∀ w, (D w).1 0 = 0 ∧ (D w).1 1 = 0 ↔ (w : ℂ) = 0 := by
  have hpos : 0 < 1 - c ^ 2 := by linarith
  have hρ : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 hpos
  have hρ2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hpos.le
  have hn : ∀ w : Metric.closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 1 := fun w =>
    mem_closedBall_zero_iff.1 w.2
  have hn2 : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : ∀ w : Metric.closedBall (0 : ℂ) 1, √(1 - ‖(w : ℂ)‖ ^ 2) ^ 2 = 1 - ‖(w : ℂ)‖ ^ 2 :=
    fun w => Real.sq_sqrt (by nlinarith [hn w, norm_nonneg (w : ℂ)])
  have hsum : ∀ w : Metric.closedBall (0 : ℂ) 1,
      (√(1 - c ^ 2) * (w : ℂ).re) ^ 2 + (√(1 - c ^ 2) * (w : ℂ).im) ^ 2 + c ^ 2 +
        (√(1 - c ^ 2) * √(1 - ‖(w : ℂ)‖ ^ 2)) ^ 2 = 1 := by
    intro w
    calc _ = √(1 - c ^ 2) ^ 2 * ((w : ℂ).re ^ 2 + (w : ℂ).im ^ 2) + c ^ 2 +
          √(1 - c ^ 2) ^ 2 * √(1 - ‖(w : ℂ)‖ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hρ2, hn2, hsq]; ring
  have h3 : ∀ w : Metric.closedBall (0 : ℂ) 1,
      √(1 - c ^ 2) * √(1 - ‖(w : ℂ)‖ ^ 2) = 0 ↔ ‖(w : ℂ)‖ = 1 := by
    intro w
    rw [mul_eq_zero, or_iff_right hρ.ne', Real.sqrt_eq_zero', sub_nonpos]
    constructor
    · intro h
      have h0 := norm_nonneg (w : ℂ)
      have h1 := hn w
      nlinarith
    · intro h
      rw [h]
      norm_num
  refine ⟨fun w => sphereMk (√(1 - c ^ 2) * (w : ℂ).re) (√(1 - c ^ 2) * (w : ℂ).im) c
    (√(1 - c ^ 2) * √(1 - ‖(w : ℂ)‖ ^ 2)) (hsum w), ?_, ?_, fun w => rfl, h3, ?_⟩
  · have hw : Continuous fun w : Metric.closedBall (0 : ℂ) 1 => (w : ℂ) := continuous_subtype_val
    have hcont : Continuous fun w : Metric.closedBall (0 : ℂ) 1 =>
        sphereMk (√(1 - c ^ 2) * (w : ℂ).re) (√(1 - c ^ 2) * (w : ℂ).im) c
          (√(1 - c ^ 2) * √(1 - ‖(w : ℂ)‖ ^ 2)) (hsum w) :=
      continuous_sphereMk (continuous_const.mul (Complex.continuous_re.comp hw))
        (continuous_const.mul (Complex.continuous_im.comp hw)) continuous_const
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_norm.comp hw).pow 2)))) _
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine (hcont.isClosedEmbedding fun u v he => ?_).isEmbedding
    have e0 : √(1 - c ^ 2) * (u : ℂ).re = √(1 - c ^ 2) * (v : ℂ).re :=
      congrArg (fun x => x.1 0) he
    have e1 : √(1 - c ^ 2) * (u : ℂ).im = √(1 - c ^ 2) * (v : ℂ).im :=
      congrArg (fun x => x.1 1) he
    exact Subtype.ext (Complex.ext (mul_left_cancel₀ hρ.ne' e0) (mul_left_cancel₀ hρ.ne' e1))
  · ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨rfl, (h3 w).2 hw⟩
    · rintro ⟨h2, h3'⟩
      have hs := sum_sq_apply_sphere x
      have e2 : x.1 2 = c := h2
      have e3 : x.1 3 = 0 := h3'
      have hnorm : ‖(⟨x.1 0 / √(1 - c ^ 2), x.1 1 / √(1 - c ^ 2)⟩ : ℂ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← hn2]
        show (x.1 0 / √(1 - c ^ 2)) ^ 2 + (x.1 1 / √(1 - c ^ 2)) ^ 2 = 1 ^ 2
        rw [div_pow, div_pow, ← add_div, hρ2, one_pow, div_eq_one_iff_eq hpos.ne']
        rw [e2, e3] at hs
        linarith
      refine ⟨⟨⟨x.1 0 / √(1 - c ^ 2), x.1 1 / √(1 - c ^ 2)⟩, ?_⟩, hnorm, ?_⟩
      · rw [mem_closedBall_zero_iff, hnorm]
      · apply sphere_ext_apply <;> simp only [sphereMk_apply_zero, sphereMk_apply_one,
          sphereMk_apply_two, sphereMk_apply_three]
        · exact mul_div_cancel₀ _ hρ.ne'
        · exact mul_div_cancel₀ _ hρ.ne'
        · exact e2.symm
        · rw [hnorm, e3]
          norm_num
  · intro w
    show √(1 - c ^ 2) * (w : ℂ).re = 0 ∧ √(1 - c ^ 2) * (w : ℂ).im = 0 ↔ (w : ℂ) = 0
    rw [mul_eq_zero, mul_eq_zero, or_iff_right hρ.ne', or_iff_right hρ.ne', Complex.ext_iff]
    rfl

/-! ### The complement of the great circle `z₁ = 0` and of circles `z₂ = c` -/

/-- For a set `P` of complex numbers, the complement in the 3-sphere of the great circle `z₁ = 0`
together with the points whose coordinate `z₂` lies in `P` is homeomorphic to the product of the
open unit disc minus `P` with the circle, by the map `(z₁, z₂) ↦ (z₂, z₁/|z₁|)`. -/
theorem nonempty_homeomorph_compl_greatCircle_union (P : Set ℂ) :
    Nonempty (↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
        {x | (⟨x.1 2, x.1 3⟩ : ℂ) ∈ P})ᶜ ≃ₜ {w : ℂ | ‖w‖ < 1 ∧ w ∉ P} × Circle) := by
  have hn2 : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hpos : ∀ x : ↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | (⟨x.1 2, x.1 3⟩ : ℂ) ∈ P})ᶜ,
      0 < x.1.1 0 ^ 2 + x.1.1 1 ^ 2 := by
    intro x
    have hx : ¬ (x.1.1 0 = 0 ∧ x.1.1 1 = 0) := fun h => x.2 (Or.inl h)
    by_contra hcon
    have h0 : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = 0 :=
      le_antisymm (not_lt.1 hcon) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h1 : x.1.1 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x.1.1 0), sq_nonneg (x.1.1 1)]
    have h2 : x.1.1 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x.1.1 0), sq_nonneg (x.1.1 1)]
    exact hx ⟨by simpa using h1, by simpa using h2⟩
  have hlt : ∀ x : ↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | (⟨x.1 2, x.1 3⟩ : ℂ) ∈ P})ᶜ,
      ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ < 1 := by
    intro x
    have hs := sum_sq_apply_sphere x.1
    have h := hn2 (x.1.1 2) (x.1.1 3)
    have hp := hpos x
    have h0 := norm_nonneg (⟨x.1.1 2, x.1.1 3⟩ : ℂ)
    nlinarith
  have hσ : ∀ w : {w : ℂ | ‖w‖ < 1 ∧ w ∉ P}, 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by
    intro w
    have h1 : ‖(w : ℂ)‖ < 1 := w.2.1
    have h0 := norm_nonneg (w : ℂ)
    nlinarith
  have hw2 : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsum : ∀ p : {w : ℂ | ‖w‖ < 1 ∧ w ∉ P} × Circle,
      (√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).re) ^ 2 + (√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).im) ^ 2 +
        (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
    intro p
    have hu := circle_re_sq_add_im_sq p.2
    have hs := Real.sq_sqrt (hσ p.1).le
    have hw := hw2 (p.1 : ℂ)
    calc _ = √(1 - ‖(p.1 : ℂ)‖ ^ 2) ^ 2 * ((p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2) +
          ((p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2) := by ring
      _ = 1 := by rw [hu, hs, hw]; ring
  have hcirc : ∀ x : ↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | (⟨x.1 2, x.1 3⟩ : ℂ) ∈ P})ᶜ,
      (x.1.1 0 / √(x.1.1 0 ^ 2 + x.1.1 1 ^ 2)) ^ 2 +
        (x.1.1 1 / √(x.1.1 0 ^ 2 + x.1.1 1 ^ 2)) ^ 2 = 1 := by
    intro x
    have hp := hpos x
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hp.le, div_self hp.ne']
  refine ⟨{
    toFun := fun x => (⟨⟨x.1.1 2, x.1.1 3⟩, hlt x, fun h => x.2 (Or.inr h)⟩,
      circleMk (x.1.1 0 / √(x.1.1 0 ^ 2 + x.1.1 1 ^ 2))
        (x.1.1 1 / √(x.1.1 0 ^ 2 + x.1.1 1 ^ 2)) (hcirc x))
    invFun := fun p => ⟨sphereMk (√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).re)
      (√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).im) (p.1 : ℂ).re (p.1 : ℂ).im (hsum p), ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · rintro (⟨h0, h1⟩ | h)
    · have hs := (Real.sqrt_pos.2 (hσ p.1)).ne'
      have hu := circle_re_sq_add_im_sq p.2
      have h0' : √(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).re = 0 := h0
      have h1' : √(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).im = 0 := h1
      rw [mul_eq_zero, or_iff_right hs] at h0' h1'
      rw [h0', h1'] at hu
      norm_num at hu
    · exact p.1.2.2 h
  · intro x
    have hp := hpos x
    have hs := sum_sq_apply_sphere x.1
    have hσx : √(1 - ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ ^ 2) = √(x.1.1 0 ^ 2 + x.1.1 1 ^ 2) := by
      rw [hn2]
      congr 1
      linarith
    apply Subtype.ext
    apply sphere_ext_apply
    · show √(1 - ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ ^ 2) * (x.1.1 0 / √(x.1.1 0 ^ 2 + x.1.1 1 ^ 2)) = _
      rw [hσx, mul_div_cancel₀ _ (Real.sqrt_pos.2 hp).ne']
    · show √(1 - ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ ^ 2) * (x.1.1 1 / √(x.1.1 0 ^ 2 + x.1.1 1 ^ 2)) = _
      rw [hσx, mul_div_cancel₀ _ (Real.sqrt_pos.2 hp).ne']
    · rfl
    · rfl
  · intro p
    have hs := Real.sqrt_pos.2 (hσ p.1)
    have hu := circle_re_sq_add_im_sq p.2
    have hρ : √((√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).re) ^ 2 +
        (√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).im) ^ 2) = √(1 - ‖(p.1 : ℂ)‖ ^ 2) := by
      have e : (√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).re) ^ 2 +
          (√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).im) ^ 2 = √(1 - ‖(p.1 : ℂ)‖ ^ 2) ^ 2 := by
        calc _ = √(1 - ‖(p.1 : ℂ)‖ ^ 2) ^ 2 * ((p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2) := by ring
          _ = _ := by rw [hu, mul_one]
      rw [e, Real.sqrt_sq hs.le]
    refine Prod.ext (Subtype.ext rfl) (Circle.ext (Complex.ext ?_ ?_))
    · show √(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).re /
        √((√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).re) ^ 2 +
          (√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).im) ^ 2) = _
      rw [hρ, mul_div_assoc, mul_div_cancel₀ _ hs.ne']
    · show √(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).im /
        √((√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).re) ^ 2 +
          (√(1 - ‖(p.1 : ℂ)‖ ^ 2) * (p.2 : ℂ).im) ^ 2) = _
      rw [hρ, mul_div_assoc, mul_div_cancel₀ _ hs.ne']
  · have hc : ∀ i : Fin 4, Continuous fun x :
        ↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | (⟨x.1 2, x.1 3⟩ : ℂ) ∈ P})ᶜ => x.1.1 i := fun i =>
      (continuous_apply_sphere i).comp continuous_subtype_val
    have hmk : ∀ {a b : ↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | (⟨x.1 2, x.1 3⟩ : ℂ) ∈ P})ᶜ → ℝ}, Continuous a →
        Continuous b → Continuous fun y => (⟨a y, b y⟩ : ℂ) := fun ha hb =>
      Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
    have hρc : Continuous fun x : ↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | (⟨x.1 2, x.1 3⟩ : ℂ) ∈ P})ᶜ =>
        √(x.1.1 0 ^ 2 + x.1.1 1 ^ 2) :=
      Real.continuous_sqrt.comp (((hc 0).pow 2).add ((hc 1).pow 2))
    have hne : ∀ x : ↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | (⟨x.1 2, x.1 3⟩ : ℂ) ∈ P})ᶜ,
        √(x.1.1 0 ^ 2 + x.1.1 1 ^ 2) ≠ 0 := fun x => (Real.sqrt_pos.2 (hpos x)).ne'
    refine Continuous.prodMk (Continuous.subtype_mk (hmk (hc 2) (hc 3)) _) ?_
    exact Continuous.subtype_mk (hmk ((hc 0).div hρc hne) ((hc 1).div hρc hne)) _
  · have hw : Continuous fun p : {w : ℂ | ‖w‖ < 1 ∧ w ∉ P} × Circle => (p.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    have hu : Continuous fun p : {w : ℂ | ‖w‖ < 1 ∧ w ∉ P} × Circle => (p.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have hσc : Continuous fun p : {w : ℂ | ‖w‖ < 1 ∧ w ∉ P} × Circle =>
        √(1 - ‖(p.1 : ℂ)‖ ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp hw).pow 2))
    exact Continuous.subtype_mk (continuous_sphereMk (hσc.mul (Complex.continuous_re.comp hu))
      (hσc.mul (Complex.continuous_im.comp hu)) (Complex.continuous_re.comp hw)
      (Complex.continuous_im.comp hw) _) _

/-- The complement in the 3-sphere of the great circle `z₁ = 0` together with the `n` circles
`z₂ = j / (j + 1)`, `j < n`, is homeomorphic to the product of the open unit disc minus the `n`
points `j / (j + 1)` with the circle. -/
theorem nonempty_homeomorph_compl_greatCircle_union_circles (n : ℕ) :
    Nonempty (↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
        {x | ∃ j < n, x.1 2 = (j : ℝ) / (j + 1) ∧ x.1 3 = 0})ᶜ ≃ₜ
      {w : ℂ | ‖w‖ < 1 ∧ ∀ j < n, w ≠ (((j : ℝ) / (j + 1) : ℝ) : ℂ)} × Circle) := by
  obtain ⟨e⟩ := nonempty_homeomorph_compl_greatCircle_union
    {w : ℂ | ∃ j < n, w = (((j : ℝ) / (j + 1) : ℝ) : ℂ)}
  have h1 : ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
      {x | ∃ j < n, x.1 2 = (j : ℝ) / (j + 1) ∧ x.1 3 = 0})ᶜ =
      ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
        {x | (⟨x.1 2, x.1 3⟩ : ℂ) ∈ {w : ℂ | ∃ j < n, w = (((j : ℝ) / (j + 1) : ℝ) : ℂ)}})ᶜ := by
    congr 2
    ext x
    constructor
    · rintro ⟨j, hj, h2, h3⟩
      exact ⟨j, hj, Complex.ext h2 h3⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨j, hj, congrArg Complex.re h, congrArg Complex.im h⟩
  have h2 : {w : ℂ | ‖w‖ < 1 ∧ w ∉ {w : ℂ | ∃ j < n, w = (((j : ℝ) / (j + 1) : ℝ) : ℂ)}} =
      {w : ℂ | ‖w‖ < 1 ∧ ∀ j < n, w ≠ (((j : ℝ) / (j + 1) : ℝ) : ℂ)} := by
    ext w
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨hw, fun j hj hwj => h ⟨j, hj, hwj⟩⟩
    · rintro ⟨hw, h⟩
      exact ⟨hw, fun ⟨j, hj, hwj⟩ => h j hj hwj⟩
  exact ⟨(Homeomorph.setCongr h1).trans (e.trans ((Homeomorph.setCongr h2).prodCongr
    (Homeomorph.refl Circle)))⟩

/-- An open subset of the complex plane contained in the closed unit disc has disc
neighbourhoods. -/
theorem hasDiscNhds_of_isOpen_of_subset_closedBall {U : Set ℂ} (hU : IsOpen U)
    (hsub : U ⊆ Metric.closedBall 0 1) : Manifold3.HasDiscNhds U := by
  have hV : IsOpen {w : Metric.closedBall (0 : ℂ) 1 | (w : ℂ) ∈ U} :=
    hU.preimage continuous_subtype_val
  exact (Manifold3.hasDiscNhds_closedBall.of_isOpen hV).homeomorph
    (Manifold3.subsetClosedBallHomeomorph hsub)

/-- The complement in the 3-sphere of the great circle `z₁ = 0` together with the `n` circles
`z₂ = j / (j + 1)`, `j < n`, admits a Seifert fibration: the product fibration of the product of
a disc with `n` punctures and the circle. -/
theorem nonempty_seifertFibration_compl_greatCircle_union_circles (n : ℕ) :
    Nonempty (Manifold3.SeifertFibration
      ↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
        {x | ∃ j < n, x.1 2 = (j : ℝ) / (j + 1) ∧ x.1 3 = 0})ᶜ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_compl_greatCircle_union_circles n
  have hfin : {w : ℂ | ∃ j < n, w = (((j : ℝ) / (j + 1) : ℝ) : ℂ)}.Finite := by
    have h : {w : ℂ | ∃ j < n, w = (((j : ℝ) / (j + 1) : ℝ) : ℂ)} =
        (fun j : ℕ => (((j : ℝ) / (j + 1) : ℝ) : ℂ)) '' {j | j < n} := by
      ext w
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
    rw [h]
    exact (Set.finite_lt_nat n).image _
  have hU : IsOpen {w : ℂ | ‖w‖ < 1 ∧ ∀ j < n, w ≠ (((j : ℝ) / (j + 1) : ℝ) : ℂ)} := by
    have h : {w : ℂ | ‖w‖ < 1 ∧ ∀ j < n, w ≠ (((j : ℝ) / (j + 1) : ℝ) : ℂ)} =
        {w : ℂ | ‖w‖ < 1} ∩ {w : ℂ | ∃ j < n, w = (((j : ℝ) / (j + 1) : ℝ) : ℂ)}ᶜ := by
      ext w
      constructor
      · rintro ⟨hw, h⟩
        exact ⟨hw, fun ⟨j, hj, hwj⟩ => h j hj hwj⟩
      · rintro ⟨hw, h⟩
        exact ⟨hw, fun j hj hwj => h ⟨j, hj, hwj⟩⟩
    rw [h]
    exact (isOpen_lt continuous_norm continuous_const).inter hfin.isClosed.isOpen_compl
  have hsub : {w : ℂ | ‖w‖ < 1 ∧ ∀ j < n, w ≠ (((j : ℝ) / (j + 1) : ℝ) : ℂ)} ⊆
      Metric.closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  exact (Manifold3.nonempty_seifertFibration_congr e).2
    ⟨Manifold3.SeifertFibration.prodCircle (hasDiscNhds_of_isOpen_of_subset_closedBall hU hsub)
      (Manifold3.isOrientableManifold_prod_circle_of_isOpen hU)⟩

end Knot
