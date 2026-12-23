/-
Functions with values in the unit quaternions extend from a collar to a ball.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Unit quaternions over a collar

A function on a collar in a space of dimension at most three, with values in the unit quaternions,
is multiplied with the Cayley transform of a diagonal linear map.  For almost all entries of this
map the product avoids the value `-1` on a sphere.  So it can be shrunk to `1` by the Cayley
transform, and the function extends over the ball.  All steps respect isometries which are diagonal.

## Main results

* `FurtherProofs.Orbifold.exists_mul_ne`: diagonal maps avoid homogeneous maps.
* `FurtherProofs.Orbifold.exists_unit_extension`: the extension.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Diagonal maps avoid homogeneous maps.**  If `g` is homogeneous of degree one on `U`, there is
a diagonal map, with the entries `d`, which differs from `g` at all points of `U`. -/
theorem exists_mul_ne {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)} {g : (ι → ℝ) → ι → ℝ}
    (hg : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hh : ∀ x ∈ U, ∀ᶠ t : ℝ in 𝓝 1, g (t • x) = t • g x) (h0 : 0 ∉ U) :
    ∃ d : ι → ℝ, ∀ x ∈ U, d * x ≠ g x := by
  classical
  let p (S : Finset ι) : (ι → ℝ) →L[ℝ] ι → ℝ :=
    ContinuousLinearMap.pi fun i => if i ∈ S then ContinuousLinearMap.proj i else 0
  have hp (S : Finset ι) (y : ι → ℝ) (i : ι) : p S y i = if i ∈ S then y i else 0 := by
    by_cases h : i ∈ S <;> simp [p, h]
  let F (S : Finset ι) (y : ι → ℝ) (i : ι) : ℝ := if i ∈ S then g (p S y) i / y i else y i
  let A (S : Finset ι) : Set (ι → ℝ) := {y | p S y ∈ U ∧ ∀ i ∈ S, y i ≠ 0}
  have hF (S : Finset ι) {y : ι → ℝ} (hy : y ∈ A S) : DifferentiableAt ℝ (F S) y := by
    refine differentiableAt_pi.2 fun i => ?_
    by_cases h : i ∈ S
    · simp only [F, if_pos h, div_eq_mul_inv]
      exact (differentiableAt_pi.1 ((hg _ hy.1).comp y (p S).differentiableAt) i).fun_mul
        ((differentiableAt_apply i y).fun_inv (hy.2 i h))
    · simp only [F, if_neg h]
      exact differentiableAt_apply i y
  have hnull (S : Finset ι) : volume (F S '' A S) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun y hy => (hF S hy).hasFDerivAt.hasFDerivWithinAt) fun y hy => ?_
    have h1 : HasDerivAt (fun t : ℝ => y + (t - 1) • p S y) (p S y) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const (p S y)).const_add y
    have h2 := (hF S hy).hasFDerivAt.comp_hasDerivAt_of_eq 1 h1 (by simp)
    have h3 : F S ∘ (fun t : ℝ => y + (t - 1) • p S y) =ᶠ[𝓝 1] fun _ => F S y := by
      filter_upwards [hh _ hy.1, isOpen_ne.mem_nhds one_ne_zero] with t ht ht0
      have h4 : p S (y + (t - 1) • p S y) = t • p S y := by
        ext i
        by_cases h : i ∈ S <;> simp [hp, h]
        ring
      ext i
      by_cases h : i ∈ S
      · simp only [F, Function.comp_apply, if_pos h, h4, ht, Pi.smul_apply, Pi.add_apply, hp,
          smul_eq_mul]
        rw [show y i + (t - 1) * y i = t * y i by ring, mul_div_mul_left _ _ ht0]
      · simp [F, h, hp]
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h4 => h0 ?_
    have h5 : p S y ∈ (fderiv ℝ (F S) y : (ι → ℝ) →ₗ[ℝ] ι → ℝ).ker :=
      h2.unique ((hasDerivAt_const 1 _).congr_of_eventuallyEq h3)
    rw [h4, Submodule.mem_bot] at h5
    exact h5 ▸ hy.1
  obtain ⟨d, hd⟩ : ∃ d, d ∉ ⋃ S, F S '' A S := by
    by_contra! h
    exact (isOpen_univ.measure_ne_zero volume univ_nonempty)
      (by rw [← eq_univ_of_forall h]; exact measure_iUnion_null hnull)
  refine ⟨d, fun x hx h => hd (mem_iUnion.2 ⟨Finset.univ.filter fun i => x i ≠ 0,
    fun i => if x i ≠ 0 then x i else d i, ?_⟩)⟩
  have h1 : p (Finset.univ.filter fun i => x i ≠ 0) (fun i => if x i ≠ 0 then x i else d i) =
      x := by
    ext i
    by_cases h : x i = 0 <;> simp [hp, h]
  refine ⟨⟨h1.symm ▸ hx, fun i hi => by simp_all⟩, funext fun i => ?_⟩
  simp only [F, h1, ← h]
  by_cases h2 : x i = 0 <;> simp [h2]

/-- The Cayley transform `(1 - q) (1 + q)⁻¹` of the quaternions. -/
private def turn (q : ℍ[ℝ]) : ℍ[ℝ] := (2 : ℝ) • (1 + q)⁻¹ - 1

/-- The denominator of the transform of the transform. -/
private theorem one_add_turn (q : ℍ[ℝ]) : 1 + turn q = (2 : ℝ) • (1 + q)⁻¹ := by
  rw [turn, add_sub_cancel]

/-- It is its own inverse. -/
private theorem turn_turn (q : ℍ[ℝ]) : turn (turn q) = q := by
  rw [turn, one_add_turn, smul_inv₀, inv_inv, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
    add_sub_cancel_left]

/-- The transform does not take the value `-1`. -/
private theorem one_add_turn_ne_zero {q : ℍ[ℝ]} (hq : 1 + q ≠ 0) : 1 + turn q ≠ 0 := by
  rw [one_add_turn]
  exact smul_ne_zero two_ne_zero (inv_ne_zero hq)

/-- Imaginary quaternions are not `-1`. -/
private theorem one_add_ne_zero_of_re {q : ℍ[ℝ]} (hq : q.re = 0) : 1 + q ≠ 0 := fun h => by
  simpa [hq] using congrArg QuaternionAlgebra.re h

/-- Imaginary quaternions go to units. -/
private theorem norm_turn {q : ℍ[ℝ]} (hq : q.re = 0) : ‖turn q‖ = 1 := by
  have h0 := one_add_ne_zero_of_re hq
  have h1 : turn q = star (1 + q) * (1 + q)⁻¹ := by
    have h2 : star (1 + q) = (2 : ℝ) • 1 - (1 + q) := by
      rw [star_add, star_one, Quaternion.star_eq_neg.2 hq, two_smul]
      abel
    rw [h2, sub_mul, mul_inv_cancel₀ h0, smul_one_mul, turn]
  rw [h1, norm_mul, norm_star, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]

/-- Units go to imaginary quaternions. -/
private theorem re_turn {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (h0 : 1 + q ≠ 0) : (turn q).re = 0 := by
  have h1 : Quaternion.normSq q = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  have h2 : Quaternion.normSq (1 + q) ≠ 0 := fun h => h0 (Quaternion.normSq_eq_zero.1 h)
  rw [Quaternion.normSq_def'] at h1 h2
  simp [turn, Quaternion.inv_def, Quaternion.normSq_def'] at h2 ⊢
  field_simp
  linarith

/-- The transform of zero. -/
private theorem turn_zero : turn 0 = 1 := by
  simp [turn, two_smul]

/-- The inverse is smooth off zero. -/
private theorem contDiffAt_inv_quaternion {q : ℍ[ℝ]} (h0 : q ≠ 0) : ContDiffAt ℝ ∞ Inv.inv q := by
  simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ h0)

/-- The transform is smooth off `-1`. -/
private theorem contDiffAt_turn {q : ℍ[ℝ]} (h0 : 1 + q ≠ 0) : ContDiffAt ℝ ∞ turn q :=
  (((contDiffAt_inv_quaternion h0).comp q (contDiffAt_const.add contDiffAt_id)).const_smul
    (2 : ℝ)).sub contDiffAt_const

/-- Homomorphisms respect the transform. -/
private theorem map_turn (C : ℍ[ℝ] →ₐ[ℝ] ℍ[ℝ]) (q : ℍ[ℝ]) : C (turn q) = turn (C q) := by
  simp [turn]

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {ι : Type*} [Fintype ι]

/-- The linear map which is diagonal in the bases `b` and `e`, with the entries `d`. -/
private def diagonal (b : Module.Basis ι ℝ P) (e : ι → ℍ[ℝ]) (d : ι → ℝ) : P →ₗ[ℝ] ℍ[ℝ] :=
  ∑ i, d i • (b.coord i).smulRight (e i)

/-- The values of a diagonal map. -/
private theorem diagonal_apply (b : Module.Basis ι ℝ P) (e : ι → ℍ[ℝ]) (d : ι → ℝ) (z : P) :
    diagonal b e d z = ∑ i, (d i * b.coord i z) • e i := by
  simp [diagonal, smul_smul]

/-- The coordinates of the values. -/
private theorem inner_diagonal (b : Module.Basis ι ℝ P) {e : ι → ℍ[ℝ]} (he : Orthonormal ℝ e)
    (d : ι → ℝ) (z : P) (i : ι) : ⟪e i, diagonal b e d z⟫ = d i * b.coord i z := by
  rw [diagonal_apply, he.inner_right_fintype]

/-- The values are imaginary if the units are so. -/
private theorem re_diagonal (b : Module.Basis ι ℝ P) {e : ι → ℍ[ℝ]} (he : ∀ i, (e i).re = 0)
    (d : ι → ℝ) (z : P) : (diagonal b e d z).re = 0 := by
  rw [diagonal_apply]
  have h1 : ∀ q : ℍ[ℝ], q.re = ⟪(1 : ℍ[ℝ]), q⟫ := fun q => by simp [Quaternion.inner_def]
  simp [h1, inner_sum, inner_smul_right]
  simp [← h1, he]

/-- A product with the transform of a diagonal map avoids the value `-1`. -/
private theorem exists_diagonal (b : Module.Basis ι ℝ P) {e : ι → ℍ[ℝ]} (he : Orthonormal ℝ e)
    (hre : ∀ i, (e i).re = 0) {v : P → ℍ[ℝ]} (hv : ∀ z ≠ 0, DifferentiableAt ℝ v z ∧ ‖v z‖ = 1)
    (hh : ∀ z ≠ 0, ∀ t : ℝ, 0 < t → v (t • z) = v z) :
    ∃ d, ∀ z ≠ 0, 1 + v z * turn (diagonal b e d (‖z‖⁻¹ • z)) ≠ 0 := by
  have : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  let β : (ι → ℝ) →L[ℝ] P := b.equivFun.symm.toLinearMap.toContinuousLinearMap
  have hβ {x : ι → ℝ} (hx : x ≠ 0) : β x ≠ 0 := b.equivFun.symm.map_ne_zero_iff.2 hx
  let g (x : ι → ℝ) (i : ι) : ℝ := ‖β x‖ * ⟪e i, turn (-(v (β x))⁻¹)⟫
  have hg (x : ι → ℝ) (hx : x ≠ 0 ∧ v (β x) ≠ 1) : DifferentiableAt ℝ g x := by
    refine differentiableAt_pi.2 fun i => ?_
    have h1 := (hv _ (hβ hx.1)).1.comp x β.differentiableAt
    have h2 : v (β x) ≠ 0 := norm_ne_zero_iff.1 (by simp [(hv _ (hβ hx.1)).2])
    have h3 : 1 + -(v (β x))⁻¹ ≠ 0 := fun h => hx.2 (by
      rw [← sub_eq_add_neg, sub_eq_zero] at h
      rw [← inv_inv (v (β x)), ← h, inv_one])
    refine (((contDiffAt_norm ℝ (hβ hx.1) (n := 1)).differentiableAt one_ne_zero).comp x
      β.differentiableAt).mul ?_
    exact (differentiableAt_const _).inner ℝ (((contDiffAt_turn h3).differentiableAt
      (by simp)).comp (f := fun x => -(v (β x))⁻¹) x (h1.inv h2).neg)
  have hg' (x : ι → ℝ) (hx : x ≠ 0 ∧ v (β x) ≠ 1) : ∀ᶠ t : ℝ in 𝓝 1, g (t • x) = t • g x := by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht
    ext i
    simp only [g, map_smul, hh _ (hβ hx.1) t ht, norm_smul, Real.norm_of_nonneg ht.le,
      Pi.smul_apply, smul_eq_mul, mul_assoc]
  obtain ⟨d, hd⟩ := exists_mul_ne (U := {x : ι → ℝ | x ≠ 0 ∧ v (β x) ≠ 1}) hg hg' fun h => h.1 rfl
  refine ⟨d, fun z hz h => ?_⟩
  have h0 : v z ≠ 0 := norm_ne_zero_iff.1 (by simp [(hv z hz).2])
  have h1 : turn (diagonal b e d (‖z‖⁻¹ • z)) = -(v z)⁻¹ := by
    rw [← inv_mul_cancel_left₀ h0 (turn _), eq_neg_of_add_eq_zero_right h, mul_neg_one]
  have h2 : β (b.equivFun z) = z := b.equivFun.symm_apply_apply z
  have h3 : v z ≠ 1 := fun h3 => one_add_turn_ne_zero
    (one_add_ne_zero_of_re (re_diagonal b hre d (‖z‖⁻¹ • z))) (by rw [h1, h3]; simp)
  refine hd (b.equivFun z) ⟨b.equivFun.map_ne_zero_iff.2 hz, by rwa [h2]⟩ (funext fun i => ?_)
  simp only [g, h2, ← h1, turn_turn, inner_diagonal b he]
  have h4 := norm_ne_zero_iff.2 hz
  simp
  field_simp

/-- **Functions with values in the unit quaternions extend from a collar** to the ball, after a
change near the inner end of the collar.  The extension is equivariant for the isometries for which
the function is so, if they are diagonal in the bases `b` and `e` with the same entries. -/
theorem exists_unit_extension (b : Module.Basis ι ℝ P) {e : ι → ℍ[ℝ]} (he : Orthonormal ℝ e)
    (hre : ∀ i, (e i).re = 0) {a r R : ℝ} (ha : 0 ≤ a) (har : a < r) (hrR : r < R) {v : P → ℍ[ℝ]}
    (hv : ∀ z ∈ ball 0 R, a < ‖z‖ → ContDiffAt ℝ ∞ v z ∧ ‖v z‖ = 1) :
    ∃ w : P → ℍ[ℝ], (∀ z ∈ ball 0 R, ContDiffAt ℝ ∞ w z ∧ ‖w z‖ = 1) ∧
      (∀ z, r ≤ ‖z‖ → w z = v z) ∧
      ∀ (A : P ≃ₗᵢ[ℝ] P) (C : ℍ[ℝ] →ₐ[ℝ] ℍ[ℝ]),
        (∀ i z, b.coord i (A z) • e i = b.coord i z • C (e i)) →
        (∀ z ∈ ball 0 R, a < ‖z‖ → v (A z) = C (v z)) → ∀ z ∈ ball 0 R, w (A z) = C (w z) := by
  classical
  have hn {z : P} (hz : z ≠ 0) : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hN {z : P} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : P => ‖z‖⁻¹) z :=
    (contDiffAt_norm ℝ hz).inv (hn hz)
  have hr : 0 < r := ha.trans_lt har
  have hρ {ρ : P → ℝ} {z : P} (h : ContDiffAt ℝ ∞ ρ z) (h1 : ρ z • z ∈ ball 0 R)
      (h2 : a < ‖ρ z • z‖) : ContDiffAt ℝ ∞ (fun z => v (ρ z • z)) z :=
    (hv _ h1 h2).1.comp (f := fun z => ρ z • z) z (h.smul contDiffAt_id)
  -- the values on the sphere
  let v₀ (z : P) : ℍ[ℝ] := v ((r * ‖z‖⁻¹) • z)
  have hr₀ {z : P} (hz : z ≠ 0) : ‖(r * ‖z‖⁻¹) • z‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ (hn hz), mul_one]
  have hmem {z : P} (hz : z ≠ 0) : (r * ‖z‖⁻¹) • z ∈ ball 0 R ∧ a < ‖(r * ‖z‖⁻¹) • z‖ := by
    rw [mem_ball_zero_iff, hr₀ hz]
    exact ⟨hrR, har⟩
  have hv₀ {z : P} (hz : z ≠ 0) : ContDiffAt ℝ ∞ v₀ z ∧ ‖v₀ z‖ = 1 :=
    ⟨hρ (contDiffAt_const.mul (hN hz)) (hmem hz).1 (hmem hz).2, (hv _ (hmem hz).1 (hmem hz).2).2⟩
  obtain ⟨d, hd⟩ := exists_diagonal b he hre (v := v₀)
    (fun z hz => ⟨(hv₀ hz).1.differentiableAt (by simp), (hv₀ hz).2⟩) fun z hz t ht => by
      simp only [v₀, norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
      congr 2
      field_simp
  have : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  let D : P →L[ℝ] ℍ[ℝ] := (diagonal b e d).toContinuousLinearMap
  have hD (z : P) (a : ℝ) : (a • D z).re = 0 := by
    rw [Quaternion.re_smul, show (D z).re = 0 from re_diagonal b hre d z, smul_zero]
  let X (z : P) : ℍ[ℝ] := D (‖z‖⁻¹ • z)
  have hX {z : P} (hz : z ≠ 0) : ContDiffAt ℝ ∞ X z :=
    D.contDiff.contDiffAt.comp z ((hN hz).smul contDiffAt_id)
  let w₀ (z : P) : ℍ[ℝ] := v₀ z * turn (X z)
  have hw₀ {z : P} (hz : z ≠ 0) : ContDiffAt ℝ ∞ w₀ z ∧ ‖w₀ z‖ = 1 ∧ 1 + w₀ z ≠ 0 := by
    have h1 : (X z).re = 0 := re_diagonal b hre d _
    exact ⟨(hv₀ hz).1.mul ((contDiffAt_turn (one_add_ne_zero_of_re h1)).comp z (hX hz)),
      by rw [norm_mul, (hv₀ hz).2, norm_turn h1, one_mul], hd z hz⟩
  -- the weight
  obtain ⟨c, hac, hcr⟩ := exists_between har
  have hc : 0 < r ^ 2 - c ^ 2 := by nlinarith
  let χ (z : P) : ℝ := Real.smoothTransition ((r ^ 2 - ‖z‖ ^ 2) / (r ^ 2 - c ^ 2))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hχ0 {z : P} (hz : r ≤ ‖z‖) : χ z = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hc.le)
  have hχ1 {z : P} (hz : ‖z‖ ≤ c) : χ z = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div hc).2 (by nlinarith [norm_nonneg z]))
  let ρ (z : P) : ℝ := 1 - χ z + χ z * (r * ‖z‖⁻¹)
  have hρz {z : P} (hz : z ∈ ball 0 R) (h0 : z ≠ 0) : ρ z • z ∈ ball 0 R ∧ a < ‖ρ z • z‖ := by
    have h1 : 0 ≤ χ z := Real.smoothTransition.nonneg _
    have h2 : χ z ≤ 1 := Real.smoothTransition.le_one _
    have h3 : 0 < ‖z‖ := norm_pos_iff.2 h0
    have h4 : ρ z * ‖z‖ = (1 - χ z) * ‖z‖ + χ z * r := by
      simp only [ρ, add_mul, mul_assoc, inv_mul_cancel₀ h3.ne', mul_one]
    have h5 : ρ z * ‖z‖ ∈ Ioo a R := by
      rw [h4]
      rcases le_or_gt ‖z‖ c with h5 | h5
      · rw [hχ1 h5]
        simpa using ⟨har, hrR⟩
      · exact convex_Ioo a R ⟨hac.trans h5, mem_ball_zero_iff.1 hz⟩ ⟨har, hrR⟩ (sub_nonneg.2 h2) h1
          (sub_add_cancel 1 _)
    have h6 : 0 < ρ z := pos_of_mul_pos_left (ha.trans_lt h5.1) h3.le
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h6.le]
    exact h5.symm
  let w (z : P) : ℍ[ℝ] :=
    if z = 0 then 1 else v (ρ z • z) * turn (χ z • X z) * (turn (χ z • turn (w₀ z)))⁻¹
  have hw {z : P} (hz : z ≠ 0) :
      w z = v (ρ z • z) * turn (χ z • X z) * (turn (χ z • turn (w₀ z)))⁻¹ := if_neg hz
  have hre₁ {z : P} (hz : z ≠ 0) : (χ z • X z).re = 0 := hD _ _
  have hre₂ {z : P} (hz : z ≠ 0) : (χ z • turn (w₀ z)).re = 0 := by
    rw [Quaternion.re_smul, re_turn (hw₀ hz).2.1 (hw₀ hz).2.2, smul_zero]
  refine ⟨w, fun z hz => ?_, fun z hz => ?_, fun A C hAC hvA z hz => ?_⟩
  · by_cases h0 : z = 0
    · subst h0
      refine ⟨(contDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_, by simp [w]⟩
      filter_upwards [closedBall_mem_nhds 0 (ha.trans_lt hac)] with z hz
      replace hz := hχ1 (mem_closedBall_zero_iff.1 hz)
      by_cases h0 : z = 0
      · simp [w, h0]
      · have h1 : w₀ z ≠ 0 := norm_ne_zero_iff.1 (by simp [(hw₀ h0).2.1])
        rw [hw h0, hz, one_smul, one_smul, turn_turn, show ρ z = r * ‖z‖⁻¹ by simp [ρ, hz]]
        exact mul_inv_cancel₀ h1
    · have h1 : ContDiffAt ℝ ∞ ρ z := (contDiffAt_const.sub hχ.contDiffAt).add
        (hχ.contDiffAt.mul (contDiffAt_const.mul (hN h0)))
      have h2 : ContDiffAt ℝ ∞ (fun z => turn (χ z • X z)) z :=
        (contDiffAt_turn (one_add_ne_zero_of_re (hre₁ h0))).comp (f := fun z => χ z • X z) z
          (hχ.contDiffAt.smul (hX h0))
      have h3 : ContDiffAt ℝ ∞ (fun z => turn (w₀ z)) z :=
        (contDiffAt_turn (hw₀ h0).2.2).comp z (hw₀ h0).1
      have h4 : ContDiffAt ℝ ∞ (fun z => turn (χ z • turn (w₀ z))) z :=
        (contDiffAt_turn (one_add_ne_zero_of_re (hre₂ h0))).comp (f := fun z => χ z • turn (w₀ z)) z
          (hχ.contDiffAt.smul h3)
      have h5 : turn (χ z • turn (w₀ z)) ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_turn (hre₂ h0)])
      have h6 := hρz hz h0
      refine ⟨?_, ?_⟩
      · refine (((hρ h1 h6.1 h6.2).mul h2).mul ((contDiffAt_inv_quaternion h5).comp z
          h4)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds h0] with y hy using hw hy
      · rw [hw h0, norm_mul, norm_mul, norm_inv, norm_turn (hre₁ h0), norm_turn (hre₂ h0),
          (hv _ h6.1 h6.2).2]
        norm_num
  · have h0 : z ≠ 0 := norm_pos_iff.1 (hr.trans_le hz)
    rw [hw h0, hχ0 hz, zero_smul, zero_smul, turn_zero, show ρ z = 1 by simp [ρ, hχ0 hz], one_smul,
      inv_one, mul_one, mul_one]
  · by_cases h0 : z = 0
    · simp [w, h0]
    have h1 : A z ≠ 0 := A.map_ne_zero_iff.2 h0
    have hDA (z : P) : D (A z) = C (D z) := by
      simp only [D, LinearMap.coe_toContinuousLinearMap', diagonal_apply, map_sum, map_smul,
        mul_smul, hAC]
    have hXA : X (A z) = C (X z) := by simp only [X, A.norm_map, ← map_smul, hDA]
    have hχA : χ (A z) = χ z := by simp only [χ, A.norm_map]
    have hρA : ρ (A z) = ρ z := by simp only [ρ, hχA, A.norm_map]
    have hv₀A : v₀ (A z) = C (v₀ z) := by
      simp only [v₀, A.norm_map, ← map_smul]
      exact hvA _ (hmem h0).1 (hmem h0).2
    have hw₀A : w₀ (A z) = C (w₀ z) := by simp only [w₀, hv₀A, hXA, map_mul, map_turn]
    rw [hw h1, hw h0, hρA, hχA, hXA, hw₀A, ← map_smul A, hvA _ (hρz hz h0).1 (hρz hz h0).2]
    simp only [map_mul, map_inv₀, map_turn, map_smul]

end FurtherProofs.Orbifold
