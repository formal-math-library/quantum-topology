/-
The hyperboloid model in the coordinates of the upper half-space.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron
import Canon.Lemmas.Hyperbolic.UpperHalfSpaceVolume
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Minkowski space of the upper half-space

The map `UpperHalfSpace.toMinkowski` identifies the upper half-space with the upper sheet of the
hyperboloid of vectors of Minkowski square `1`.  An orthonormal frame of Minkowski space with a
future time vector gives a bijection of the upper half-space that preserves the pairing, and every
such bijection preserves the hyperbolic measure.  A hyperplane section has measure zero.

## Main results

* `UpperHalfSpace.exists_toMinkowski_eq`: every point of the sheet comes from a point.
* `UpperHalfSpace.exists_equiv_of_frame`: the motion given by a frame.
* `UpperHalfSpace.hyperbolicMeasure_image_of_pairing`: such motions preserve the volume.
* `UpperHalfSpace.hyperbolicMeasure_hyperplane`: hyperplane sections are null.
-/

noncomputable section

open MeasureTheory Real Set

namespace UpperHalfSpace

/-- The Minkowski pairing is symmetric. -/
theorem minkowskiPairing_comm (x y : Fin 4 → ℝ) :
    minkowskiPairing x y = minkowskiPairing y x := by
  simp only [minkowskiPairing]; ring

/-- The Minkowski pairing is additive in the first vector. -/
theorem minkowskiPairing_add_left (x x' y : Fin 4 → ℝ) :
    minkowskiPairing (x + x') y = minkowskiPairing x y + minkowskiPairing x' y := by
  simp only [minkowskiPairing, Pi.add_apply]; ring

/-- The Minkowski pairing is additive in the second vector. -/
theorem minkowskiPairing_add_right (x y y' : Fin 4 → ℝ) :
    minkowskiPairing x (y + y') = minkowskiPairing x y + minkowskiPairing x y' := by
  simp only [minkowskiPairing, Pi.add_apply]; ring

/-- The Minkowski pairing takes differences in the first vector to differences. -/
theorem minkowskiPairing_sub_left (x x' y : Fin 4 → ℝ) :
    minkowskiPairing (x - x') y = minkowskiPairing x y - minkowskiPairing x' y := by
  simp only [minkowskiPairing, Pi.sub_apply]; ring

/-- The Minkowski pairing takes differences in the second vector to differences. -/
theorem minkowskiPairing_sub_right (x y y' : Fin 4 → ℝ) :
    minkowskiPairing x (y - y') = minkowskiPairing x y - minkowskiPairing x y' := by
  simp only [minkowskiPairing, Pi.sub_apply]; ring

/-- The Minkowski pairing is homogeneous in the first vector. -/
theorem minkowskiPairing_smul_left (c : ℝ) (x y : Fin 4 → ℝ) :
    minkowskiPairing (c • x) y = c * minkowskiPairing x y := by
  simp only [minkowskiPairing, Pi.smul_apply, smul_eq_mul]; ring

/-- The Minkowski pairing is homogeneous in the second vector. -/
theorem minkowskiPairing_smul_right (c : ℝ) (x y : Fin 4 → ℝ) :
    minkowskiPairing x (c • y) = c * minkowskiPairing x y := by
  simp only [minkowskiPairing, Pi.smul_apply, smul_eq_mul]; ring

/-- The Minkowski pairing commutes with sums in the first vector. -/
theorem minkowskiPairing_sum_left {ι : Type*} (s : Finset ι) (v : ι → Fin 4 → ℝ) (y : Fin 4 → ℝ) :
    minkowskiPairing (∑ i ∈ s, v i) y = ∑ i ∈ s, minkowskiPairing (v i) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [minkowskiPairing]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, minkowskiPairing_add_left, ih]

/-- The Minkowski pairing commutes with sums in the second vector. -/
theorem minkowskiPairing_sum_right {ι : Type*} (s : Finset ι) (x : Fin 4 → ℝ)
    (v : ι → Fin 4 → ℝ) :
    minkowskiPairing x (∑ i ∈ s, v i) = ∑ i ∈ s, minkowskiPairing x (v i) := by
  simp_rw [minkowskiPairing_comm x, minkowskiPairing_sum_left]

/-- The sum of the products of the space coordinates is at most the product of their lengths. -/
theorem sq_space_le (x y : Fin 4 → ℝ) :
    (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
  nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1),
    sq_nonneg (x 2 * y 3 - x 3 * y 2)]

/-- A future causal vector pairs positively with a future timelike vector. -/
theorem minkowskiPairing_pos {x y : Fin 4 → ℝ} (hx : 0 ≤ minkowskiPairing x x) (hx0 : 0 < x 0)
    (hy : 0 < minkowskiPairing y y) (hy0 : 0 < y 0) : 0 < minkowskiPairing x y := by
  simp only [minkowskiPairing] at *
  have h := sq_space_le x y
  have h1 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 := by nlinarith
  have h2 : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < y 0 ^ 2 := by nlinarith
  have h3 : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 < (x 0 * y 0) ^ 2 := by
    have := mul_le_mul h1 le_rfl (by positivity) (sq_nonneg (x 0))
    nlinarith [mul_lt_mul_of_pos_left h2 (pow_pos hx0 2)]
  nlinarith [abs_lt_of_sq_lt_sq h3 (mul_pos hx0 hy0).le,
    le_abs_self (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)]

/-- A nonzero vector orthogonal to a timelike vector is spacelike. -/
theorem minkowskiPairing_self_neg {x y : Fin 4 → ℝ} (hx : x ≠ 0) (hy : 0 < minkowskiPairing y y)
    (h : minkowskiPairing x y = 0) : minkowskiPairing x x < 0 := by
  by_contra hc
  push Not at hc
  simp only [minkowskiPairing] at hy h hc
  have hs := sq_space_le x y
  have hy0 : 0 < y 0 ^ 2 := by nlinarith
  have h1 : x 1 * y 1 + x 2 * y 2 + x 3 * y 3 = x 0 * y 0 := by linarith
  rw [h1, mul_pow] at hs
  have hx0 : x 0 = 0 := by
    by_contra h0
    have : 0 < x 0 ^ 2 := by positivity
    nlinarith
  rw [hx0] at hc
  have h2 : x 1 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 1)]
  have h3 : x 2 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 1)]
  have h4 : x 3 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 1)]
  exact hx (funext fun i => by fin_cases i <;> assumption)

/-- A point of the half-space has square one. -/
theorem toMinkowski_self (p : UpperHalfSpace) :
    minkowskiPairing (toMinkowski p) (toMinkowski p) = 1 := by
  have := p.height_pos
  simp only [minkowskiPairing, toMinkowski, Matrix.cons_val]
  field_simp
  ring

/-- A point of the half-space lies on the future sheet. -/
theorem toMinkowski_zero_pos (p : UpperHalfSpace) : 0 < toMinkowski p 0 := by
  have := p.height_pos
  simp only [toMinkowski, Matrix.cons_val]
  positivity

/-- The map to Minkowski space is injective. -/
theorem toMinkowski_injective : Function.Injective toMinkowski := fun p q h => by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3
  have hp := p.height_pos; have hq := q.height_pos
  simp only [toMinkowski, Matrix.cons_val] at h0 h1 h2 h3
  have ht : p.1 2 = q.1 2 := by
    field_simp at h0 h3
    nlinarith
  rw [ht, div_left_inj' hq.ne'] at h1 h2
  ext i
  fin_cases i <;> assumption

/-- Every vector of the upper sheet of the hyperboloid is the vector of a point. -/
theorem exists_toMinkowski_eq {x : Fin 4 → ℝ} (hx : minkowskiPairing x x = 1) (h0 : 0 < x 0) :
    ∃ p : UpperHalfSpace, toMinkowski p = x := by
  simp only [minkowskiPairing] at hx
  have hd : 0 < x 0 - x 3 := by
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0 - x 3)]
  refine ⟨⟨!₂[x 1 / (x 0 - x 3), x 2 / (x 0 - x 3), 1 / (x 0 - x 3)],
    by simp [hd]⟩, funext fun i => ?_⟩
  fin_cases i <;> simp [toMinkowski] <;> field_simp <;> nlinarith

/-- The half-space embeds measurably. -/
theorem measurableEmbedding_coe : MeasurableEmbedding fun p : UpperHalfSpace => p.coe := by
  have hrange : Set.range (fun p : UpperHalfSpace => p.coe) =
      {v : EuclideanSpace ℝ (Fin 3) | 0 < v (Fin.last 2)} := by
    ext v; exact ⟨fun ⟨p, hp⟩ => hp ▸ p.last_pos, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  refine ⟨fun p q h => UpperHalfSpace.ext h, Measurable.of_comap_le le_rfl, ?_⟩
  rintro _ ⟨t, ht', rfl⟩
  rw [Set.image_preimage_eq_inter_range, hrange]
  exact ht'.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-- The point `(x + i y, t)` of the model on `ℂ × ℝ`. -/
def toCoord : UpperHalfSpace ≃ᵐ Hyperbolic.UpperHalfSpace where
  toFun p := ⟨(⟨p.1 0, p.1 1⟩, p.1 2), p.height_pos⟩
  invFun q := ⟨!₂[q.z.re, q.z.im, q.t], by simpa using q.t_pos⟩
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv q := rfl
  measurable_toFun := by
    have hi : ∀ i, Measurable fun p : UpperHalfSpace => p.1 i := fun i =>
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i).measurable.comp
        measurableEmbedding_coe.measurable
    exact Measurable.subtype_mk (((Complex.equivRealProdCLM.symm.continuous.measurable).comp
      ((hi 0).prodMk (hi 1))).prodMk (hi 2))
  measurable_invFun := by
    refine measurableEmbedding_coe.measurable_comp_iff.1 ?_
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
    have hz : Measurable fun q : Hyperbolic.UpperHalfSpace => q.z :=
      measurable_fst.comp measurable_subtype_coe
    fin_cases i
    exacts [Complex.measurable_re.comp hz, Complex.measurable_im.comp hz,
      measurable_snd.comp measurable_subtype_coe]

/-- The hyperbolic measure in the coordinates of the model on `ℂ × ℝ`. -/
theorem hyperbolicMeasure_preimage_toCoord {s : Set Hyperbolic.UpperHalfSpace}
    (hs : MeasurableSet s) : hyperbolicMeasure (toCoord ⁻¹' s) = volume s := by
  rw [← Measure.map_apply toCoord.measurable hs,
    map_hyperbolicMeasure toCoord (fun _ => rfl) (fun _ => rfl)]
  rfl

/-- The horizontal coordinate of a point. -/
theorem toCoord_z (p : UpperHalfSpace) : (toCoord p).z = ⟨p.1 0, p.1 1⟩ := rfl

/-- The height of a point. -/
theorem toCoord_t (p : UpperHalfSpace) : (toCoord p).t = p.1 2 := rfl

/-- The hyperbolic cosine of a distance is the Minkowski pairing. -/
theorem cosh_dist_toCoord (p q : UpperHalfSpace) :
    cosh (dist (toCoord p) (toCoord q)) = minkowskiPairing (toMinkowski p) (toMinkowski q) := by
  have := p.height_pos; have := q.height_pos
  rw [Hyperbolic.UpperHalfSpace.cosh_dist]
  simp only [toCoord_z, toCoord_t,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, minkowskiPairing, toMinkowski,
    Matrix.cons_val]
  field_simp
  ring

/-- A bijection of the upper half-space that preserves the pairing preserves the measure. -/
theorem hyperbolicMeasure_image_of_pairing (f : UpperHalfSpace ≃ UpperHalfSpace)
    (hf : ∀ p q, minkowskiPairing (toMinkowski (f p)) (toMinkowski (f q)) =
      minkowskiPairing (toMinkowski p) (toMinkowski q)) {s : Set UpperHalfSpace}
    (hs : MeasurableSet s) : hyperbolicMeasure (f '' s) = hyperbolicMeasure s := by
  let g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace :=
    IsometryEquiv.mk ((toCoord.toEquiv.symm.trans f).trans toCoord.toEquiv)
      (Isometry.of_dist_eq fun a b => by
        obtain ⟨a, rfl⟩ := toCoord.surjective a
        obtain ⟨b, rfl⟩ := toCoord.surjective b
        have h : cosh (dist (toCoord (f a)) (toCoord (f b))) =
            cosh (dist (toCoord a) (toCoord b)) := by
          rw [cosh_dist_toCoord, cosh_dist_toCoord, hf]
        simpa [abs_of_nonneg dist_nonneg] using le_antisymm (cosh_le_cosh.1 h.le)
          (cosh_le_cosh.1 h.ge))
  have hm : MeasurableSet (toCoord '' s) := toCoord.measurableSet_image.2 hs
  have e : f '' s = toCoord ⁻¹' (g '' (toCoord '' s)) := by
    rw [← image_comp]
    have : (g ∘ toCoord : UpperHalfSpace → _) = toCoord ∘ f := funext fun p => by simp [g]
    rw [this, image_comp, toCoord.injective.preimage_image]
  rw [e, hyperbolicMeasure_preimage_toCoord
      (Hyperbolic.UpperHalfSpace.measurableSet_image_isometryEquiv g hm),
    Hyperbolic.UpperHalfSpace.volume_image_isometryEquiv,
    ← hyperbolicMeasure_preimage_toCoord hm, toCoord.injective.preimage_image]

/-- A frame of Minkowski space is a basis: the pairing is the sum of the products of the
coordinates in the frame, with signs. -/
theorem minkowskiPairing_frame (e : Fin 4 → Fin 4 → ℝ)
    (he : ∀ i j, minkowskiPairing (e i) (e j) =
      if i = j then (if i = 0 then 1 else -1) else 0) (x y : Fin 4 → ℝ) :
    minkowskiPairing x y = minkowskiPairing x (e 0) * minkowskiPairing y (e 0) -
      minkowskiPairing x (e 1) * minkowskiPairing y (e 1) -
      minkowskiPairing x (e 2) * minkowskiPairing y (e 2) -
      minkowskiPairing x (e 3) * minkowskiPairing y (e 3) := by
  set η : Fin 4 → ℝ := ![1, -1, -1, -1] with hη
  set D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal η
  set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of e
  have hp : ∀ u v : Fin 4 → ℝ, minkowskiPairing u v = ∑ i, η i * (u i * v i) := fun u v => by
    simp only [minkowskiPairing, Fin.sum_univ_four, hη, Matrix.cons_val]; ring
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp [hη]
  have h1 : M * (D * M.transpose * D) = 1 := by
    have h2 : M * D * M.transpose = D := Matrix.ext fun i j => by
      rw [Matrix.mul_apply]
      simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply, M, Matrix.of_apply]
      rw [Matrix.diagonal_apply]
      have := he i j
      rw [hp] at this
      calc ∑ k, e i k * η k * e j k = ∑ k, η k * (e i k * e j k) := by
            simp_rw [mul_assoc, mul_left_comm]
        _ = _ := this
        _ = _ := by fin_cases i <;> simp [hη]
    calc M * (D * M.transpose * D) = M * D * M.transpose * D := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [h2, hDD]
  have h3 := mul_eq_one_comm.1 h1
  have h4 : M.transpose * D * M = D := by
    calc M.transpose * D * M = (D * D) * (M.transpose * D * M) := by rw [hDD, one_mul]
      _ = D * (D * M.transpose * D * M) := by simp [Matrix.mul_assoc]
      _ = D := by rw [h3, mul_one]
  have key : ∀ a b, e 0 a * e 0 b - e 1 a * e 1 b - e 2 a * e 2 b - e 3 a * e 3 b =
      if a = b then η a else 0 := fun a b => by
    have := congrFun (congrFun h4 a) b
    rw [Matrix.mul_apply, Fin.sum_univ_four] at this
    simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply, M, Matrix.of_apply,
      Matrix.diagonal_apply, hη, Matrix.cons_val] at this
    rw [← this]; ring
  have k00 := key 0 0
  have k01 := key 0 1
  have k02 := key 0 2
  have k03 := key 0 3
  have k10 := key 1 0
  have k11 := key 1 1
  have k12 := key 1 2
  have k13 := key 1 3
  have k20 := key 2 0
  have k21 := key 2 1
  have k22 := key 2 2
  have k23 := key 2 3
  have k30 := key 3 0
  have k31 := key 3 1
  have k32 := key 3 2
  have k33 := key 3 3
  simp only [hη, Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq] at *
  simp only [minkowskiPairing]
  linear_combination -((1 * 1 * (x 0 * y 0)) * k00 +
    (1 * (-1) * (x 0 * y 1)) * k01 +
    (1 * (-1) * (x 0 * y 2)) * k02 +
    (1 * (-1) * (x 0 * y 3)) * k03 +
    ((-1) * 1 * (x 1 * y 0)) * k10 +
    ((-1) * (-1) * (x 1 * y 1)) * k11 +
    ((-1) * (-1) * (x 1 * y 2)) * k12 +
    ((-1) * (-1) * (x 1 * y 3)) * k13 +
    ((-1) * 1 * (x 2 * y 0)) * k20 +
    ((-1) * (-1) * (x 2 * y 1)) * k21 +
    ((-1) * (-1) * (x 2 * y 2)) * k22 +
    ((-1) * (-1) * (x 2 * y 3)) * k23 +
    ((-1) * 1 * (x 3 * y 0)) * k30 +
    ((-1) * (-1) * (x 3 * y 1)) * k31 +
    ((-1) * (-1) * (x 3 * y 2)) * k32 +
    ((-1) * (-1) * (x 3 * y 3)) * k33)

/-- The motion of the upper half-space given by a frame with a future time vector. -/
theorem exists_equiv_of_frame (e : Fin 4 → Fin 4 → ℝ)
    (he : ∀ i j, minkowskiPairing (e i) (e j) =
      if i = j then (if i = 0 then 1 else -1) else 0) (h0 : 0 < e 0 0) :
    ∃ f : UpperHalfSpace ≃ UpperHalfSpace,
      (∀ p q, minkowskiPairing (toMinkowski (f p)) (toMinkowski (f q)) =
        minkowskiPairing (toMinkowski p) (toMinkowski q)) ∧
      ∀ p, toMinkowski (f p) = ![minkowskiPairing (toMinkowski p) (e 0),
        -minkowskiPairing (toMinkowski p) (e 1), -minkowskiPairing (toMinkowski p) (e 2),
        -minkowskiPairing (toMinkowski p) (e 3)] := by
  have hL : ∀ x y : Fin 4 → ℝ, minkowskiPairing
      ![minkowskiPairing x (e 0), -minkowskiPairing x (e 1), -minkowskiPairing x (e 2),
        -minkowskiPairing x (e 3)]
      ![minkowskiPairing y (e 0), -minkowskiPairing y (e 1), -minkowskiPairing y (e 2),
        -minkowskiPairing y (e 3)] = minkowskiPairing x y := fun x y => by
    rw [minkowskiPairing_frame e he x y, minkowskiPairing]
    simp only [Matrix.cons_val]; ring
  have h00 : minkowskiPairing (e 0) (e 0) = 1 := by simp [he]
  have : ∀ p : UpperHalfSpace, ∃ q : UpperHalfSpace, toMinkowski q = ![minkowskiPairing
      (toMinkowski p) (e 0), -minkowskiPairing (toMinkowski p) (e 1),
      -minkowskiPairing (toMinkowski p) (e 2), -minkowskiPairing (toMinkowski p) (e 3)] := fun p =>
    exists_toMinkowski_eq (by rw [hL, toMinkowski_self]) (by
      simpa using minkowskiPairing_pos ((toMinkowski_self p).symm ▸ zero_le_one)
        (toMinkowski_zero_pos p) (h00.symm ▸ one_pos) h0)
  choose g hg using this
  have hinj : Function.Injective g := fun p q h => toMinkowski_injective <| funext fun i => by
    have hr : ∀ r : Fin 4 → ℝ, minkowskiPairing (toMinkowski p) r =
        minkowskiPairing (toMinkowski q) r := fun r => by
      rw [← hL _ r, ← hL _ r, ← hg, ← hg, h]
    fin_cases i
    · simpa [minkowskiPairing] using hr ![1, 0, 0, 0]
    · simpa [minkowskiPairing] using hr ![0, 1, 0, 0]
    · simpa [minkowskiPairing] using hr ![0, 0, 1, 0]
    · simpa [minkowskiPairing] using hr ![0, 0, 0, 1]
  have hsur : Function.Surjective g := fun q => by
    set y := toMinkowski q
    set x : Fin 4 → ℝ := y 0 • e 0 + y 1 • e 1 + y 2 • e 2 + y 3 • e 3 with hx
    have hxe : ∀ i, minkowskiPairing x (e i) = y i * (if i = 0 then 1 else -1) := fun i => by
      simp only [hx, minkowskiPairing_add_left, minkowskiPairing_smul_left, he]
      fin_cases i <;> simp
    have hxx : minkowskiPairing x x = 1 := by
      have h : minkowskiPairing y y = 1 := toMinkowski_self q
      rw [minkowskiPairing_frame e he, hxe, hxe, hxe, hxe]
      simp only [minkowskiPairing] at h
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
      linarith
    have hx0 : 0 < x 0 := by
      rcases lt_trichotomy (x 0) 0 with h | h | h
      · have hp := minkowskiPairing_pos (x := -x) (y := e 0)
          (by simp only [minkowskiPairing, Pi.neg_apply] at hxx ⊢; linarith) (by simpa using h)
          (by rw [h00]; norm_num) h0
        have h1 := hxe 0
        simp only [minkowskiPairing, Pi.neg_apply, ↓reduceIte] at hp h1
        have := toMinkowski_zero_pos q
        linarith
      · simp only [minkowskiPairing, h] at hxx
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      · exact h
    obtain ⟨p, hp⟩ := exists_toMinkowski_eq hxx hx0
    refine ⟨p, toMinkowski_injective ?_⟩
    rw [hg, hp, hxe, hxe, hxe, hxe]
    funext i; fin_cases i <;> simp [y]
  refine ⟨Equiv.ofBijective g ⟨hinj, hsur⟩, fun p q => ?_, hg⟩
  show minkowskiPairing (toMinkowski (g p)) (toMinkowski (g q)) = _
  rw [hg, hg, hL]

/-- A hyperplane through the origin cuts the upper half-space in a null set. -/
theorem hyperbolicMeasure_hyperplane {n : Fin 4 → ℝ} (hn : n ≠ 0) :
    hyperbolicMeasure {p : UpperHalfSpace | minkowskiPairing (toMinkowski p) n = 0} = 0 := by
  set E : Set (EuclideanSpace ℝ (Fin 3)) := {v | (n 0 - n 3) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
    2 * (n 1 * v 0 + n 2 * v 1) + (n 0 + n 3) = 0}
  have hE : volume E = 0 := by
    have hm : MeasurableSet E := by
      refine measurableSet_eq_fun ?_ measurable_const
      exact (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => _).measurable
    let ψ := ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)))
    have hψ : MeasurePreserving ψ volume volume :=
      (PiLp.volume_preserving_ofLp (Fin 3)).trans
        (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))
    set F : Set (ℝ × (Fin 2 → ℝ)) := {q | (n 0 - n 3) * (q.2 0 ^ 2 + q.2 1 ^ 2 + q.1 ^ 2) -
      2 * (n 1 * q.2 0 + n 2 * q.2 1) + (n 0 + n 3) = 0}
    have hEF : E = ψ ⁻¹' F := by
      ext v
      simp [E, F, ψ, MeasurableEquiv.piFinSuccAbove, Fin.removeNth]
      rfl
    have hFm : MeasurableSet F :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    rw [hEF, hψ.measure_preimage hFm.nullMeasurableSet, Measure.volume_eq_prod]
    by_cases h : n 0 - n 3 = 0
    · by_cases h' : n 1 = 0 ∧ n 2 = 0
      · refine measure_mono_null (t := ∅) (fun q hq => ?_) measure_empty
        simp only [F, mem_ofPred_eq, h, h'.1, h'.2] at hq
        exact absurd (funext fun i => by fin_cases i <;> simp <;> linarith [h'.1, h'.2]) hn
      · set l : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := n 1 • LinearMap.proj 0 + n 2 • LinearMap.proj 1 with hl
        have hl0 : LinearMap.ker l ≠ ⊤ := fun ht => by
          rw [LinearMap.ker_eq_top] at ht
          refine h' ⟨?_, ?_⟩
          · simpa [hl] using LinearMap.congr_fun ht ![1, 0]
          · simpa [hl] using LinearMap.congr_fun ht ![0, 1]
        have hline : volume {w : Fin 2 → ℝ | 2 * (n 1 * w 0 + n 2 * w 1) = n 0 + n 3} = 0 := by
          rcases Set.eq_empty_or_nonempty
              {w : Fin 2 → ℝ | 2 * (n 1 * w 0 + n 2 * w 1) = n 0 + n 3} with he | ⟨w₀, hw₀⟩
          · rw [he, measure_empty]
          refine measure_mono_null (t := (fun w => w + w₀) '' (LinearMap.ker l : Set (Fin 2 → ℝ)))
            (fun w hw => ⟨w - w₀, ?_, sub_add_cancel w w₀⟩) ?_
          · simp only [mem_ofPred_eq] at hw hw₀
            simp [hl]
            linarith
          · rw [image_add_right, measure_preimage_add_right]
            exact Measure.addHaar_submodule volume _ hl0
        refine measure_mono_null (t := (univ : Set ℝ) ×ˢ
          {w : Fin 2 → ℝ | 2 * (n 1 * w 0 + n 2 * w 1) = n 0 + n 3}) (fun q hq => ?_) ?_
        · simp only [F, mem_ofPred_eq, h] at hq
          exact ⟨trivial, show _ = _ by linarith⟩
        · rw [Measure.prod_prod, hline, mul_zero]
    · have hG : MeasurableSet (Prod.swap ⁻¹' F) := measurable_swap hFm
      rw [show F = Prod.swap ⁻¹' (Prod.swap ⁻¹' F) from rfl,
        Measure.measurePreserving_swap.measure_preimage hG.nullMeasurableSet,
        Measure.measure_prod_null hG]
      refine Filter.Eventually.of_forall fun w => ?_
      set c : ℝ := (2 * (n 1 * w 0 + n 2 * w 1) - (n 0 + n 3)) / (n 0 - n 3) - w 0 ^ 2 - w 1 ^ 2
      refine Set.Finite.measure_zero (Set.Finite.subset (Set.toFinite ({√c, -√c} : Set ℝ)) ?_) _
      intro t ht
      simp only [mem_preimage, Prod.swap_prod_mk, F, mem_ofPred_eq] at ht
      have hc : c = t ^ 2 := by
        simp only [c]
        field_simp
        linarith
      rw [hc, Real.sqrt_sq_eq_abs]
      rcases abs_choice t with h' | h' <;> simp [h']
  refine (withDensity_absolutelyContinuous _ _) ?_
  rw [measurableEmbedding_coe.comap_apply]
  refine measure_mono_null ?_ hE
  rintro _ ⟨p, hp, rfl⟩
  have := p.height_pos
  simp only [mem_ofPred_eq, minkowskiPairing, toMinkowski, Matrix.cons_val] at hp
  field_simp at hp
  show _ = _
  linarith

end UpperHalfSpace
