/-
Planes and points at infinity in the hyperboloid model.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Sphere
import Canon.Lemmas.Hyperbolic.VisualSphere.Basic

/-!
# Planes and points at infinity in the hyperboloid model

An oriented plane is a vector of Lorentz square one in `ℝ⁴`, and its function is twice the Lorentz
product with it.  A point of the Riemann sphere is a future null direction: the point `z` stands
for `((1 + |z|²) / 2, Re z, Im z, (|z|² - 1) / 2)`, and the Lorentz product of two such vectors is
minus half the square of the Euclidean distance.  The Lorentz transformation of an isometry acts
on these directions as the isometry does on the sphere.

## Main definitions and results

* `Hyperbolic.Wall.normalVector`, `Hyperbolic.nullLift`, `Hyperbolic.nullPoint`.
* `Hyperbolic.lorentz_nullLift`: the Euclidean distance.
* `Hyperbolic.nullPoint_lorentzMap`: equivariance.
* `Hyperbolic.unitLift`, `Hyperbolic.continuousOn_nullPoint`: the correspondence is continuous.
* `Hyperbolic.det_nullLift`: the volume spanned by a null vector, its derivatives and a vector.
-/

open Filter Topology Complex
open scoped OnePoint

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

namespace Wall

variable (u v : Wall)

/-- The unit spacelike vector of an oriented plane. -/
def normalVector : Fin 4 → ℝ := ![-(u.a + u.d) / 2, u.b.re, u.b.im, (u.a - u.d) / 2]

/-- The function of a plane is twice the product with its vector. -/
theorem value_eq_lorentz (p : UpperHalfSpace) :
    u.value p = 2 * lorentz u.normalVector (toHyperboloid p) := by
  have := p.t_pos.ne'
  simp only [value, coordN, coordW, coordD, lorentz_apply, normalVector, toHyperboloid,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp
  ring

/-- The product of two planes is the product of their vectors. -/
theorem inner_eq_lorentz : u.inner v = lorentz u.normalVector v.normalVector := by
  simp only [inner, lorentz_apply, normalVector, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The vector of a plane has Lorentz square one. -/
theorem lorentz_normalVector_self : lorentz u.normalVector u.normalVector = 1 := by
  rw [← inner_eq_lorentz, inner_self]

end Wall

/-- The null vector of a point of the Riemann sphere. -/
def nullLift (w : OnePoint ℂ) : Fin 4 → ℝ :=
  w.elim ![1 / 2, 0, 0, 1 / 2]
    fun z => ![(1 + normSq z) / 2, z.re, z.im, (normSq z - 1) / 2]

/-- The null vector of a finite point. -/
@[simp]
theorem nullLift_coe (z : ℂ) :
    nullLift (z : OnePoint ℂ) = ![(1 + normSq z) / 2, z.re, z.im, (normSq z - 1) / 2] := rfl

/-- The null vector of `∞`. -/
@[simp]
theorem nullLift_infty : nullLift ∞ = ![1 / 2, 0, 0, 1 / 2] := rfl

/-- The function of a plane at infinity is twice the product with its vector. -/
theorem Wall.idealValue_eq_lorentz (u : Wall) (w : OnePoint ℂ) :
    u.idealValue w = 2 * lorentz u.normalVector (nullLift w) := by
  induction w using OnePoint.rec with
  | infty =>
    simp only [idealValue_infty, nullLift_infty, lorentz_apply, normalVector,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  | coe z =>
    simp only [idealValue_coe, boundaryValue, nullLift_coe, lorentz_apply, normalVector,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, normSq_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring

/-- The product of two null vectors is minus half the square of the distance. -/
theorem lorentz_nullLift (z w : ℂ) :
    lorentz (nullLift (z : OnePoint ℂ)) (nullLift (w : OnePoint ℂ)) = -(‖z - w‖ ^ 2 / 2) := by
  simp only [Complex.sq_norm, nullLift_coe, lorentz_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, normSq_apply, sub_re, sub_im]
  ring

/-- A null vector is null. -/
theorem lorentz_nullLift_self (w : OnePoint ℂ) : lorentz (nullLift w) (nullLift w) = 0 := by
  induction w using OnePoint.rec with
  | infty => simp [lorentz_apply]
  | coe z =>
    rw [lorentz_nullLift]
    simp

/-- A null vector points to the future. -/
theorem nullLift_zero_pos (w : OnePoint ℂ) : 0 < nullLift w 0 := by
  induction w using OnePoint.rec with
  | infty => simp
  | coe z =>
    simp only [nullLift_coe, Matrix.cons_val_zero]
    linarith [normSq_nonneg z]

/-- The null vector depends continuously on the finite point. -/
theorem continuous_nullLift_coe : Continuous fun z : ℂ => nullLift (z : OnePoint ℂ) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The point of the sphere of a future null vector. -/
def nullPoint (v : Fin 4 → ℝ) : OnePoint ℂ :=
  if v 0 = v 3 then ∞ else ((⟨v 1 / (v 0 - v 3), v 2 / (v 0 - v 3)⟩ : ℂ) : OnePoint ℂ)

/-- A vector with distinct extreme coordinates has a finite point. -/
theorem nullPoint_of_ne {v : Fin 4 → ℝ} (h : v 0 ≠ v 3) :
    nullPoint v = ((⟨v 1 / (v 0 - v 3), v 2 / (v 0 - v 3)⟩ : ℂ) : OnePoint ℂ) := if_neg h

/-- Only the multiples of the null vector of `∞` have `∞` as their point. -/
theorem nullPoint_eq_infty_iff {v : Fin 4 → ℝ} : nullPoint v = ∞ ↔ v 0 = v 3 := by
  refine ⟨fun h => not_not.1 fun hne => ?_, fun h => if_pos h⟩
  rw [nullPoint_of_ne hne] at h
  exact OnePoint.coe_ne_infty _ h

/-- A positive multiple has the same point. -/
theorem nullPoint_smul {c : ℝ} (hc : c ≠ 0) (v : Fin 4 → ℝ) : nullPoint (c • v) = nullPoint v := by
  simp only [nullPoint, Pi.smul_apply, smul_eq_mul, mul_right_inj' hc, ← mul_sub,
    mul_div_mul_left _ _ hc]

/-- The point of a null vector. -/
@[simp]
theorem nullPoint_nullLift (w : OnePoint ℂ) : nullPoint (nullLift w) = w := by
  induction w using OnePoint.rec with
  | infty => simp [nullPoint]
  | coe z =>
    have h : (1 + normSq z) / 2 - (normSq z - 1) / 2 = 1 := by ring
    rw [nullPoint_of_ne (by simp; linarith)]
    simp [h]

/-- A future causal vector has `v 3 ≤ v 0`. -/
theorem apply_three_le {v : Fin 4 → ℝ} (hv : lorentz v v ≤ 0) (h0 : 0 ≤ v 0) : v 3 ≤ v 0 := by
  rw [lorentz_apply] at hv
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

/-- A future null vector is a positive multiple of the null vector of its point. -/
theorem exists_smul_nullLift {v : Fin 4 → ℝ} (hv : lorentz v v = 0) (h0 : 0 < v 0) :
    ∃ c > (0 : ℝ), v = c • nullLift (nullPoint v) := by
  have hle := apply_three_le hv.le h0.le
  rw [lorentz_apply] at hv
  rcases eq_or_ne (v 0) (v 3) with h | h
  · rw [nullPoint_eq_infty_iff.2 h]
    refine ⟨2 * v 0, by linarith, ?_⟩
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1)]
    funext i
    fin_cases i <;> simp [h1, h2, ← h] <;> ring
  · have hd : 0 < v 0 - v 3 := by
      rcases lt_or_gt_of_ne h with h | h <;> linarith
    refine ⟨v 0 - v 3, hd, ?_⟩
    rw [nullPoint_of_ne h]
    funext i
    fin_cases i <;> simp [normSq_mk] <;> field_simp <;> linarith

/-- Multiples of points of the hyperboloid which tend to a future null vector, the factors
tending to zero, come from points tending to the point of that vector. -/
theorem tendsto_idealNhds_nullPoint {α : Type*} {l : Filter α} {c : α → ℝ} {q : α → UpperHalfSpace}
    {v : Fin 4 → ℝ} (hc : ∀ᶠ a in l, 0 < c a) (hc0 : Tendsto c l (𝓝 0))
    (h0 : 0 < v 0)
    (h : Tendsto (fun a => c a • toHyperboloid (q a)) l (𝓝 v)) :
    Tendsto q l (idealNhds (nullPoint v)) := by
  have hi : ∀ i, Tendsto (fun a => c a * toHyperboloid (q a) i) l (𝓝 (v i)) := fun i => by
    simpa [Function.comp_def] using ((continuous_apply i).tendsto v).comp h
  have hD : Tendsto (fun a => c a / (q a).t) l (𝓝 (v 0 - v 3)) := by
    refine ((hi 0).sub (hi 3)).congr fun a => ?_
    have := (q a).t_pos.ne'
    simp only [toHyperboloid, Matrix.cons_val_zero, Matrix.cons_val]
    field_simp
    ring
  have hN : Tendsto (fun a => c a * ((normSq (q a).z + (q a).t ^ 2) / (q a).t)) l
      (𝓝 (v 0 + v 3)) := by
    refine ((hi 0).add (hi 3)).congr fun a => ?_
    have := (q a).t_pos.ne'
    simp only [toHyperboloid, Matrix.cons_val_zero, Matrix.cons_val]
    field_simp
    ring
  rcases eq_or_ne (v 0) (v 3) with he | he
  · rw [nullPoint_eq_infty_iff.2 he, tendsto_idealNhds_infty_iff,
      ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    rw [he, sub_self] at hD
    have hsq : Tendsto (fun a => normSq (q a).z + (q a).t ^ 2) l atTop := by
      have hD' : Tendsto (fun a => c a / (q a).t) l (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hD, hc.mono fun a ha => div_pos ha (q a).t_pos⟩
      refine ((hN.pos_mul_atTop (by linarith)) hD'.inv_tendsto_nhdsGT_zero).congr' ?_
      filter_upwards [hc] with a ha
      have := (q a).t_pos.ne'
      simp only [Pi.inv_apply]
      field_simp
    refine tendsto_atTop_mono (fun a => ?_)
      ((Real.tendsto_sqrt_atTop.comp hsq).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    set p := q a
    have h1 : ‖p.z‖ ≤ ‖(p.z, p.t)‖ := norm_fst_le (p.z, p.t)
    have h2 : |p.t| ≤ ‖(p.z, p.t)‖ := norm_snd_le (p.z, p.t)
    have h3 : √(normSq p.z + p.t ^ 2) ≤ 2 * ‖(p.z, p.t)‖ := by
      rw [Real.sqrt_le_left (by positivity), normSq_eq_norm_sq, ← sq_abs p.t]
      nlinarith [norm_nonneg p.z, abs_nonneg p.t]
    simp only [Function.comp_apply]
    linarith
  · have hd : v 0 - v 3 ≠ 0 := sub_ne_zero.2 he
    have hquot : ∀ i, Tendsto (fun a => c a * toHyperboloid (q a) i / (c a / (q a).t)) l
        (𝓝 (v i / (v 0 - v 3))) := fun i => (hi i).div hD hd
    have ht : Tendsto (fun a => (q a).t) l (𝓝 0) := by
      have h' := hc0.div hD hd
      rw [zero_div] at h'
      refine h'.congr' ?_
      filter_upwards [hc] with a ha
      simp only [Pi.div_apply]
      field_simp [ha.ne', (q a).t_pos.ne']
    have hre : Tendsto (fun a => (q a).z.re) l (𝓝 (v 1 / (v 0 - v 3))) := by
      refine (hquot 1).congr' ?_
      filter_upwards [hc] with a ha
      have := (q a).t_pos.ne'
      simp only [toHyperboloid, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [ha.ne']
    have him : Tendsto (fun a => (q a).z.im) l (𝓝 (v 2 / (v 0 - v 3))) := by
      refine (hquot 2).congr' ?_
      filter_upwards [hc] with a ha
      have := (q a).t_pos.ne'
      simp only [toHyperboloid, Matrix.cons_val]
      field_simp [ha.ne']
    rw [nullPoint_of_ne he, tendsto_idealNhds_coe_iff]
    refine Tendsto.prodMk_nhds ?_ ht
    exact ((Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
      (hre.prodMk_nhds him)).congr fun a => Complex.ext rfl rfl

/-- The image of a null vector is null. -/
theorem lorentz_lorentzMap_nullLift (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    lorentz (lorentzMap g (nullLift w)) (lorentzMap g (nullLift w)) = 0 := by
  rw [lorentz_lorentzMap, lorentz_nullLift_self]

/-- The image of a null vector points to the future. -/
theorem lorentzMap_nullLift_zero_pos (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    0 < lorentzMap g (nullLift w) 0 := by
  have hv := lorentz_lorentzMap_nullLift g w
  have hneg := lorentz_toHyperboloid_neg (x := basePoint) (lorentz_nullLift_self w)
    (nullLift_zero_pos w)
  rw [← lorentz_lorentzMap g, lorentzMap_toHyperboloid] at hneg
  set v := lorentzMap g (nullLift w)
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h | h
  · have := lorentz_toHyperboloid_neg (x := g basePoint) (u := -v) (by simpa using hv)
      (by simpa using h)
    simp only [map_neg] at this
    linarith
  · rw [lorentz_apply, h] at hv
    rw [lorentz_apply, h, show v 1 = 0 by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)],
      show v 2 = 0 by nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)],
      show v 3 = 0 by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]] at hneg
    simp at hneg

/-- **Equivariance**: the Lorentz transformation of an isometry moves the null directions as the
isometry moves the sphere. -/
theorem nullPoint_lorentzMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    nullPoint (lorentzMap g (nullLift w)) = sphereMap g w := by
  obtain ⟨p, c, hc, hc0, hlim⟩ : ∃ (p : ℕ → UpperHalfSpace) (c : ℕ → ℝ), (∀ n, 0 < c n) ∧
      Tendsto c atTop (𝓝 0) ∧
      Tendsto (fun n => c n • toHyperboloid (p n)) atTop (𝓝 (nullLift w)) := by
    have hε := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    induction w using OnePoint.rec with
    | infty =>
      refine ⟨fun n => mk 0 ((n : ℝ) + 1) n.cast_add_one_pos, fun n => 1 / ((n : ℝ) + 1),
        fun n => Nat.one_div_pos_of_nat, hε, tendsto_pi_nhds.2 fun i => ?_⟩
      fin_cases i
      · refine (((hε.pow 2).add_const 1).div_const 2).congr' ?_ |>.trans ?_
        · exact Eventually.of_forall fun n => by simp [toHyperboloid]; field_simp
        · simp
      · simp [toHyperboloid]
      · simp [toHyperboloid]
      · refine (((hε.pow 2).const_sub 1).div_const 2).congr' ?_ |>.trans ?_
        · exact Eventually.of_forall fun n => by simp [toHyperboloid]; field_simp
        · simp
    | coe z =>
      refine ⟨fun n => mk z (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat,
        fun n => 1 / ((n : ℝ) + 1), fun n => Nat.one_div_pos_of_nat, hε,
        tendsto_pi_nhds.2 fun i => ?_⟩
      fin_cases i
      · refine ((((hε.pow 2).const_add (normSq z)).const_add 1).div_const 2).congr' ?_ |>.trans ?_
        · exact Eventually.of_forall fun n => by simp [toHyperboloid]; field_simp
        · simp
      · refine tendsto_const_nhds.congr' ?_
        exact Eventually.of_forall fun n => by simp [toHyperboloid]; field_simp
      · refine tendsto_const_nhds.congr' ?_
        exact Eventually.of_forall fun n => by simp [toHyperboloid]; field_simp
      · refine ((((hε.pow 2).const_add (normSq z)).sub_const 1).div_const 2).congr' ?_ |>.trans ?_
        · exact Eventually.of_forall fun n => by simp [toHyperboloid]; field_simp
        · simp
  have hL : Continuous (lorentzMap g) :=
    LinearMap.continuous_of_finiteDimensional
      (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
  have h1 : Tendsto (fun n => c n • toHyperboloid (g (p n))) atTop
      (𝓝 (lorentzMap g (nullLift w))) :=
    ((hL.tendsto _).comp hlim).congr fun n => by
      simp [lorentzMap_toHyperboloid]
  have hv := lorentz_lorentzMap_nullLift g w
  have hv0 := lorentzMap_nullLift_zero_pos g w
  have hp := tendsto_idealNhds_nullPoint (Eventually.of_forall hc) hc0
    (nullLift_zero_pos w) hlim
  rw [nullPoint_nullLift] at hp
  exact eq_of_tendsto_idealNhds (tendsto_idealNhds_nullPoint (Eventually.of_forall hc) hc0 hv0 h1)
    ((tendsto_sphereMap g w).comp hp)

/-- The null vector of the image of a point. -/
theorem exists_nullLift_sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    ∃ c > (0 : ℝ), lorentzMap g (nullLift w) = c • nullLift (sphereMap g w) := by
  have hv := lorentz_lorentzMap_nullLift g w
  have hv0 := lorentzMap_nullLift_zero_pos g w
  obtain ⟨c, hc, h⟩ := exists_smul_nullLift hv hv0
  exact ⟨c, hc, by rw [← nullPoint_lorentzMap g w, ← h]⟩

/-- **The volume** spanned by a null vector, its derivatives and a vector is minus the product of
the null vector with that vector. -/
theorem det_nullLift (z : ℂ) (e : Fin 4 → ℝ) :
    Matrix.det !![(1 + normSq z) / 2, z.re, z.im, e 0; z.re, 1, 0, e 1; z.im, 0, 1, e 2;
      (normSq z - 1) / 2, z.re, z.im, e 3] = -lorentz (nullLift (z : OnePoint ℂ)) e := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, lorentz_apply,
    normSq_apply]
  ring

/-- The null vector of a point with time coordinate one. -/
def unitLift (w : OnePoint ℂ) : Fin 4 → ℝ := (nullLift w 0)⁻¹ • nullLift w

/-- The normalised null vector is a positive multiple of the null vector. -/
theorem unitLift_eq_smul (w : OnePoint ℂ) : ∃ c > (0 : ℝ), unitLift w = c • nullLift w :=
  ⟨_, inv_pos.2 (nullLift_zero_pos w), rfl⟩

/-- The normalised null vector has the same point. -/
@[simp]
theorem nullPoint_unitLift (w : OnePoint ℂ) : nullPoint (unitLift w) = w := by
  rw [unitLift, nullPoint_smul (inv_ne_zero (nullLift_zero_pos w).ne'), nullPoint_nullLift]

/-- The normalised null vector depends continuously on the point of the sphere. -/
theorem continuous_unitLift : Continuous unitLift := by
  have hnat : ∀ i, Continuous fun z : ℂ => nullLift (z : OnePoint ℂ) i := fun i =>
    (continuous_apply i).comp continuous_nullLift_coe
  refine (OnePoint.continuous_iff _).2 ⟨?_, continuous_pi fun i => ?_⟩
  · rw [coclosedCompact_eq_cocompact]
    have hn : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    have hs : Tendsto (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹) (cocompact ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
        ((tendsto_pow_atTop two_ne_zero).comp hn))
    have hr : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_inv_atTop_zero.comp hn
    have hle : ∀ x : ℂ → ℝ, (∀ z, |x z| ≤ ‖z‖) →
        Tendsto (fun z => 2 * x z / (1 + normSq z)) (cocompact ℂ) (𝓝 0) := fun x hx => by
      refine squeeze_zero_norm' (a := fun z => 2 * ‖z‖⁻¹) ?_ (by simpa using hr.const_mul 2)
      filter_upwards [hn.eventually_gt_atTop 0] with z hz
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_two, normSq_eq_norm_sq,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2), ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) hz]
      nlinarith [hx z, abs_nonneg (x z)]
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · refine tendsto_const_nhds.congr fun z => ?_
      have := normSq_nonneg z
      simp [unitLift]
      rw [div_self (by linarith)]
    · simpa [unitLift, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using hle re abs_re_le_norm
    · simpa [unitLift, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using hle im abs_im_le_norm
    · have h := (hs.const_mul 2).const_sub 1
      rw [mul_zero, sub_zero] at h
      refine (h.congr fun z => ?_).trans (by simp [unitLift])
      have : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
      simp [unitLift, normSq_eq_norm_sq]
      field_simp
      ring
  · exact ((hnat 0).inv₀ fun z => (nullLift_zero_pos (z : OnePoint ℂ)).ne').mul (hnat i)

/-- The point depends continuously on the future null vector. -/
theorem continuousOn_nullPoint :
    ContinuousOn nullPoint {v | lorentz v v = 0 ∧ 0 < v 0} := by
  rintro v ⟨hv, h0⟩
  rcases eq_or_ne (v 0) (v 3) with he | he
  · rw [ContinuousWithinAt, nullPoint_eq_infty_iff.2 he, OnePoint.nhds_infty_eq,
      coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    rw [tendsto_def]
    intro s hs
    obtain ⟨⟨t, ht, hts⟩, hinf⟩ : (∃ t ∈ Bornology.cobounded ℂ, ((↑) : ℂ → OnePoint ℂ) '' t ⊆ s) ∧
        ∞ ∈ s := by
      obtain ⟨h1, h2⟩ := hs
      exact ⟨mem_map_iff_exists_image.1 h1, h2⟩
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 ht
    have hev : ∀ᶠ u : Fin 4 → ℝ in 𝓝 v, (R ^ 2 + 1) * (u 0 - u 3) < u 0 + u 3 :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by rw [he]; linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with u hu hlt
    rcases eq_or_ne (u 0) (u 3) with hu' | hu'
    · show nullPoint u ∈ s
      rwa [nullPoint_eq_infty_iff.2 hu']
    · show nullPoint u ∈ s
      rw [nullPoint_of_ne hu']
      refine hts ⟨_, hR ?_, rfl⟩
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      have hd : 0 < u 0 - u 3 := by
        have := apply_three_le hu.1.le hu.2.le
        rcases this.lt_or_eq with h | h
        · linarith
        · exact absurd h.symm hu'
      have hu1 := hu.1
      rw [lorentz_apply] at hu1
      refine lt_of_le_of_lt (le_abs_self R) (abs_lt_of_sq_lt_sq ?_ (norm_nonneg _))
      rw [Complex.sq_norm, normSq_mk, div_mul_div_comm, div_mul_div_comm, ← add_div,
        lt_div_iff₀ (by positivity)]
      nlinarith
  · refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.congr_of_eventuallyEq
      (f := fun u : Fin 4 → ℝ => ((⟨u 1 / (u 0 - u 3), u 2 / (u 0 - u 3)⟩ : ℂ) : OnePoint ℂ)) ?_ ?_
    · refine OnePoint.continuous_coe.continuousAt.comp ?_
      refine (Complex.equivRealProdCLM.symm.continuous.continuousAt).comp (f := fun u : Fin 4 → ℝ =>
        (u 1 / (u 0 - u 3), u 2 / (u 0 - u 3))) ?_
      have hden : ContinuousAt (fun u : Fin 4 → ℝ => u 0 - u 3) v :=
        ((continuous_apply 0).sub (continuous_apply 3)).continuousAt
      exact ((continuous_apply 1).continuousAt.div hden (sub_ne_zero.2 he)).prodMk
        ((continuous_apply 2).continuousAt.div hden (sub_ne_zero.2 he))
    · have : ∀ᶠ u : Fin 4 → ℝ in 𝓝 v, u 0 - u 3 ≠ 0 :=
        (continuous_apply 0).sub (continuous_apply 3) |>.continuousAt.eventually_ne
          (sub_ne_zero.2 he)
      filter_upwards [this] with u hu
      exact nullPoint_of_ne (sub_ne_zero.1 hu)

end Hyperbolic
