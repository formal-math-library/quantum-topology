/-
Homotopy classes of maps of the 3-sphere that preserve a pair of linked great circles.
-/
import Canon.Lemmas.Topology.CircleLog
import Canon.Lemmas.Topology.CliffordSplitting
import Canon.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Self-maps of the 3-sphere preserving the two axes

A point of the 3-sphere has complex coordinates `(z, w)`; the two axes are the great circles
`w = 0` and `z = 0`, two fibres of the Hopf fibration.

* `Knot.HopfPair.homotopic_id_of_axes`: an injective map carrying each axis to itself with degree
  one is homotopic to the identity, by a homotopy of continuous logarithms of the two coordinates.
* `Knot.HopfPair.homotopic_id_of_axes_neg`: the same when both degrees are `-1`.
* `Knot.HopfPair.not_homotopic_id_of_axes`: with the degrees `1` and `-1` it is not.
* `Knot.HopfPair.exists_lift`: an injective parametrisation of a fibre has degree `1` or `-1`.
-/

open Metric Real
open scoped Topology

namespace Knot

namespace HopfPair

/-- The 3-sphere, the unit sphere of `ℝ⁴`. -/
abbrev Sphere3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The pairs of complex numbers other than the origin. -/
abbrev NonzeroPair := {p : ℂ × ℂ // p ≠ 0}

/-- The complex coordinates of a vector of `ℝ⁴`. -/
def complexPair (v : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ := (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)

/-- The complex coordinates of a vector depend continuously on it. -/
theorem continuous_complexPair : Continuous complexPair := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 4) =>
      (Complex.equivRealProdCLM.symm (v 0, v 1), Complex.equivRealProdCLM.symm (v 2, v 3)) := by
    fun_prop
  exact h

/-- A nonzero vector has nonzero complex coordinates. -/
theorem complexPair_ne_zero {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) : complexPair v ≠ 0 := by
  intro h
  refine hv ?_
  ext i
  simp only [complexPair, Prod.mk_eq_zero, Complex.ext_iff] at h
  fin_cases i <;> simp_all

/-- The complex coordinates of a point of the sphere. -/
def coord : C(Sphere3, NonzeroPair) :=
  ⟨fun x => ⟨complexPair x, complexPair_ne_zero (ne_zero_of_mem_unit_sphere x)⟩,
    (continuous_complexPair.comp continuous_subtype_val).subtype_mk _⟩

/-- The length of a pair of complex numbers. -/
noncomputable def length (p : ℂ × ℂ) : ℝ := √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)

/-- A nonzero pair has positive length. -/
theorem length_pos {p : ℂ × ℂ} (hp : p ≠ 0) : 0 < length p := by
  refine Real.sqrt_pos.2 ?_
  rcases p with ⟨a, b⟩
  rcases not_and_or.1 (fun h => hp (Prod.ext h.1 h.2) : ¬ (a = 0 ∧ b = 0)) with h | h
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h) 2) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.2 h) 2)

/-- A nonzero pair divided by its length has length one. -/
theorem norm_sq_div_length (p : NonzeroPair) :
    ‖p.1.1 / (length p.1 : ℂ)‖ ^ 2 + ‖p.1.2 / (length p.1 : ℂ)‖ ^ 2 = 1 := by
  have h := length_pos p.2
  have h2 : length p.1 ^ 2 = ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg h.le]
  field_simp
  linarith

/-- The point of the sphere on the ray through a pair of complex numbers. -/
noncomputable def unitPoint : C(NonzeroPair, Sphere3) :=
  ⟨fun p => Complex.spherePair _ _ (norm_sq_div_length p), by
    have hl : Continuous fun p : NonzeroPair => (length p.1 : ℂ) := by
      unfold length; fun_prop
    have hne : ∀ p : NonzeroPair, (length p.1 : ℂ) ≠ 0 := fun p =>
      Complex.ofReal_ne_zero.2 (length_pos p.2).ne'
    exact Complex.continuous_spherePair norm_sq_div_length
      ((continuous_fst.comp continuous_subtype_val).div hl hne)
      ((continuous_snd.comp continuous_subtype_val).div hl hne)⟩

/-- The coordinates of the unit point of a pair are the pair divided by its length. -/
theorem coord_unitPoint (p : NonzeroPair) :
    (coord (unitPoint p)).1 = (length p.1 : ℂ)⁻¹ • p.1 := by
  simp [coord, unitPoint, complexPair, Complex.spherePair, Prod.ext_iff, Complex.ext_iff,
    div_eq_inv_mul]

/-- The unit point of the coordinates of a point of the sphere is that point. -/
@[simp]
theorem unitPoint_coord (x : Sphere3) : unitPoint (coord x) = x := by
  obtain ⟨a, b, h, rfl⟩ := Complex.exists_spherePair_eq x
  have hc : (coord (Complex.spherePair a b h)).1 = (a, b) := by
    simp [coord, complexPair, Complex.spherePair]
  have hl : length (a, b) = 1 := by simp [length, h]
  simp only [unitPoint, ContinuousMap.coe_mk, Complex.spherePair_eq_iff, hc, hl]
  simp

/-- Positive multiples of a pair have the same unit point. -/
theorem unitPoint_eq_of_smul {p q : NonzeroPair} {t : ℝ} (ht : 0 < t)
    (h : q.1 = (t : ℂ) • p.1) : unitPoint q = unitPoint p := by
  have hl : length q.1 = t * length p.1 := by
    simp only [length, h, Prod.smul_fst, Prod.smul_snd, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht.le, mul_pow, ← mul_add]
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  simp only [unitPoint, ContinuousMap.coe_mk, Complex.spherePair_eq_iff, h, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  rw [h] at hl
  have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  constructor <;> rw [hl, Complex.ofReal_mul, mul_div_mul_left _ _ this]

/-- The parameter `t` on the great circle through `v` cut out by the complex line of `v`. -/
noncomputable def fibrePoint (v : NonzeroPair) : C(ℝ, Sphere3) :=
  unitPoint.comp ⟨fun t => ⟨Complex.exp (t * Complex.I) • v.1,
    smul_ne_zero (Complex.exp_ne_zero _) v.2⟩, by fun_prop⟩

/-- The vector `(1, 0)`, spanning the axis `w = 0`. -/
def firstAxis : NonzeroPair := ⟨(1, 0), by simp⟩

/-- The vector `(0, 1)`, spanning the axis `z = 0`. -/
def secondAxis : NonzeroPair := ⟨(0, 1), by simp⟩

/-- The point `t` of the first axis has coordinates `(exp (i t), 0)`. -/
theorem coord_fibrePoint_firstAxis (t : ℝ) :
    (coord (fibrePoint firstAxis t)).1 = (Complex.exp (t * Complex.I), 0) := by
  simp only [fibrePoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk, coord_unitPoint]
  simp [length, firstAxis, Complex.norm_exp_ofReal_mul_I]

/-- The point `t` of the second axis has coordinates `(0, exp (i t))`. -/
theorem coord_fibrePoint_secondAxis (t : ℝ) :
    (coord (fibrePoint secondAxis t)).1 = (0, Complex.exp (t * Complex.I)) := by
  simp only [fibrePoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk, coord_unitPoint]
  simp [length, secondAxis, Complex.norm_exp_ofReal_mul_I]

/-- A point with `z = 0` lies on the second axis at the argument of `w`. -/
theorem eq_fibrePoint_secondAxis {x : Sphere3} (hx : (coord x).1.1 = 0) :
    x = fibrePoint secondAxis (coord x).1.2.arg := by
  have hw : (coord x).1.2 ≠ 0 := fun h => (coord x).2 (Prod.ext hx h)
  rw [← unitPoint_coord x]
  refine unitPoint_eq_of_smul (norm_pos_iff.2 hw) ?_
  simp [secondAxis, Prod.ext_iff, hx, Complex.norm_mul_exp_arg_mul_I]

/-- A point with `w = 0` lies on the first axis at the argument of `z`. -/
theorem eq_fibrePoint_firstAxis {x : Sphere3} (hx : (coord x).1.2 = 0) :
    x = fibrePoint firstAxis (coord x).1.1.arg := by
  have hw : (coord x).1.1 ≠ 0 := fun h => (coord x).2 (Prod.ext h hx)
  rw [← unitPoint_coord x]
  refine unitPoint_eq_of_smul (norm_pos_iff.2 hw) ?_
  simp [firstAxis, Prod.ext_iff, hx, Complex.norm_mul_exp_arg_mul_I]

/-! ### Linear maps of the sphere -/

/-- The pair `p.1 • u + p.2 • v`. -/
def combine (u v p : ℂ × ℂ) : ℂ × ℂ := p.1 • u + p.2 • v

/-- An invertible linear combination sends nonzero pairs to nonzero pairs. -/
theorem combine_ne_zero {u v p : ℂ × ℂ} (hd : u.1 * v.2 - u.2 * v.1 ≠ 0) (hp : p ≠ 0) :
    combine u v p ≠ 0 := by
  intro h
  simp only [combine, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h
  refine hp (Prod.ext ?_ ?_)
  · have : p.1 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * h.1 - v.1 * h.2
    simpa [hd] using this
  · have : p.2 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination u.1 * h.2 - u.2 * h.1
    simpa [hd] using this

/-- The self-map of the sphere induced by the linear map that takes the axes to `u` and `v`. -/
noncomputable def linearMap (u v : ℂ × ℂ) (hd : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    C(Sphere3, Sphere3) :=
  (unitPoint.comp ⟨fun p : NonzeroPair => ⟨combine u v p.1, combine_ne_zero hd p.2⟩,
    by unfold combine; fun_prop⟩).comp coord

/-- A linear map of the sphere carries the fibre through `a` to the fibre through its image. -/
theorem linearMap_fibrePoint {u v : ℂ × ℂ} (hd : u.1 * v.2 - u.2 * v.1 ≠ 0) (a w : NonzeroPair)
    (ha : w.1 = combine u v a.1) (t : ℝ) :
    linearMap u v hd (fibrePoint a t) = fibrePoint w t := by
  have hpos := length_pos
    (smul_ne_zero (Complex.exp_ne_zero (t * Complex.I)) a.2 : Complex.exp (t * Complex.I) • a.1 ≠ 0)
  simp only [linearMap, fibrePoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  refine unitPoint_eq_of_smul (inv_pos.2 hpos) ?_
  simp only [coord_unitPoint, ha, combine, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul,
    smul_eq_mul, Complex.ofReal_inv]
  ext <;> simp <;> ring

/-- Linear maps of the sphere that invert each other on pairs invert each other on the sphere. -/
theorem linearMap_linearMap {u v u' v' : ℂ × ℂ} (hd : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hd' : u'.1 * v'.2 - u'.2 * v'.1 ≠ 0) (hu : combine u' v' u = (1, 0))
    (hv : combine u' v' v = (0, 1)) (x : Sphere3) :
    linearMap u' v' hd' (linearMap u v hd x) = x := by
  conv_rhs => rw [← unitPoint_coord x]
  simp only [linearMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  refine unitPoint_eq_of_smul (inv_pos.2 (length_pos (combine_ne_zero hd (coord x).2))) ?_
  simp only [coord_unitPoint, combine, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Complex.ofReal_inv] at hu hv ⊢
  constructor
  · linear_combination (coord x).1.1 * (length ((coord x).1.1 • u + (coord x).1.2 • v) : ℂ)⁻¹ *
      hu.1 +
      (coord x).1.2 * (length ((coord x).1.1 • u + (coord x).1.2 • v) : ℂ)⁻¹ * hv.1
  · linear_combination (coord x).1.1 * (length ((coord x).1.1 • u + (coord x).1.2 • v) : ℂ)⁻¹ *
      hu.2 +
      (coord x).1.2 * (length ((coord x).1.1 • u + (coord x).1.2 • v) : ℂ)⁻¹ * hv.2

open Polynomial in
/-- Every invertible complex linear map gives a map of the sphere homotopic to the identity. -/
theorem linearMap_homotopic_id (u v : ℂ × ℂ) (hd : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    (linearMap u v hd).Homotopic (ContinuousMap.id Sphere3) := by
  set P : ℂ[X] := (1 + C (u.1 - 1) * X) * (1 + C (v.2 - 1) * X) - C (u.2 * v.1) * X ^ 2 with hP
  have hP0 : P ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval 0) h
    simp [hP] at this
  have heval : ∀ s, P.eval s =
      (1 + (u.1 - 1) * s) * (1 + (v.2 - 1) * s) - u.2 * v.1 * s ^ 2 := fun s => by simp [hP]
  have hpc : IsPathConnected {s : ℂ | P.IsRoot s}ᶜ :=
    (finite_setOfPred_isRoot hP0).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have h0 : (0 : ℂ) ∈ {s : ℂ | P.IsRoot s}ᶜ := by simp [IsRoot, heval]
  have h1 : (1 : ℂ) ∈ {s : ℂ | P.IsRoot s}ᶜ := fun h => hd (by
    simp only [Set.mem_ofPred_eq, IsRoot, heval] at h
    linear_combination h)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 1 h1 0 h0
  let U : unitInterval → ℂ × ℂ := fun s => (1 + (u.1 - 1) * γ s, u.2 * γ s)
  let W : unitInterval → ℂ × ℂ := fun s => (v.1 * γ s, 1 + (v.2 - 1) * γ s)
  have hdet : ∀ s, (U s).1 * (W s).2 - (U s).2 * (W s).1 ≠ 0 := fun s h => hγ s (by
    simp only [Set.mem_ofPred_eq, IsRoot, heval, U, W] at h ⊢
    linear_combination h)
  refine ⟨⟨⟨fun p => linearMap (U p.1) (W p.1) (hdet p.1) p.2, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · simp only [linearMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    refine unitPoint.continuous.comp (Continuous.subtype_mk ?_ _)
    have hc : Continuous fun p : unitInterval × Sphere3 => (coord p.2).1 :=
      continuous_subtype_val.comp (coord.continuous.comp continuous_snd)
    have hg : Continuous fun p : unitInterval × Sphere3 => γ p.1 :=
      γ.continuous.comp continuous_fst
    simp only [combine, U, W]
    exact ((continuous_fst.comp hc).smul
      ((continuous_const.add (continuous_const.mul hg)).prodMk (continuous_const.mul hg))).add
      ((continuous_snd.comp hc).smul
        ((continuous_const.mul hg).prodMk (continuous_const.add (continuous_const.mul hg))))
  · simp [U, W, linearMap]
  · have : ∀ p : ℂ × ℂ, combine (1, 0) (0, 1) p = p := fun p => by simp [combine]
    simp [U, W, linearMap, this]

/-! ### Logarithms of the coordinates -/

/-- The exchange of the two coordinates. -/
noncomputable def swapAxes : C(Sphere3, Sphere3) :=
  linearMap (0, 1) (1, 0) (by norm_num)

/-- Exchanging the coordinates twice is the identity. -/
@[simp]
theorem swapAxes_swapAxes (x : Sphere3) : swapAxes (swapAxes x) = x :=
  linearMap_linearMap _ _ (by simp [combine]) (by simp [combine]) x

/-- The exchange swaps the two complex coordinates. -/
theorem coord_swapAxes (x : Sphere3) : (coord (swapAxes x)).1 = (coord x).1.swap := by
  obtain ⟨a, b, h, rfl⟩ := Complex.exists_spherePair_eq x
  have hc : (coord (Complex.spherePair a b h)).1 = (a, b) := by
    simp [coord, complexPair, Complex.spherePair]
  simp only [swapAxes, linearMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk, coord_unitPoint,
    hc]
  simp [combine, length, add_comm (‖b‖ ^ 2), h]

/-- The exchange carries the first axis to the second, keeping the parameter. -/
theorem swapAxes_firstAxis (t : ℝ) :
    swapAxes (fibrePoint firstAxis t) = fibrePoint secondAxis t :=
  linearMap_fibrePoint _ _ _ (by simp [combine, firstAxis, secondAxis]) t

/-- The exchange carries the second axis to the first, keeping the parameter. -/
theorem swapAxes_secondAxis (t : ℝ) :
    swapAxes (fibrePoint secondAxis t) = fibrePoint firstAxis t :=
  linearMap_fibrePoint _ _ _ (by simp [combine, firstAxis, secondAxis]) t

/-- A function without zeros off the axis `z = 0` whose ratio to `z` has a periodic logarithm on
the other axis has such a logarithm everywhere off the axis `z = 0`. -/
theorem exists_log_div {q : Sphere3 → ℂ} (hq : Continuous q)
    (hq0 : ∀ x, (coord x).1.1 ≠ 0 → q x ≠ 0) {l : ℝ → ℂ} (hl : Continuous l)
    (hper : Function.Periodic l (2 * π))
    (hlq : ∀ t, Complex.exp (l t) * Complex.exp (t * Complex.I) = q (fibrePoint firstAxis t)) :
    ∃ L : {x : Sphere3 // (coord x).1.1 ≠ 0} → ℂ, Continuous L ∧
      ∀ x, Complex.exp (L x) * (coord x.1).1.1 = q x.1 := by
  let U := {x : Sphere3 // (coord x).1.1 ≠ 0}
  have hz : Continuous fun x : U => (coord x.1).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp (coord.continuous.comp continuous_subtype_val))
  have hw : Continuous fun x : U => (coord x.1).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp (coord.continuous.comp continuous_subtype_val))
  let H : unitInterval × U → Sphere3 := fun p => unitPoint
    ⟨((coord p.2.1).1.1, (p.1 : ℂ) * (coord p.2.1).1.2),
      fun h => p.2.2 (congrArg Prod.fst h)⟩
  have hH : Continuous H := by
    refine unitPoint.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (hz.comp continuous_snd).prodMk
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (hw.comp continuous_snd))
  have hHz : ∀ p, (coord (H p)).1.1 ≠ 0 := fun p => by
    simp only [H, coord_unitPoint, Prod.smul_fst, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2
      (length_pos (p := ((coord p.2.1).1.1, (p.1 : ℂ) * (coord p.2.1).1.2))
        (fun h => p.2.2 (congrArg Prod.fst h))).ne')) p.2.2
  let Φ : unitInterval × U → ℂ := fun p => q (H p) / (coord (H p)).1.1
  have hΦ : Continuous Φ := (hq.comp hH).div
    (continuous_fst.comp (continuous_subtype_val.comp (coord.continuous.comp hH))) hHz
  have hlc : Continuous (hper.lift) := QuotientAddGroup.isQuotientMap_mk _ |>.continuous_iff.2 hl
  let u : U → Circle := fun x => ⟨(coord x.1).1.1 / (‖(coord x.1).1.1‖ : ℂ), by
    simp [Submonoid.unitSphere, x.2]⟩
  have hu : Continuous u := Continuous.subtype_mk (hz.div (Complex.continuous_ofReal.comp hz.norm)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)) _
  let l₀ : U → ℂ := fun x => hper.lift (AddCircle.homeomorphCircle'.symm (u x))
  have hl₀ : ∀ x : U, Complex.exp (l₀ x) = Φ (0, x) := by
    intro x
    set t := (coord x.1).1.1.arg with ht
    have hexp : u x = Circle.exp t := Subtype.ext (by
      simp only [u, Circle.coe_exp, ht]
      rw [div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)), mul_comm]
      exact (Complex.norm_mul_exp_arg_mul_I _).symm)
    have hpt : H (0, x) = fibrePoint firstAxis t := by
      refine unitPoint_eq_of_smul (norm_pos_iff.2 x.2) ?_
      simp [firstAxis, ht, Complex.norm_mul_exp_arg_mul_I]
    have hl0 : l₀ x = l t := by
      simp only [l₀, hexp, ← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
      rfl
    simp only [hl0, Φ, hpt, ← hlq, coord_fibrePoint_firstAxis]
    rw [mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
  obtain ⟨L, hL, hexp⟩ := CircleLog.exists_log_of_homotopy Φ hΦ
    (fun p => div_ne_zero (hq0 _ (hHz p)) (hHz p)) l₀
    (hlc.comp (AddCircle.homeomorphCircle'.symm.continuous.comp hu)) hl₀
  refine ⟨L, hL, fun x => ?_⟩
  have h1 : H (1, x) = x.1 := by
    simp only [H, Set.Icc.coe_one, Complex.ofReal_one, one_mul]
    exact unitPoint_coord x.1
  rw [hexp x]
  simp only [Φ, h1]
  exact div_mul_cancel₀ _ x.2

open Classical in
/-- A function with the zeros of the coordinate `z`, whose ratio to `z` has a continuous logarithm
off `z = 0`, is joined to `z` by a continuous family of functions with these zeros. -/
theorem exists_family {q : Sphere3 → ℂ} (hq : Continuous q)
    (hq0 : ∀ x, q x = 0 ↔ (coord x).1.1 = 0) {L : {x : Sphere3 // (coord x).1.1 ≠ 0} → ℂ}
    (hL : Continuous L) (hexp : ∀ x, Complex.exp (L x) * (coord x.1).1.1 = q x.1) :
    ∃ P : unitInterval × Sphere3 → ℂ, Continuous P ∧ (∀ p, P p = 0 ↔ (coord p.2).1.1 = 0) ∧
      (∀ x, P (0, x) = (coord x).1.1) ∧ ∀ x, P (1, x) = q x := by
  let Z : Sphere3 → ℂ := fun x => (coord x).1.1
  have hZ : Continuous Z := continuous_fst.comp (continuous_subtype_val.comp coord.continuous)
  let P : unitInterval × Sphere3 → ℂ := fun p =>
    if h : Z p.2 ≠ 0 then Complex.exp ((p.1 : ℝ) * L ⟨p.2, h⟩) * Z p.2 else 0
  have hbound : ∀ p, ‖P p‖ ≤ ‖q p.2‖ + ‖Z p.2‖ := by
    intro p
    by_cases h : Z p.2 ≠ 0
    · have hs := p.1.2
      have hr : ‖q p.2‖ = Real.exp (L ⟨p.2, h⟩).re * ‖Z p.2‖ := by
        rw [← hexp ⟨p.2, h⟩, norm_mul, Complex.norm_exp]
      simp only [P, dif_pos h, norm_mul, Complex.norm_exp, hr, Complex.re_ofReal_mul]
      have hle : Real.exp ((p.1 : ℝ) * (L ⟨p.2, h⟩).re) ≤ Real.exp (L ⟨p.2, h⟩).re + 1 := by
        rcases le_total 0 (L ⟨p.2, h⟩).re with hre | hre
        · have := Real.exp_le_exp.2 (mul_le_of_le_one_left hre hs.2)
          linarith
        · have := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hs.1 hre)
          linarith [Real.exp_pos (L ⟨p.2, h⟩).re]
      nlinarith [norm_nonneg (Z p.2)]
    · simp only [P, dif_neg h, norm_zero]
      positivity
  refine ⟨P, continuous_iff_continuousAt.2 fun p => ?_, fun p => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases h : Z p.2 ≠ 0
    · refine ContinuousOn.continuousAt (s := {p : unitInterval × Sphere3 | Z p.2 ≠ 0}) ?_
        ((isOpen_ne.preimage (hZ.comp continuous_snd)).mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have hf : Continuous fun p : {p : unitInterval × Sphere3 | Z p.2 ≠ 0} =>
          Complex.exp (((p.1.1 : ℝ) : ℂ) * L ⟨p.1.2, p.2⟩) * Z p.1.2 :=
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))).mul (hL.comp
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _))).cexp.mul
          (hZ.comp (continuous_snd.comp continuous_subtype_val))
      refine hf.congr fun p => ?_
      have hp : Z p.1.2 ≠ 0 := p.2
      simp [P, hp]
    · have h0 : P p = 0 := by simp [P, h]
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm hbound ?_
      have := ((hq.norm.add hZ.norm).comp (continuous_snd (X := unitInterval))).tendsto p
      simpa [Function.comp_def, (hq0 p.2).2 (not_not.1 h), not_not.1 h] using this
  · by_cases h : Z p.2 ≠ 0
    · exact iff_of_false (by simp [P, h]) h
    · exact iff_of_true (by simp only [P, dif_neg h]) (not_not.1 h)
  · by_cases h : Z x ≠ 0
    · simp [P, h]; rfl
    · simp only [P, dif_neg h]
      exact (not_not.1 h).symm
  · by_cases h : Z x ≠ 0
    · simp [P, h]; exact hexp ⟨x, h⟩
    · simp only [P, dif_neg h]
      exact ((hq0 x).2 (not_not.1 h)).symm

/-- A continuous map that gains `c · 2π ≠ 0` over each period takes every real value. -/
theorem surjective_of_add_two_pi {θ : ℝ → ℝ} (hθ : Continuous θ) {c : ℝ} (hc : c ≠ 0)
    (hθp : ∀ t, θ (t + 2 * π) = θ t + c * (2 * π)) (r : ℝ) : ∃ t, θ t = r := by
  have hZ : ∀ m : ℤ, θ (m * (2 * π)) = θ 0 + m * (c * (2 * π)) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have := hθp ((m : ℤ) * (2 * π))
      push_cast at this ih ⊢
      rw [add_one_mul, this, ih]; ring
    | pred m ih =>
      have := hθp (((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
      push_cast at this ih ⊢
      rw [show (-(m : ℝ) - 1) * (2 * π) + 2 * π = -(m : ℝ) * (2 * π) by ring, ih] at this
      linarith
  have hd : c * (2 * π) ≠ 0 := mul_ne_zero hc (by positivity)
  obtain ⟨m, hm₀, hm₁⟩ : ∃ m : ℤ, (m : ℝ) ≤ (r - θ 0) / (c * (2 * π)) ∧
      (r - θ 0) / (c * (2 * π)) ≤ ((m + 1 : ℤ) : ℝ) :=
    ⟨_, Int.floor_le _, by push_cast; exact (Int.lt_floor_add_one _).le⟩
  have hmem : r ∈ Set.uIcc (θ (m * (2 * π))) (θ (((m + 1 : ℤ) : ℝ) * (2 * π))) := by
    rw [hZ, hZ]
    have hrepr : r = θ 0 + (r - θ 0) / (c * (2 * π)) * (c * (2 * π)) := by
      rw [div_mul_cancel₀ _ hd]; ring
    rcases hd.lt_or_gt with h | h
    · exact Set.mem_uIcc.2 (Or.inr ⟨by nlinarith, by nlinarith⟩)
    · exact Set.mem_uIcc.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hθ.continuousOn hmem
  exact ⟨t, ht⟩

/-- An injective self-map of the sphere that carries each of the two axes to itself with degree one
is homotopic to the identity. -/
theorem homotopic_id_of_axes (k : C(Sphere3, Sphere3)) (hk : Function.Injective k) {θ φ : ℝ → ℝ}
    (hθ : Continuous θ) (hφ : Continuous φ) (hθp : ∀ t, θ (t + 2 * π) = θ t + 2 * π)
    (hφp : ∀ t, φ (t + 2 * π) = φ t + 2 * π)
    (h₁ : ∀ t, k (fibrePoint firstAxis t) = fibrePoint firstAxis (θ t))
    (h₂ : ∀ t, k (fibrePoint secondAxis t) = fibrePoint secondAxis (φ t)) :
    k.Homotopic (ContinuousMap.id Sphere3) := by
  have hz : ∀ x, (coord (k x)).1.1 = 0 ↔ (coord x).1.1 = 0 := by
    refine fun x => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨t, ht⟩ := surjective_of_add_two_pi hφ one_ne_zero (by simpa using hφp)
        (coord (k x)).1.2.arg
      rw [hk ((eq_fibrePoint_secondAxis h).trans ((congrArg _ ht.symm).trans (h₂ t).symm)),
        coord_fibrePoint_secondAxis]
    · rw [eq_fibrePoint_secondAxis h, h₂, coord_fibrePoint_secondAxis]
  have hw : ∀ x, (coord (k x)).1.2 = 0 ↔ (coord x).1.2 = 0 := by
    refine fun x => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨t, ht⟩ := surjective_of_add_two_pi hθ one_ne_zero (by simpa using hθp)
        (coord (k x)).1.1.arg
      rw [hk ((eq_fibrePoint_firstAxis h).trans ((congrArg _ ht.symm).trans (h₁ t).symm)),
        coord_fibrePoint_firstAxis]
    · rw [eq_fibrePoint_firstAxis h, h₁, coord_fibrePoint_firstAxis]
  have hlog : ∀ {η : ℝ → ℝ}, Continuous η → (∀ t, η (t + 2 * π) = η t + 2 * π) →
      Continuous (fun t : ℝ => ((η t - t : ℝ) : ℂ) * Complex.I) ∧
      Function.Periodic (fun t : ℝ => ((η t - t : ℝ) : ℂ) * Complex.I) (2 * π) ∧
      ∀ t, Complex.exp (((η t - t : ℝ) : ℂ) * Complex.I) * Complex.exp (t * Complex.I) =
        Complex.exp (η t * Complex.I) := by
    refine fun hη hp => ⟨by fun_prop, fun t => ?_, fun t => ?_⟩
    · simp [hp]
    · rw [← Complex.exp_add]; push_cast; ring_nf
  have hcz : Continuous fun x => (coord (k x)).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp (coord.continuous.comp k.continuous))
  have hcw : Continuous fun x => (coord (k (swapAxes x))).1.2 :=
    (continuous_snd.comp (continuous_subtype_val.comp (coord.continuous.comp k.continuous))).comp
      swapAxes.continuous
  obtain ⟨hlc, hlp, hle⟩ := hlog hθ hθp
  obtain ⟨hmc, hmp, hme⟩ := hlog hφ hφp
  obtain ⟨L, hL, hLe⟩ := exists_log_div hcz (fun x hx h => hx ((hz x).1 h)) hlc hlp
    (fun t => by rw [h₁, coord_fibrePoint_firstAxis, hle])
  have hw' : ∀ x, (coord (k (swapAxes x))).1.2 = 0 ↔ (coord x).1.1 = 0 := fun x => by
    rw [hw, coord_swapAxes, Prod.snd_swap]
  obtain ⟨M, hM, hMe⟩ := exists_log_div hcw (fun x hx h => hx ((hw' x).1 h)) hmc hmp
    (fun t => by rw [swapAxes_firstAxis, h₂, coord_fibrePoint_secondAxis, hme])
  obtain ⟨P, hP, hP0, hPz, hPk⟩ := exists_family hcz hz hL hLe
  obtain ⟨Q, hQ, hQ0, hQw, hQk⟩ := exists_family hcw hw' hM hMe
  let F : C(unitInterval × Sphere3, NonzeroPair) :=
    ⟨fun p => ⟨(P p, Q (p.1, swapAxes p.2)), fun h => (coord p.2).2 (Prod.ext
      ((hP0 p).1 (congrArg Prod.fst h))
      (by simpa [coord_swapAxes] using (hQ0 (p.1, swapAxes p.2)).1 (congrArg Prod.snd h)))⟩,
      (hP.prodMk (hQ.comp (continuous_fst.prodMk
        (swapAxes.continuous.comp continuous_snd)))).subtype_mk _⟩
  refine ContinuousMap.Homotopic.symm ⟨⟨unitPoint.comp F, fun x => ?_, fun x => ?_⟩⟩
  · refine (congrArg unitPoint (?_ : F (0, x) = coord x)).trans (unitPoint_coord x)
    exact Subtype.ext (Prod.ext (hPz x) ((hQw _).trans (by simp [coord_swapAxes])))
  · refine (congrArg unitPoint (?_ : F (1, x) = coord (k x))).trans (unitPoint_coord (k x))
    exact Subtype.ext (Prod.ext (hPk x) ((hQk _).trans (by simp)))

/-! ### Other directions -/

/-- The reflection `(z, w) ↦ (z, conj w)` on pairs of complex numbers, read on the sphere. -/
noncomputable def conjSecond : C(Sphere3, Sphere3) :=
  (unitPoint.comp ⟨fun p : NonzeroPair => ⟨(p.1.1, starRingEnd ℂ p.1.2), fun h =>
    p.2 (Prod.ext (Prod.ext_iff.1 h).1 (by simpa using (Prod.ext_iff.1 h).2))⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk (Complex.continuous_conj.comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩).comp coord

/-- The reflection conjugates the second coordinate and keeps the first. -/
theorem coord_conjSecond (x : Sphere3) :
    (coord (conjSecond x)).1 = ((coord x).1.1, starRingEnd ℂ (coord x).1.2) := by
  obtain ⟨a, b, h, rfl⟩ := Complex.exists_spherePair_eq x
  have hc : (coord (Complex.spherePair a b h)).1 = (a, b) := by
    simp [coord, complexPair, Complex.spherePair]
  simp only [conjSecond, ContinuousMap.comp_apply, ContinuousMap.coe_mk, coord_unitPoint, hc]
  simp [length, h]

/-- A point of the sphere is determined by its complex coordinates. -/
theorem coord_injective : Function.Injective coord := fun x y h => by
  rw [← unitPoint_coord x, h, unitPoint_coord]

/-- Reflecting twice is the identity. -/
@[simp]
theorem conjSecond_conjSecond (x : Sphere3) : conjSecond (conjSecond x) = x :=
  coord_injective (Subtype.ext (by simp [coord_conjSecond]))

/-- The reflection carries a fibre in `z = 0` to the conjugate fibre, reversing its parameter. -/
theorem conjSecond_fibrePoint {v w : NonzeroPair}
    (hw : w.1 = (v.1.1, starRingEnd ℂ v.1.2)) (hv : v.1.1 = 0) (t : ℝ) :
    conjSecond (fibrePoint v t) = fibrePoint w (-t) := by
  have hwv : length w.1 = length v.1 := by simp [length, hw]
  refine coord_injective (Subtype.ext ?_)
  simp only [coord_conjSecond, fibrePoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    coord_unitPoint]
  have hlen : ∀ (u : NonzeroPair) (s : ℝ),
      length (Complex.exp (s * Complex.I) • u.1) = length u.1 :=
    fun u s => by simp [length, Complex.norm_exp_ofReal_mul_I]
  rw [hlen, hlen, hwv]
  simp [hw, hv, ← Complex.exp_conj]

/-- The reflection fixes the first axis pointwise. -/
theorem conjSecond_firstAxis (t : ℝ) :
    conjSecond (fibrePoint firstAxis t) = fibrePoint firstAxis t :=
  coord_injective (Subtype.ext (by simp [coord_conjSecond, coord_fibrePoint_firstAxis]))

/-- The reflection reverses the parameter of the second axis. -/
theorem conjSecond_secondAxis (t : ℝ) :
    conjSecond (fibrePoint secondAxis t) = fibrePoint secondAxis (-t) :=
  conjSecond_fibrePoint (by simp [secondAxis]) rfl t

/-- The reflection `(z, w) ↦ (z, conj w)` is not homotopic to the identity. -/
theorem not_homotopic_id_conjSecond : ¬ conjSecond.Homotopic (ContinuousMap.id Sphere3) := by
  intro h
  refine SphereDegree.not_homotopic_id_of_eq_coordReflection (3 : Fin 4) conjSecond (fun x => ?_)
    h.symm
  have h0 := congrArg (fun p : ℂ × ℂ => p.1.re) (coord_conjSecond x)
  have h1 := congrArg (fun p : ℂ × ℂ => p.1.im) (coord_conjSecond x)
  have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) (coord_conjSecond x)
  have h3 := congrArg (fun p : ℂ × ℂ => p.2.im) (coord_conjSecond x)
  simp [coord, complexPair] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp [SphereDegree.coordReflection_apply, h0, h1, h2, h3]

/-- An injective self-map of the sphere that carries each axis to itself, the first with degree
one and the second with degree `-1`, is not homotopic to the identity. -/
theorem not_homotopic_id_of_axes (k : C(Sphere3, Sphere3)) (hk : Function.Injective k)
    {θ φ : ℝ → ℝ} (hθ : Continuous θ) (hφ : Continuous φ)
    (hθp : ∀ t, θ (t + 2 * π) = θ t + 2 * π) (hφp : ∀ t, φ (t + 2 * π) = φ t - 2 * π)
    (h₁ : ∀ t, k (fibrePoint firstAxis t) = fibrePoint firstAxis (θ t))
    (h₂ : ∀ t, k (fibrePoint secondAxis t) = fibrePoint secondAxis (φ t)) :
    ¬ k.Homotopic (ContinuousMap.id Sphere3) := by
  intro h
  have hm := homotopic_id_of_axes (conjSecond.comp k)
    ((Function.LeftInverse.injective conjSecond_conjSecond).comp hk) (θ := θ)
    (φ := fun t => -φ t) hθ hφ.neg hθp (fun t => by simp only [hφp]; ring)
    (fun t => by simp [h₁, conjSecond_firstAxis]) (fun t => by simp [h₂, conjSecond_secondAxis])
  have := ((ContinuousMap.Homotopic.refl conjSecond).comp h).symm.trans hm
  rw [ContinuousMap.comp_id] at this
  exact not_homotopic_id_conjSecond this

/-- The conjugation of both coordinates, homotopic to the identity. -/
noncomputable def conjBoth : C(Sphere3, Sphere3) :=
  swapAxes.comp (conjSecond.comp (swapAxes.comp conjSecond))

/-- Conjugating both coordinates is homotopic to the identity. -/
theorem conjBoth_homotopic_id : conjBoth.Homotopic (ContinuousMap.id Sphere3) := by
  have hs : swapAxes.Homotopic (ContinuousMap.id Sphere3) := linearMap_homotopic_id _ _ _
  have h := hs.comp ((ContinuousMap.Homotopic.refl conjSecond).comp
    (hs.comp (ContinuousMap.Homotopic.refl conjSecond)))
  simp only [ContinuousMap.id_comp] at h
  rwa [show conjSecond.comp conjSecond = ContinuousMap.id Sphere3 from
    ContinuousMap.ext conjSecond_conjSecond] at h

/-- An injective self-map of the sphere that carries each axis to itself with degree `-1` is
homotopic to the identity. -/
theorem homotopic_id_of_axes_neg (k : C(Sphere3, Sphere3)) (hk : Function.Injective k)
    {θ φ : ℝ → ℝ} (hθ : Continuous θ) (hφ : Continuous φ)
    (hθp : ∀ t, θ (t + 2 * π) = θ t - 2 * π) (hφp : ∀ t, φ (t + 2 * π) = φ t - 2 * π)
    (h₁ : ∀ t, k (fibrePoint firstAxis t) = fibrePoint firstAxis (θ t))
    (h₂ : ∀ t, k (fibrePoint secondAxis t) = fibrePoint secondAxis (φ t)) :
    k.Homotopic (ContinuousMap.id Sphere3) := by
  have hinj : Function.Injective conjBoth :=
    (Function.LeftInverse.injective swapAxes_swapAxes).comp
      ((Function.LeftInverse.injective conjSecond_conjSecond).comp
        ((Function.LeftInverse.injective swapAxes_swapAxes).comp
          (Function.LeftInverse.injective conjSecond_conjSecond)))
  have hm := homotopic_id_of_axes (conjBoth.comp k) (hinj.comp hk) (θ := fun t => -θ t)
    (φ := fun t => -φ t) hθ.neg hφ.neg (fun t => by simp only [hθp]; ring)
    (fun t => by simp only [hφp]; ring)
    (fun t => by simp [conjBoth, h₁, conjSecond_firstAxis, conjSecond_secondAxis,
      swapAxes_firstAxis, swapAxes_secondAxis])
    (fun t => by simp [conjBoth, h₂, conjSecond_firstAxis, conjSecond_secondAxis,
      swapAxes_firstAxis, swapAxes_secondAxis])
  have h := (conjBoth_homotopic_id.comp (ContinuousMap.Homotopic.refl k)).symm.trans hm
  rwa [ContinuousMap.id_comp] at h

/-! ### Directions on a fibre -/

/-- Two parameters give one point of a fibre exactly when they give one point of the circle. -/
theorem fibrePoint_eq_iff (v : NonzeroPair) {t s : ℝ} :
    fibrePoint v t = fibrePoint v s ↔ ∃ m : ℤ, t = s + m * (2 * π) := by
  rw [← Circle.exp_eq_exp]
  constructor
  · intro h
    have h' := congrArg (fun x => (coord x).1) h
    simp only [fibrePoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk, coord_unitPoint] at h'
    have hlen : ∀ r : ℝ, length (Complex.exp (r * Complex.I) • v.1) = length v.1 :=
      fun r => by simp [length, Complex.norm_exp_ofReal_mul_I]
    rw [hlen, hlen] at h'
    have h2 := smul_left_injective ℂ v.2 (smul_right_injective (ℂ × ℂ)
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (length_pos v.2).ne')) h')
    exact Subtype.ext (by simpa [Circle.coe_exp] using h2)
  · intro h
    have h' := congrArg Subtype.val h
    simp only [Circle.coe_exp] at h'
    simp only [fibrePoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk, h']

/-- The parametrisation of a fibre has period `2π`. -/
theorem fibrePoint_periodic (v : NonzeroPair) : Function.Periodic (fibrePoint v) (2 * π) :=
  fun t => (fibrePoint_eq_iff v).2 ⟨1, by simp⟩

/-- A fibre is closed. -/
theorem isClosed_range_fibrePoint (v : NonzeroPair) : IsClosed (Set.range (fibrePoint v)) := by
  rw [← (fibrePoint_periodic v).image_Icc Real.two_pi_pos 0]
  exact (isCompact_Icc.image (fibrePoint v).continuous).isClosed

/-- The fibres over two different points of the projective line are disjoint. -/
theorem disjoint_range_fibrePoint {v w : NonzeroPair}
    (h : v.1.1 * w.1.2 - v.1.2 * w.1.1 ≠ 0) :
    Disjoint (Set.range (fibrePoint v)) (Set.range (fibrePoint w)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
  have hs' := congrArg (fun x => (coord x).1) hs
  simp only [fibrePoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk, coord_unitPoint,
    Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hs'
  have hne : (length (Complex.exp (t * Complex.I) • v.1) : ℂ)⁻¹ * Complex.exp (t * Complex.I) *
      ((length (Complex.exp (s * Complex.I) • w.1) : ℂ)⁻¹ * Complex.exp (s * Complex.I)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2
      (length_pos (smul_ne_zero (Complex.exp_ne_zero _) v.2)).ne')) (Complex.exp_ne_zero _))
      (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2
      (length_pos (smul_ne_zero (Complex.exp_ne_zero _) w.2)).ne')) (Complex.exp_ne_zero _))
  refine h (mul_left_cancel₀ hne ?_)
  rw [mul_zero]
  linear_combination
    ((length (Complex.exp (t * Complex.I) • v.1) : ℂ)⁻¹ * (Complex.exp (t * Complex.I) * v.1.1)) *
        hs'.2 -
      ((length (Complex.exp (t * Complex.I) • v.1) : ℂ)⁻¹ * (Complex.exp (t * Complex.I) * v.1.2)) *
        hs'.1

/-- A parametrisation of a fibre by the circle is, on parameters, a continuous map of degree `1`
or `-1`. -/
theorem exists_lift (v : NonzeroPair) {f : ℝ → Sphere3} (hf : Continuous f)
    (hfp : Function.Periodic f (2 * π)) (hmem : ∀ t, f t ∈ Set.range (fibrePoint v))
    (hinj : ∀ s t, f t = f s → ∃ m : ℤ, t = s + m * (2 * π)) :
    ∃ (θ : ℝ → ℝ) (ε : ℤ), Continuous θ ∧ (∀ t, f t = fibrePoint v (θ t)) ∧
      (ε = 1 ∨ ε = -1) ∧ ∀ t, θ (t + 2 * π) = θ t + ε * (2 * π) := by
  choose r hr using hmem
  let q : ℝ → ℂ := fun t =>
    starRingEnd ℂ v.1.1 * (coord (f t)).1.1 + starRingEnd ℂ v.1.2 * (coord (f t)).1.2
  have hvv : (0 : ℝ) < ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 := Real.sqrt_pos.1 (length_pos v.2)
  have hqr : ∀ t, ∃ c : ℝ, 0 < c ∧ q t = (c : ℂ) * Complex.exp (r t * Complex.I) := by
    refine fun t => ⟨(length (Complex.exp (r t * Complex.I) • v.1))⁻¹ *
      (‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2),
      mul_pos (inv_pos.2 (length_pos (smul_ne_zero (Complex.exp_ne_zero _) v.2))) hvv, ?_⟩
    simp only [q, ← hr t, fibrePoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      coord_unitPoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    rw [← Complex.conj_mul' v.1.1, ← Complex.conj_mul' v.1.2]
    ring
  have hqc : Continuous q := by
    have hc := continuous_subtype_val.comp (coord.continuous.comp hf)
    exact (continuous_const.mul (continuous_fst.comp hc)).add
      (continuous_const.mul (continuous_snd.comp hc))
  obtain ⟨l, hl, hle⟩ := CircleLog.exists_continuous_log q hqc fun t => by
    obtain ⟨c, hc, he⟩ := hqr t
    rw [he]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Complex.exp_ne_zero _)
  let θ : ℝ → ℝ := fun t => (l t).im
  have hθc : Continuous θ := Complex.continuous_im.comp hl
  have hθ : ∀ t, f t = fibrePoint v (θ t) := fun t => by
    obtain ⟨c, hc, he⟩ := hqr t
    rw [← hr t, fibrePoint_eq_iff]
    have h := Complex.exp_eq_exp_iff_exists_int.1
      ((hle t).trans (he.trans (by rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc]) :
        q t = Complex.exp ((Real.log c : ℂ) + r t * Complex.I)))
    obtain ⟨m, hm⟩ := h
    refine ⟨-m, ?_⟩
    have := congrArg Complex.im hm
    simp at this
    push_cast
    simp only [θ, this]
    ring
  have hint : ∀ t, ∃ m : ℤ, θ (t + 2 * π) = θ t + m * (2 * π) := fun t =>
    (fibrePoint_eq_iff v).1 (by rw [← hθ, ← hθ, hfp t])
  choose d hd using hint
  have hdc : Continuous d := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have h : Continuous fun t => (θ (t + 2 * π) - θ t) / (2 * π) := by fun_prop
    refine h.congr fun t => ?_
    simp only [hd, Function.comp_apply]
    field_simp
    ring
  have hθp : ∀ t, θ (t + 2 * π) = θ t + d 0 * (2 * π) := fun t => by
    rw [hd, PreconnectedSpace.constant (α := ℝ) inferInstance hdc (x := t) (y := 0)]
  have hne : ∀ {a b : ℝ}, 0 < b - a → b - a < 2 * π → θ a ≠ θ b := by
    intro a b h1 h2 he
    obtain ⟨m, hm⟩ := hinj a b (by rw [hθ, hθ, he])
    have hm0 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h0 : (0 : ℤ) < m := by exact_mod_cast hm0
    have h1' : m < 1 := by exact_mod_cast hm1
    omega
  have hwrap : ∀ {b : ℝ} {k : ℤ}, 0 < b → b < 2 * π → θ b ≠ θ 0 + k * (2 * π) := by
    intro b k h1 h2 he
    obtain ⟨m, hm⟩ := hinj 0 b (by rw [hθ, hθ]; exact (fibrePoint_eq_iff v).2 ⟨k, he⟩)
    have hm0 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h0 : (0 : ℤ) < m := by exact_mod_cast hm0
    have h1' : m < 1 := by exact_mod_cast hm1
    omega
  refine ⟨θ, d 0, hθc, hθ, ?_, hθp⟩
  have h2π := hθp 0
  rw [zero_add] at h2π
  have hpi := Real.pi_pos
  by_contra hd0
  rcases eq_or_ne (d 0) 0 with h0 | h0
  · rw [h0, Int.cast_zero, zero_mul, add_zero] at h2π
    have hc : ∀ {a b : ℝ}, ContinuousOn θ (Set.Icc a b) := hθc.continuousOn
    obtain ⟨y, ⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩ :
        ∃ y, y ∈ θ '' Set.Ioo 0 π ∧ y ∈ θ '' Set.Ioo π (2 * π) := by
      refine ⟨(θ 0 + θ π) / 2, ?_, ?_⟩ <;>
        rcases (hne (a := 0) (b := π) (by linarith) (by linarith)).lt_or_gt with h | h
      · exact intermediate_value_Ioo hpi.le hc ⟨by linarith, by linarith⟩
      · exact intermediate_value_Ioo' hpi.le hc ⟨by linarith, by linarith⟩
      · exact intermediate_value_Ioo' (by linarith) hc ⟨by linarith, by linarith⟩
      · exact intermediate_value_Ioo (by linarith) hc ⟨by linarith, by linarith⟩
    exact hne (by linarith [ha.2, hb.1]) (by linarith [ha.1, hb.2]) (hay.trans hby.symm)
  · have h2 : d 0 ≤ -2 ∨ 2 ≤ d 0 := by omega
    rcases h2 with h | h
    · have hcast : ((d 0 : ℤ) : ℝ) ≤ -2 := by exact_mod_cast h
      obtain ⟨b, hb, hby⟩ := intermediate_value_Ioo' (a := 0) (b := 2 * π) (by linarith)
        hθc.continuousOn
        (show θ 0 + ((-1 : ℤ) : ℝ) * (2 * π) ∈ Set.Ioo (θ (2 * π)) (θ 0) from
          ⟨by push_cast; nlinarith, by push_cast; linarith⟩)
      exact hwrap hb.1 hb.2 hby
    · have hcast : (2 : ℝ) ≤ ((d 0 : ℤ) : ℝ) := by exact_mod_cast h
      obtain ⟨b, hb, hby⟩ := intermediate_value_Ioo (a := 0) (b := 2 * π) (by linarith)
        hθc.continuousOn
        (show θ 0 + ((1 : ℤ) : ℝ) * (2 * π) ∈ Set.Ioo (θ 0) (θ (2 * π)) from
          ⟨by push_cast; linarith, by push_cast; nlinarith⟩)
      exact hwrap hb.1 hb.2 hby

end HopfPair

end Knot
