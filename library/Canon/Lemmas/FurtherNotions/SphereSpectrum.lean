/-
An infinite loop space that is not path connected.
-/
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.FurtherNotions.MetricSpectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The infinite loop sequence of the spheres

## Main definitions

* `MetricSpectrum.sphereSpectrum`: the spheres, with the maps `Sⁿ → ΩSⁿ⁺¹` that send a point to a
  circle through it and the base point.

## Main statements

* `MetricSpectrum.not_joined`: the zeroth space of its infinite loop sequence is not path connected.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace MetricSpectrum

/-- Close points of a unit sphere are joined by short paths, continuously in both ends. -/
theorem exists_short (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ h : C({p : sphere (0 : E) 1 × sphere (0 : E) 1 // dist p.1 p.2 < 1} × I, sphere (0 : E) 1),
      ∀ p, h (p, 0) = p.1.1 ∧ h (p, 1) = p.1.2 ∧
        ∀ s, dist (h (p, s)) p.1.1 ≤ 2 * dist p.1.1 p.1.2 := by
  let v (q : {p : sphere (0 : E) 1 × sphere (0 : E) 1 // dist p.1 p.2 < 1} × I) : E :=
    q.1.1.1.1 + (q.2 : ℝ) • (q.1.1.2.1 - q.1.1.1.1)
  have hx (x : sphere (0 : E) 1) : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hd (q) : ‖v q - q.1.1.1.1‖ ≤ dist q.1.1.1 q.1.1.2 := by
    rw [show v q - q.1.1.1.1 = (q.2 : ℝ) • (q.1.1.2.1 - q.1.1.1.1) from add_sub_cancel_left _ _,
      norm_smul, Real.norm_of_nonneg q.2.2.1, Subtype.dist_eq, dist_comm, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) q.2.2.2
  have hv (q) : |‖v q‖ - 1| ≤ dist q.1.1.1 q.1.1.2 := by
    have := (abs_norm_sub_norm_le _ _).trans (hd q)
    rwa [hx] at this
  have h0 (q) : ‖v q‖ ≠ 0 := by
    intro h
    have := (hv q).trans_lt q.1.2
    norm_num [h] at this
  have hc : Continuous v := by fun_prop
  have hu (q) : ‖v q‖⁻¹ • v q ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 q)]
  refine ⟨⟨fun q => ⟨‖v q‖⁻¹ • v q, hu q⟩, ((hc.norm.inv₀ h0).smul hc).subtype_mk hu⟩,
    fun p => ⟨?_, ?_, fun s => ?_⟩⟩
  · exact Subtype.ext (by simp [v, hx])
  · exact Subtype.ext (by simp [v, hx])
  · rw [Subtype.dist_eq, dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (v (p, s)) _).trans ?_
    have h1 : ‖‖v (p, s)‖⁻¹ • v (p, s) - v (p, s)‖ = |‖v (p, s)‖ - 1| := by
      rw [show ‖v (p, s)‖⁻¹ • v (p, s) - v (p, s) = (‖v (p, s)‖⁻¹ - 1) • v (p, s) by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      nth_rewrite 2 [← abs_of_nonneg (norm_nonneg (v (p, s)))]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ (h0 _), one_mul, abs_sub_comm]
    have := hv (p, s)
    have := hd (p, s)
    simp only [ContinuousMap.coe_mk] at *
    linarith

/-- The unit sphere of dimension `n`. -/
abbrev Sphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The point `(w, r)`. -/
def app {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) w r)

variable {n : ℕ}

theorem norm_app_sq (w : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ‖app w r‖ ^ 2 = ‖w‖ ^ 2 + r ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, app]

theorem app_sub (w w' : EuclideanSpace ℝ (Fin n)) (r r' : ℝ) :
    app w r - app w' r' = app (w - w') (r - r') := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [app]

theorem continuous_app : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => app p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp <;> fun_prop

/-- The base point of the sphere. -/
def basePoint (n : ℕ) : Sphere n := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem norm_coe (x : Sphere n) : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2

/-- `‖e + v‖ = ‖e‖` in terms of `v`. -/
theorem two_mul_inner_add (e x : Sphere n) :
    2 * inner ℝ e.1 (x.1 - e.1) + ‖x.1 - e.1‖ ^ 2 = 0 := by
  have h := norm_add_sq_real e.1 (x.1 - e.1)
  rw [add_sub_cancel, norm_coe, norm_coe] at h
  linarith

/-- The circle through the base point `e` and `x` that is orthogonal to the smaller sphere. -/
def circle (x : Sphere n) (t : ℝ) : Sphere (n + 1) :=
  ⟨app ((basePoint n).1 + Real.sin (π * t) ^ 2 • (x.1 - (basePoint n).1))
    (Real.sin (π * t) * Real.cos (π * t) * ‖x.1 - (basePoint n).1‖), by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      norm_app_sq, norm_add_sq_real, norm_coe, inner_smul_right, norm_smul, Real.norm_of_nonneg
        (sq_nonneg _)]
    linear_combination Real.sin (π * t) ^ 2 * two_mul_inner_add (basePoint n) x +
      Real.sin (π * t) ^ 2 * ‖x.1 - (basePoint n).1‖ ^ 2 * Real.sin_sq_add_cos_sq (π * t)⟩

theorem continuous_circle : Continuous fun p : Sphere n × ℝ => circle p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_app.comp (Continuous.prodMk ?_ ?_)) _ <;> fun_prop

theorem dist_circle_le (x y : Sphere n) (t : ℝ) : dist (circle x t) (circle y t) ≤ dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simp only [circle]
  rw [app_sub, norm_app_sq, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _), ← mul_sub]
  have h := abs_norm_sub_norm_le (x.1 - (basePoint n).1) (y.1 - (basePoint n).1)
  rw [sub_sub_sub_cancel_right] at h
  have h2 := sq_le_sq.2 (h.trans (le_abs_self _))
  have h3 := Real.sin_sq_add_cos_sq (π * t)
  have h4 := sq_nonneg (Real.cos (π * t))
  calc _ = Real.sin (π * t) ^ 2 * (Real.sin (π * t) ^ 2 * ‖x.1 - y.1‖ ^ 2 + Real.cos (π * t) ^ 2 *
        (‖x.1 - (basePoint n).1‖ - ‖y.1 - (basePoint n).1‖) ^ 2) := by ring
    _ ≤ Real.sin (π * t) ^ 2 * (Real.sin (π * t) ^ 2 * ‖x.1 - y.1‖ ^ 2 + Real.cos (π * t) ^ 2 *
        ‖x.1 - y.1‖ ^ 2) := by gcongr
    _ = Real.sin (π * t) ^ 2 * ‖x.1 - y.1‖ ^ 2 := by rw [← add_mul, h3, one_mul]
    _ ≤ ‖x.1 - y.1‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by linarith)

theorem dist_circle_half (x y : Sphere n) :
    dist (circle x (1 / 2)) (circle y (1 / 2)) = dist x y := by
  have h : π * (1 / 2) = π / 2 := by ring
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
  simp only [circle]
  rw [app_sub, norm_app_sq, h, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp

theorem circle_basePoint (t : ℝ) : circle (basePoint n) t = basePoint (n + 1) := by
  refine Subtype.ext ?_
  simp only [circle, sub_self, smul_zero, add_zero, norm_zero, mul_zero]
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [app, basePoint, Fin.snoc_last, PiLp.single_apply,
      if_neg (Fin.last_pos).ne']
  · simp only [app, basePoint, Fin.snoc_castSucc, PiLp.single_apply,
      Fin.castSucc_eq_zero_iff]

theorem circle_of_sin_eq_zero (x : Sphere n) {t : ℝ} (ht : Real.sin (π * t) = 0) :
    circle x t = basePoint (n + 1) := by
  rw [← circle_basePoint 0]
  exact Subtype.ext (by simp [circle, ht])

theorem app_injective {w w' : EuclideanSpace ℝ (Fin n)} {r r' : ℝ} (h : app w r = app w' r') :
    w = w' ∧ r = r' := by
  have h' := congrArg WithLp.ofLp h
  exact ⟨PiLp.ext fun i => by simpa [app] using congrFun h' i.castSucc,
    by simpa [app] using congrFun h' (Fin.last n)⟩

theorem eq_and_eq_of_circle_eq {x y : Sphere n} {s t : I} (h : circle x s = circle y t)
    (hb : circle x s ≠ basePoint (n + 1)) : x = y ∧ s = t := by
  obtain ⟨h₁, h₂⟩ := app_injective (congrArg Subtype.val h)
  have hpos {u : I} (hu : Real.sin (π * u) ≠ 0) : 0 < Real.sin (π * u) :=
    lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le u.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le u.2.2)) hu.symm
  have hs := hpos fun hs => hb (circle_of_sin_eq_zero x hs)
  have ht := hpos fun ht => hb (h.trans (circle_of_sin_eq_zero y ht))
  have hx : x.1 - (basePoint n).1 ≠ 0 := fun hx => hb (by
    rw [show x = basePoint n from Subtype.ext (sub_eq_zero.1 hx), circle_basePoint])
  have hn := norm_pos_iff.2 hx
  have h₁ := add_left_cancel h₁
  set a := Real.sin (π * s)
  set b := Real.sin (π * t)
  have hv : y.1 - (basePoint n).1 = (a ^ 2 / b ^ 2) • (x.1 - (basePoint n).1) := by
    rw [div_eq_inv_mul, mul_smul, h₁, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hx2 := two_mul_inner_add (basePoint n) x
  have hy2 := two_mul_inner_add (basePoint n) y
  have hl : 0 < a ^ 2 / b ^ 2 := by positivity
  rw [hv, inner_smul_right, norm_smul, Real.norm_of_nonneg hl.le] at hy2
  have hl1 : a ^ 2 / b ^ 2 = 1 := by
    have : (a ^ 2 / b ^ 2) * (‖x.1 - (basePoint n).1‖ ^ 2) * (a ^ 2 / b ^ 2 - 1) = 0 := by
      linear_combination hy2 - (a ^ 2 / b ^ 2) * hx2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  rw [hl1, one_smul] at hv
  have hab : a = b := by
    rw [div_eq_one_iff_eq (by positivity)] at hl1
    exact (pow_left_inj₀ hs.le ht.le two_ne_zero).1 hl1
  refine ⟨Subtype.ext (sub_left_injective hv).symm, Subtype.ext ?_⟩
  rw [hv, ← hab] at h₂
  have hc := mul_left_cancel₀ hs.ne' (mul_right_cancel₀ hn.ne' h₂)
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
    ⟨mul_nonneg Real.pi_pos.le s.2.1, mul_le_of_le_one_right Real.pi_pos.le s.2.2⟩
    ⟨mul_nonneg Real.pi_pos.le t.2.1, mul_le_of_le_one_right Real.pi_pos.le t.2.2⟩ hc)

theorem eq_basePoint_of_circle {x : Sphere n} {t : I} (h : circle x t = basePoint (n + 1)) :
    x = basePoint n ∨ t = 0 ∨ t = 1 := by
  rw [← circle_basePoint t] at h
  have h₁ := add_left_cancel (app_injective (congrArg Subtype.val h)).1
  rw [sub_self, smul_zero, smul_eq_zero, sub_eq_zero, pow_eq_zero_iff two_ne_zero] at h₁
  refine h₁.symm.imp Subtype.ext fun hs => ?_
  by_contra! ht
  have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => ht.1 (Subtype.ext h.symm)
  have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht.2 (Subtype.ext h)
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
    (mul_lt_of_lt_one_right Real.pi_pos h1)).ne' hs

theorem exists_circle_eq (z : Sphere (n + 1)) : ∃ (x : Sphere n) (t : I), circle x t = z := by
  let e := basePoint n
  obtain ⟨v, r, hz⟩ : ∃ v r, z.1 = app (e.1 + v) r :=
    ⟨WithLp.toLp 2 (Fin.init z.1.ofLp) - e.1, z.1.ofLp (Fin.last _), by
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [app]⟩
  have h := norm_app_sq (e.1 + v) r
  rw [← hz, norm_coe, norm_add_sq_real, norm_coe] at h
  by_cases hv : v = 0
  · refine ⟨e, 0, (circle_basePoint _).trans (Subtype.ext ?_)⟩
    have hr : r = 0 := by
      rw [hv, norm_zero, inner_zero_right] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [hz, hv, hr, add_zero, ← circle_basePoint 0]
    simp [circle, e]
  have hn := norm_pos_iff.2 hv
  have hs : 0 < ‖v‖ ^ 2 + r ^ 2 := by positivity
  let u := r / √(‖v‖ ^ 2 + r ^ 2)
  have hu : u ^ 2 = r ^ 2 / (‖v‖ ^ 2 + r ^ 2) := by rw [div_pow, Real.sq_sqrt hs.le]
  have hu1 : |u| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, hu, div_le_one hs]
    linarith [sq_nonneg ‖v‖]
  let m := (‖v‖ ^ 2 + r ^ 2) / ‖v‖ ^ 2
  have hm : 0 < m := by positivity
  let x : Sphere n := ⟨e.1 + m • v, by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      norm_add_sq_real, norm_coe, inner_smul_right, norm_smul, Real.norm_of_nonneg hm.le]
    have : m * ‖v‖ ^ 2 = ‖v‖ ^ 2 + r ^ 2 := div_mul_cancel₀ _ (by positivity)
    linear_combination m * this - m * h⟩
  refine ⟨x, ⟨Real.arccos u / π, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, Subtype.ext ?_⟩
  have hsin : Real.sin (Real.arccos u) = ‖v‖ / √(‖v‖ ^ 2 + r ^ 2) := by
    rw [Real.sin_arccos, hu, ← Real.sqrt_sq (div_nonneg hn.le (Real.sqrt_nonneg _)), div_pow,
      Real.sq_sqrt hs.le]
    congr 1
    field_simp
    ring
  have hcos : Real.cos (Real.arccos u) = u :=
    Real.cos_arccos (neg_le_of_abs_le hu1) (le_of_abs_le hu1)
  have hx : x.1 - e.1 = m • v := add_sub_cancel_left _ _
  simp only [circle, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [hz, hx, hsin, hcos, smul_smul, norm_smul, Real.norm_of_nonneg hm.le]
  congr 2
  · have : ‖v‖ ^ 2 / (‖v‖ ^ 2 + r ^ 2) * m = 1 := by
      simp only [m]
      field_simp
    rw [div_pow, Real.sq_sqrt hs.le, this, one_smul]
  · rw [div_mul_div_comm, Real.mul_self_sqrt hs.le]
    simp only [m]
    field_simp

/-- The sphere with its base point. -/
abbrev pointedSphere (n : ℕ) : Pointed := ⟨Sphere n, basePoint n⟩

/-- The circles as based loops. -/
def circleLoop (x : Sphere n) : (loops (pointedSphere (n + 1))).X :=
  ⟨⟨fun t => circle x (t : ℝ),
      continuous_circle.comp (f := fun t : I => (x, (t : ℝ))) (by fun_prop)⟩,
    circle_of_sin_eq_zero x (t := ((0 : I) : ℝ)) (by simp),
    circle_of_sin_eq_zero x (t := ((1 : I) : ℝ)) (by simp)⟩

theorem isometry_circleLoop : Isometry (circleLoop (n := n)) := Isometry.of_dist_eq fun x y => by
  refine le_antisymm ((ContinuousMap.dist_le dist_nonneg).2 fun t => dist_circle_le x y t) ?_
  rw [← dist_circle_half]
  exact ContinuousMap.dist_apply_le_dist (f := (circleLoop x).1) (g := (circleLoop y).1)
    ⟨1 / 2, by norm_num, by norm_num⟩

/-- **The sphere spectrum**, with the maps `Sⁿ → ΩSⁿ⁺¹` that send a point to a circle. -/
def sphereSpectrum : Prespectrum where
  Z := pointedSphere
  susp _ := ⟨circleLoop, isometry_circleLoop,
    Subtype.ext (ContinuousMap.ext fun t => circle_basePoint t)⟩
  isEquiconnected _ := exists_short _

/-- The points of the sphere in the later stages. -/
def unit : ∀ k n, Sphere n → (sphereSpectrum.stage k n).X
  | 0, _ => id
  | k + 1, n => fun x => (sphereSpectrum.bond k n).toFun (unit k n x)

theorem unit_succ_apply : ∀ k n (x : Sphere n) (t : I),
    (unit (k + 1) n x : (loops (sphereSpectrum.stage k (n + 1))).X).1 t =
      unit k (n + 1) (circle x t)
  | 0, _, _, _ => rfl
  | k + 1, n, x, t => congrArg (sphereSpectrum.bond k (n + 1)).toFun (unit_succ_apply k n x t)

theorem ι_unit (k n : ℕ) (x : Sphere n) :
    sphereSpectrum.ι k n (unit k n x) = sphereSpectrum.ι 0 n x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Prespectrum.ι_bond k n _).trans ih

/-- The suspension `Sⁿ × [0, 1] → Sⁿ⁺¹`, with a parameter. -/
def suspend (n : ℕ) : C(I × (Sphere n × I), I × Sphere (n + 1)) :=
  ⟨fun p => (p.1, circle p.2.1 p.2.2), continuous_fst.prodMk (continuous_circle.comp
    (f := fun p : I × (Sphere n × I) => (p.2.1, (p.2.2 : ℝ))) (by fun_prop))⟩

theorem isQuotientMap_suspend (n : ℕ) : IsQuotientMap (suspend n) :=
  (suspend n).continuous.isClosedMap.isQuotientMap (suspend n).continuous fun q => by
    obtain ⟨x, t, h⟩ := exists_circle_eq q.2
    exact ⟨(q.1, (x, t)), Prod.ext rfl h⟩

/-- The spheres are not null-homotopic in the later stages. -/
theorem not_null : ∀ k n (H : C(I × Sphere n, (sphereSpectrum.stage k n).X)),
    (∀ x, H (0, x) = unit k n x) → (∀ x, H (1, x) = (sphereSpectrum.stage k n).pt) →
    ¬ ∀ s, H (s, basePoint n) = (sphereSpectrum.stage k n).pt
  | 0, n, H, h0, h1, _ => Brouwer.not_nullhomotopic_id_sphere ⟨basePoint n, ⟨⟨H, h0, h1⟩⟩⟩
  | k + 1, n, H, h0, h1, hb => by
    let P := sphereSpectrum.stage k (n + 1)
    let H' (p : I × Sphere n) : (loops P).X := H p
    have hH' : Continuous H' := H.continuous
    let g : C(I × (Sphere n × I), P.X) := ⟨fun p => (H' (p.1, p.2.1)).1 p.2.2, by fun_prop⟩
    have hpt (γ : (loops P).X) (t : I) (ht : γ = (loops P).pt ∨ t = 0 ∨ t = 1) :
        γ.1 t = P.pt := by
      rcases ht with rfl | rfl | rfl
      exacts [rfl, γ.2.1, γ.2.2]
    have hg : Function.FactorsThrough g (suspend n) := by
      rintro ⟨s, x, t⟩ ⟨s', y, t'⟩ hp
      obtain ⟨rfl, h⟩ : s = s' ∧ circle x t = circle y t' := Prod.ext_iff.1 hp
      by_cases hx : circle x t = basePoint (n + 1)
      · have hval (z : Sphere n) (u : I) (hz : circle z u = basePoint (n + 1)) :
            (H' (s, z)).1 u = P.pt :=
          hpt _ u ((eq_basePoint_of_circle hz).imp_left fun h =>
            (congrArg (fun z => H' (s, z)) h).trans (hb s))
        exact (hval x t hx).trans (hval y t' (h.symm.trans hx)).symm
      · obtain ⟨rfl, rfl⟩ := eq_and_eq_of_circle_eq h hx
        rfl
    let G : C(I × Sphere (n + 1), P.X) := (isQuotientMap_suspend n).lift g hg
    have hG (s : I) (x : Sphere n) (t : I) : G (s, circle x t) = (H' (s, x)).1 t :=
      DFunLike.congr_fun ((isQuotientMap_suspend n).lift_comp g hg) (s, (x, t))
    refine not_null k (n + 1) G (fun z => ?_) (fun z => ?_) fun s => ?_
    · obtain ⟨x, t, rfl⟩ := exists_circle_eq z
      rw [hG, ← unit_succ_apply]
      exact congrArg (fun γ : (loops P).X => γ.1 t) (h0 x)
    · obtain ⟨x, t, rfl⟩ := exists_circle_eq z
      rw [hG]
      exact hpt _ t (.inl (h1 x))
    · rw [← circle_basePoint ((0 : I) : ℝ), hG]
      exact hpt _ 0 (.inr (.inl rfl))

theorem eq_basePoint_or_neg (x : Sphere 0) : x = basePoint 0 ∨ x = -basePoint 0 := by
  have h : (x.1 0) ^ 2 = 1 := by
    have := norm_coe x
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, EuclideanSpace.norm_sq_eq] at this
    simpa using this
  refine (mul_self_eq_one_iff.1 ((sq _).symm.trans h)).imp (fun h => ?_) fun h => ?_
  all_goals
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Fin.fin_one_eq_zero i]
    simpa [basePoint] using h

/-- **The zeroth space of the sphere spectrum is not path connected.** -/
theorem not_joined : ¬ Joined (sphereSpectrum.limit 0).pt
    (sphereSpectrum.ι 0 0 (-basePoint 0 : Sphere 0)) := by
  rintro ⟨γ⟩
  obtain ⟨δ, hδ, hγ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (1 / 4) (by norm_num)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
  obtain ⟨l, p, hp, hp', -⟩ := Prespectrum.exists_path (E := sphereSpectrum) (ε := 1 / 4)
    (by norm_num) m γ.toContinuousMap (fun s t hst => hγ (hst.trans_lt hm)) 0 (basePoint 0)
    (-basePoint 0 : Sphere 0)
    (by rw [Path.coe_toContinuousMap, γ.source]; exact (dist_self _).trans_lt (by norm_num))
    (by rw [Path.coe_toContinuousMap, γ.target]; exact (dist_self _).trans_lt (by norm_num))
  have h0 : p 0 = (sphereSpectrum.stage l 0).pt :=
    (Prespectrum.isometry_ι l 0).injective (hp.trans (Prespectrum.ι_pt l 0).symm)
  have h1 : p 1 = unit l 0 (-basePoint 0) :=
    (Prespectrum.isometry_ι l 0).injective (hp'.trans (ι_unit l 0 _).symm)
  have hu : unit l 0 (basePoint 0) = (sphereSpectrum.stage l 0).pt :=
    (Prespectrum.isometry_ι l 0).injective ((ι_unit l 0 _).trans (Prespectrum.ι_pt l 0).symm)
  let c (x : Sphere 0) : I := Set.projIcc 0 1 zero_le_one ((1 - x.1 0) / 2)
  have hc : Continuous c := continuous_projIcc.comp (by fun_prop)
  have hc0 : c (basePoint 0) = 0 := by simp [c, basePoint]
  have hc1 : c (-basePoint 0) = 1 := by simp [c, basePoint]
  refine not_null l 0 ⟨fun q => p (σ q.1 * c q.2), by fun_prop⟩ (fun x => ?_) (fun x => ?_)
    fun s => ?_
  · rcases eq_basePoint_or_neg x with rfl | rfl
    · simp [hc0, h0, hu]
    · simp [hc1, h1]
  · simp [h0]
  · simp [hc0, h0]

end MetricSpectrum
