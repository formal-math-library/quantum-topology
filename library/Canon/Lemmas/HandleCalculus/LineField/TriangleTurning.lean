/-
Turning along the sides of triangles.
-/
import Canon.Lemmas.HandleCalculus.LineField.TriangleWinding
import Canon.Lemmas.Topology.LogPieces
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Determinant

/-!
# Turning along the sides of triangles

The turning of a complex function along a segment, the sign of a triangle in the plane and their
rules: a function without zeros on a triangle does not turn round it, and the linear function of
a plane triangle turns once, with the sign of the triangle, round each inner point.

## Main definitions and results

* `Complex.segTurn`: the turning along a segment.
* `Complex.triangleDet`: twice the signed area of a triangle.
* `Complex.segTurn_triangle`, `Complex.sign_mul_segTurn_triangle`: the turning round a triangle.
* `Complex.exists_mem_both_triangles`: triangles on the same side of a common edge overlap.
-/

noncomputable section

open Set
open scoped Real ComplexConjugate

namespace Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The change of the argument of `F` along the segment from `v` to `w`. -/
def segTurn (F : V → ℂ) (v w : V) : ℝ :=
  (logChange fun t : unitInterval => F (AffineMap.lineMap v w (t : ℝ))).im

/-- Twice the signed area of the triangle with corners `u`, `v`, `w`. -/
def triangleDet (u v w : ℂ) : ℝ :=
  (conj (v - u) * (w - u)).im

/-- The signed area in coordinates. -/
theorem triangleDet_eq (u v w : ℂ) :
    triangleDet u v w = (v.re - u.re) * (w.im - u.im) - (v.im - u.im) * (w.re - u.re) := by
  simp [triangleDet]
  ring

/-- The signed area is invariant under cyclic permutations. -/
theorem triangleDet_rotate (u v w : ℂ) : triangleDet v w u = triangleDet u v w := by
  simp only [triangleDet_eq]; ring

/-- Exchanging two corners reverses the sign. -/
theorem triangleDet_swap (u v w : ℂ) : triangleDet v u w = -triangleDet u v w := by
  simp only [triangleDet_eq]; ring

/-- An affine map multiplies signed areas by its determinant. -/
theorem triangleDet_map (a : ℂ →ᵃ[ℝ] ℂ) (u v w : ℂ) :
    triangleDet (a u) (a v) (a w) = LinearMap.det a.linear * triangleDet u v w := by
  have hdet : LinearMap.det a.linear =
      (a.linear 1).re * (a.linear I).im - (a.linear I).re * (a.linear 1).im := by
    rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, basisOneI]
  have happ : ∀ z : ℂ, a.linear z = z.re • a.linear 1 + z.im • a.linear I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hsub : ∀ p q : ℂ, a q - a p = a.linear (q - p) := fun p q => by
    rw [← vsub_eq_sub, ← vsub_eq_sub, a.linearMap_vsub]
  rw [triangleDet, hsub, hsub, happ (v - u), happ (w - u), triangleDet_eq, hdet]
  simp
  ring

/-- A corner in the span of the other two sides gives a triangle without area. -/
theorem triangleDet_lineMap (u v : ℂ) (t : ℝ) :
    triangleDet u v (AffineMap.lineMap u v t) = 0 := by
  simp [triangleDet_eq, AffineMap.lineMap_apply_module]
  ring

/-- A point with no area against a nonzero side is a multiple of it. -/
theorem exists_smul_eq_of_cross_eq_zero {d z : ℂ} (hd : d ≠ 0)
    (h : d.re * z.im - d.im * z.re = 0) : ∃ q : ℝ, z = q • d := by
  have hN : d.re * d.re + d.im * d.im ≠ 0 := (normSq_pos.2 hd).ne'
  refine ⟨(d.re * z.re + d.im * z.im) / (d.re * d.re + d.im * d.im), Complex.ext ?_ ?_⟩ <;>
    simp only [smul_re, smul_im, smul_eq_mul, div_mul_eq_mul_div] <;> rw [eq_div_iff hN]
  · linear_combination -d.im * h
  · linear_combination d.re * h

/-- An injective affine map gives a triangle with area. -/
theorem triangleDet_ne_zero_of_injOn {a : V →ᵃ[ℝ] ℂ} {u v w : V}
    (hind : AffineIndependent ℝ ![u, v, w]) (hinj : InjOn a (convexHull ℝ {u, v, w})) :
    triangleDet (a u) (a v) (a w) ≠ 0 := by
  intro h0
  set p := a v - a u with hp
  set q := a w - a u with hq
  obtain ⟨s, t, hst, hrel⟩ : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s • p + t • q = 0 := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hq0]⟩
    · obtain ⟨r, hr⟩ := exists_smul_eq_of_cross_eq_zero (z := p) hq0 (by
        rw [triangleDet_eq] at h0
        simp only [hp, hq, sub_re, sub_im]
        linarith)
      exact ⟨1, -r, Or.inl one_ne_zero, by simp [hr]⟩
  set τ : ℝ := 1 / (4 * (|s| + |t| + 1))
  have hτ : 0 < τ := by positivity
  have hbound : τ * |s| ≤ 1 / 4 ∧ τ * |t| ≤ 1 / 4 := by
    constructor <;>
    · rw [show τ = 1 / (4 * (|s| + |t| + 1)) from rfl, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg s, abs_nonneg t]
  have hmem : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ 1 →
      α • (v - u) + β • (w - u) + u ∈ convexHull ℝ ({u, v, w} : Set V) := fun α β ha hb hab => by
    have := (convex_convexHull ℝ ({u, v, w} : Set V)).sum_mem (t := Finset.univ)
      (w := ![1 - α - β, α, β]) (z := ![u, v, w])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp)
    convert this using 1
    simp [Fin.sum_univ_three, smul_sub, sub_smul]
    abel
  have hval : ∀ α β : ℝ, a (α • (v - u) + β • (w - u) + u) = α • p + β • q + a u := fun α β => by
    rw [← vadd_eq_add (_ + _) u, a.map_vadd, map_add, map_smul, map_smul, vadd_eq_add]
    simp only [← vsub_eq_sub, a.linearMap_vsub, hp, hq]
  have hs := abs_le.1 ((abs_mul τ s).trans_le (by rw [abs_of_pos hτ]))
  have ht := abs_le.1 ((abs_mul τ t).trans_le (by rw [abs_of_pos hτ]))
  have heq := hinj (hmem (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num))
    (hmem (1 / 4 + τ * s) (1 / 4 + τ * t) (by linarith) (by linarith) (by linarith))
    (by
      rw [hval, hval, add_smul, add_smul, mul_smul, mul_smul,
        show (1 / 4 : ℝ) • p + τ • s • p + ((1 / 4 : ℝ) • q + τ • t • q) + a u =
          (1 / 4 : ℝ) • p + (1 / 4 : ℝ) • q + τ • (s • p + t • q) + a u by rw [smul_add]; abel,
        hrel, smul_zero, add_zero])
  have hz : (τ * s) • (v - u) + (τ * t) • (w - u) = 0 := by
    rw [add_left_inj, add_smul, add_smul] at heq
    rw [← sub_eq_zero] at heq
    linear_combination (norm := module) (-1 : ℝ) • heq
  have := (affineIndependent_iff.1 hind) Finset.univ
    ![-(τ * s) - τ * t, τ * s, τ * t] (by simp [Fin.sum_univ_three]; ring)
    (by
      rw [← hz]
      simp [Fin.sum_univ_three, smul_sub, sub_smul, neg_smul]
      abel)
  have h1 := this 1 (Finset.mem_univ _)
  have h2 := this 2 (Finset.mem_univ _)
  simp [hτ.ne'] at h1 h2
  exact hst.elim (· h1) (· h2)

/-- Triangles on the same side of a common edge have a common point off its line. -/
theorem exists_mem_both_triangles {u v w w' : ℂ}
    (h : 0 < triangleDet u v w * triangleDet u v w') :
    ∃ y, y ∈ convexHull ℝ {u, v, w} ∧ y ∈ convexHull ℝ {u, v, w'} ∧ triangleDet u v y ≠ 0 := by
  set D := triangleDet u v w
  set D' := triangleDet u v w'
  have hD' : D' ≠ 0 := right_ne_zero_of_mul h.ne'
  set p := D / D'
  have hp : 0 < p := by
    have : p = D * D' / (D' * D') := by rw [mul_div_mul_right _ _ hD']
    rw [this]
    exact div_pos h (mul_self_pos.2 hD')
  -- the side coordinate of `w - p • (w' - m) - m` along the edge
  set m : ℂ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  set z := w - m - p • (w' - m)
  have hz : (v.re - u.re) * z.im - (v.im - u.im) * z.re = 0 := by
    have e : (v.re - u.re) * z.im - (v.im - u.im) * z.re = D - p * D' := by
      simp [z, m, D, D', triangleDet_eq]
      ring
    rw [e, div_mul_cancel₀ _ hD', sub_self]
  obtain ⟨q, hq⟩ := exists_smul_eq_of_cross_eq_zero (d := v - u) (z := z) (sub_ne_zero.2 fun e =>
    left_ne_zero_of_mul h.ne' (by simp [D, triangleDet_eq, e])) (by simpa using hz)
  set τ : ℝ := 1 / (2 * (p + 2 * |q|) + 2)
  have hτ : 0 < τ := by positivity
  have hτb : τ * (2 * (p + 2 * |q|) + 2) = 1 := one_div_mul_cancel (by positivity)
  refine ⟨(1 - τ) • m + τ • w, ?_, ?_, ?_⟩
  · refine (convex_convexHull ℝ _) ?_ (subset_convexHull ℝ _ (by simp)) ?_ hτ.le (by ring)
    · exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
    · nlinarith [abs_nonneg q]
  · have := (convex_convexHull ℝ ({u, v, w'} : Set ℂ)).sum_mem (t := Finset.univ)
      (w := ![1 / 2 - τ * p / 2 - τ * q, 1 / 2 - τ * p / 2 + τ * q, τ * p]) (z := ![u, v, w'])
      (fun i _ => by
        fin_cases i <;> simp <;>
          nlinarith [le_abs_self q, neg_abs_le q, mul_nonneg hτ.le hp.le, abs_nonneg q])
      (by simp [Fin.sum_univ_three]; ring)
      fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp)
    convert this using 1
    have e : w = m + p • (w' - m) + q • (v - u) := by rw [← hq]; simp only [z]; abel
    rw [e]
    simp only [Fin.sum_univ_three, m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  · have e : triangleDet u v ((1 - τ) • m + τ • w) = τ * D := by
      simp [m, D, triangleDet_eq]
      ring
    rw [e]
    exact mul_ne_zero hτ.ne' (left_ne_zero_of_mul h.ne')

/-- Functions equal on a segment turn alike along it. -/
theorem segTurn_congr {F G : V → ℂ} {v w : V} (h : EqOn F G (segment ℝ v w)) :
    segTurn F v w = segTurn G v w := by
  rw [segTurn, segTurn]
  congr 2
  exact funext fun t => h (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ t.2)

/-- An affine function turns as the segment between its values. -/
theorem segTurn_affine (a : V →ᵃ[ℝ] ℂ) (v w : V) :
    segTurn a v w = (logChange (segmentCurve (a v) (a w))).im := by
  rw [segTurn]
  congr 2
  funext t
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  simp [segmentCurve, real_smul]

/-- **The linear function of a triangle.**  It turns once round each inner point, in the sense of
the sign of the triangle. -/
theorem sign_mul_segTurn_triangle {a : V →ᵃ[ℝ] ℂ} {u v w : V} {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hsum : α + β + γ = 1) (h0 : α • a u + β • a v + γ • a w = 0)
    (hD : triangleDet (a u) (a v) (a w) ≠ 0) :
    Real.sign (triangleDet (a u) (a v) (a w)) *
      (segTurn a u v + segTurn a v w + segTurn a w u) = 2 * π := by
  simp only [segTurn_affine]
  have cross : ∀ {x y z : ℂ} {α β γ : ℝ}, α + β + γ = 1 → α • x + β • y + γ • z = 0 →
      (conj x * y).im = γ * triangleDet x y z := by
    intro x y z α β γ hsum h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    rw [triangleDet_eq]
    simp
    linear_combination -((x.im - y.im) * hre + (y.re - x.re) * him +
      (x.re * y.im - x.im * y.re) * hsum)
  have key : ∀ {x y z : ℂ} {α β γ : ℝ}, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
      α • x + β • y + γ • z = 0 → 0 < triangleDet x y z →
      (logChange (segmentCurve x y)).im + (logChange (segmentCurve y z)).im +
        (logChange (segmentCurve z x)).im = 2 * π := by
    intro x y z α β γ hα hβ hγ hsum h0 hD
    have h := sum_logChange_segment_eq_two_pi_I (u := x) (v := y) (w := z)
      (by rw [cross hsum h0]; positivity)
      (by rw [cross (α := β) (β := γ) (γ := α) (z := x) (by linarith) (by rw [← h0]; abel),
        triangleDet_rotate]; positivity)
      (by rw [cross (α := γ) (β := α) (γ := β) (z := y) (by linarith) (by rw [← h0]; abel),
        triangleDet_rotate, triangleDet_rotate]; positivity)
    simpa using congrArg Complex.im h
  rcases hD.lt_or_gt with h | h
  · have h' := key hβ hα hγ (by linarith) (x := a v) (y := a u) (z := a w)
      (by rw [← h0]; abel) (by rw [triangleDet_swap]; linarith)
    have hrev : ∀ {x y z : ℂ} {α β γ : ℝ}, 0 < γ → α + β + γ = 1 →
        α • x + β • y + γ • z = 0 → triangleDet x y z ≠ 0 →
        (logChange (segmentCurve y x)).im = -(logChange (segmentCurve x y)).im := by
      intro x y z α β γ hγ hsum h0 hD
      have hne : ∀ t, segmentCurve x y t ≠ 0 := fun t e => by
        have hre := congrArg Complex.re e
        have him := congrArg Complex.im e
        simp [segmentCurve] at hre him
        refine mul_ne_zero hγ.ne' hD ?_
        rw [← cross hsum h0]
        simp
        linear_combination (x.re - y.re) * him - (x.im - y.im) * hre
      obtain ⟨l, hl, hle⟩ := exists_continuous_log_of_ne_zero (continuous_segmentCurve x y) hne
      rw [logChange_eq hl hle, logChange_eq (ℓ := fun t => l (unitInterval.symm t))
        (hl.comp unitInterval.continuous_symm) fun t => by
          rw [hle]; simp [segmentCurve, add_comm]]
      simp
    rw [hrev hγ hsum h0 hD,
      hrev (α := γ) (β := α) (γ := β) (x := a w) (y := a u) (z := a v) hβ (by linarith)
        (by rw [← h0]; abel) (by rw [triangleDet_rotate, triangleDet_rotate]; exact hD),
      hrev (α := β) (β := γ) (γ := α) (x := a v) (y := a w) (z := a u) hα (by linarith)
        (by rw [← h0]; abel) (by rwa [triangleDet_rotate])] at h'
    rw [Real.sign_of_neg h]
    linarith
  · rw [Real.sign_of_pos h, one_mul]
    exact key hα hβ hγ hsum h0 h

variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {F : V → ℂ} {K : Set V}
  {u v w : V}

/-- The turning from any continuous logarithm. -/
theorem segTurn_eq {l : V → ℂ} (hK : segment ℝ v w ⊆ K) (hl : ContinuousOn l K)
    (he : ∀ x ∈ K, exp (l x) = F x) : segTurn F v w = (l w - l v).im := by
  have hm : ∀ t : unitInterval, AffineMap.lineMap v w (t : ℝ) ∈ K := fun t =>
    hK (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ t.2)
  rw [segTurn, logChange_eq (ℓ := fun t => l (AffineMap.lineMap v w (t : ℝ)))
    (hl.comp_continuous (by simp only [AffineMap.lineMap_apply_module]; fun_prop) hm)
    fun t => he _ (hm t)]
  simp

/-- Along the reversed segment the turning is opposite. -/
theorem segTurn_symm (hF : ContinuousOn F (segment ℝ v w)) (h0 : ∀ x ∈ segment ℝ v w, F x ≠ 0) :
    segTurn F w v = -segTurn F v w := by
  obtain ⟨l, hl, hle⟩ := exists_continuousOn_log_of_starConvex
    ((convex_segment v w).starConvex (left_mem_segment ℝ v w)) (left_mem_segment ℝ v w) hF h0
  rw [segTurn_eq subset_rfl hl hle, segTurn_eq (segment_symm ℝ v w ▸ subset_rfl) hl hle]
  simp

/-- **No turning round a triangle.** -/
theorem segTurn_triangle (hF : ContinuousOn F (convexHull ℝ {u, v, w}))
    (h0 : ∀ x ∈ convexHull ℝ {u, v, w}, F x ≠ 0) :
    segTurn F u v + segTurn F v w + segTurn F w u = 0 := by
  have hu : u ∈ convexHull ℝ ({u, v, w} : Set V) := subset_convexHull ℝ _ (by simp)
  obtain ⟨l, hl, hle⟩ := exists_continuousOn_log_of_starConvex
    ((convex_convexHull ℝ _).starConvex hu) hu hF h0
  have hs : ∀ {x y : V}, x ∈ ({u, v, w} : Set V) → y ∈ ({u, v, w} : Set V) →
      segTurn F x y = (l y - l x).im := fun hx hy =>
    segTurn_eq (segment_subset_convexHull hx hy) hl hle
  rw [hs (by simp) (by simp), hs (by simp) (by simp), hs (by simp) (by simp)]
  simp

/-- A real function without zeros does not turn. -/
theorem segTurn_eq_zero_of_im_eq_zero (hF : ContinuousOn F (segment ℝ v w))
    (h0 : ∀ x ∈ segment ℝ v w, F x ≠ 0) (him : ∀ x ∈ segment ℝ v w, (F x).im = 0) :
    segTurn F v w = 0 := by
  set c : ℂ := if 0 < (F v).re then 1 else -1
  have hre : ∀ x ∈ segment ℝ v w, (F x).re ≠ 0 := fun x hx e => h0 x hx (Complex.ext e (him x hx))
  have hc : 0 < c.re * (F v).re := by
    by_cases h : 0 < (F v).re
    · simp [c, h]
    · simp [c, h, lt_of_le_of_ne (not_lt.1 h) (hre v (left_mem_segment ℝ v w))]
  have hpos : ∀ x ∈ segment ℝ v w, 0 < c.re * (F x).re := fun x hx => by
    by_contra hle
    obtain ⟨y, hy, hy0⟩ := (convex_segment v w).isPreconnected.intermediate_value hx
      (left_mem_segment ℝ v w) (f := fun y => c.re * (F y).re)
      (continuousOn_const.mul (continuous_re.comp_continuousOn hF))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, hc.le⟩)
    rcases mul_eq_zero.1 hy0 with e | e
    · rw [e, zero_mul] at hc; exact lt_irrefl _ hc
    · exact hre y hy e
  have hcc : c * c = 1 := by by_cases h : 0 < (F v).re <;> simp [c, h]
  have hcne : c ≠ 0 := left_ne_zero_of_mul (hcc.trans_ne one_ne_zero)
  have hslit : ∀ x ∈ segment ℝ v w, c * F x ∈ slitPlane := fun x hx => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    simpa [mul_re, him x hx] using hpos x hx
  rw [segTurn_eq subset_rfl (l := fun x => log (c * F x) - log c) ?_ fun x hx => ?_]
  · have h1 := hpos w (right_mem_segment ℝ v w)
    have h2 := hpos v (left_mem_segment ℝ v w)
    have hci : c.im = 0 := by by_cases h : 0 < (F v).re <;> simp [c, h]
    have harg : ∀ x ∈ segment ℝ v w, arg (c * F x) = 0 := fun x hx =>
      arg_eq_zero_iff.2 ⟨by simpa [mul_re, him x hx] using (hpos x hx).le,
        by simp [mul_im, him x hx, hci]⟩
    simp [log_im, harg w (right_mem_segment ℝ v w), harg v (left_mem_segment ℝ v w)]
  · exact ((continuousOn_const.mul hF).clog hslit).sub continuousOn_const
  · rw [exp_sub, exp_log (slitPlane_ne_zero (hslit x hx)), exp_log hcne,
      mul_div_assoc, mul_comm, div_mul_cancel₀ _ hcne]

end Complex
