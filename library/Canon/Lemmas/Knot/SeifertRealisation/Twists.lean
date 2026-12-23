import Canon.Lemmas.Export.Knot.SurfaceSeifertLaws
import Canon.Lemmas.Knot.AlexanderOne.Chain.Linking
import Canon.Lemmas.Knot.HalfSolvable.LinkingMove
import Canon.Lemmas.Knot.SeifertRealisation.Algebra
import Canon.Lemmas.FurtherNotions.PretzelSurface.Basis
import Canon.Lemmas.FurtherNotions.PretzelSurface.Twist
import Canon.Lemmas.Surface.TypeCompact

/-!
# Twists around ellipses in one plane

A surface in `ℝ³` that misses an ellipse in a plane can be twisted around it.  Ellipses in one plane
may meet, but they can be moved apart to parallel planes, so that there are thin disjoint balls for
the twists.

## Main definitions

* `Knot.SeifertRealisation.ellipse`: the ellipses in the planes across the first axis.

## Main results

* `Knot.SeifertRealisation.exists_realises_add_sum`: the twists around ellipses in one plane.
* `Knot.SeifertRealisation.exists_isSeifertMatrix`: all Seifert matrices from one surface.
-/

open scoped Manifold ContDiff Topology unitInterval Matrix
open Knot.CrossingTwist FurtherNotions.PlanarSurface Set Filter

noncomputable section

namespace Knot.SeifertRealisation

/-- The ellipse with centre `(m, h)` and half axes `a` and `b` in the plane at `x` across the first
axis. -/
def ellipse (x m a h b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x, m + a * Real.cos t, h + b * Real.sin t]

/-- Coordinates around an ellipse: the first axis is scaled by `δ`. -/
def ellipseChart (δ x m a h b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x + δ * (p 0 - p 1), m + 4 / 9 * (a * (p 0 + p 1)), h + 4 / 9 * (b * p 2)]

variable {δ x m a h b : ℝ}

/-- The chart in axis coordinates. -/
theorem ellipseChart_axisPoint (s : ℝ) (w : ℂ) : ellipseChart δ x m a h b (axisPoint s w) =
    !₂[x + δ * s, m + 4 / 9 * (a * w.re), h + 4 / 9 * (b * w.im)] := by
  ext i
  fin_cases i <;> simp [ellipseChart, axisPoint] <;> ring_nf <;> simp

/-- The chart is an affine map. -/
theorem ellipseChart_eq : ellipseChart δ x m a h b = fun p => (Matrix.toLpLin 2 2
    !![δ, -δ, 0; 4 / 9 * a, 4 / 9 * a, 0; 0, 0, 4 / 9 * b]).toContinuousLinearMap p +
      !₂[x, m, h] := by
  funext p
  ext i
  fin_cases i <;> simp [ellipseChart, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The chart is smooth. -/
theorem contDiff_ellipseChart : ContDiff ℝ ∞ (ellipseChart δ x m a h b) := by
  rw [ellipseChart_eq]
  exact (ContinuousLinearMap.contDiff _).add contDiff_const

/-- The chart preserves the orientation. -/
theorem det_fderiv_ellipseChart_pos (hδ : 0 < δ) (hab : 0 < a * b)
    (p : EuclideanSpace ℝ (Fin 3)) : 0 < (fderiv ℝ (ellipseChart δ x m a h b) p).det := by
  rw [ellipseChart_eq, fderiv_add_const, ContinuousLinearMap.fderiv, ContinuousLinearMap.det]
  show 0 < LinearMap.det (Matrix.toLpLin 2 2 _)
  rw [LinearMap.det_toLpLin, Matrix.det_fin_three]
  simp
  nlinarith [mul_pos hδ hab]

/-- The chart is injective. -/
theorem ellipseChart_injective (hδ : 0 < δ) (hab : 0 < a * b) :
    Function.Injective (ellipseChart δ x m a h b) := fun p q he => by
  have ha := left_ne_zero_of_mul hab.ne'
  have hb := right_ne_zero_of_mul hab.ne'
  have h0 : x + δ * (p 0 - p 1) = x + δ * (q 0 - q 1) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
  have h1 : m + 4 / 9 * (a * (p 0 + p 1)) = m + 4 / 9 * (a * (q 0 + q 1)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he
  have h2 : h + 4 / 9 * (b * p 2) = h + 4 / 9 * (b * q 2) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
  have h0' := mul_left_cancel₀ hδ.ne' (add_left_cancel h0)
  have h1' := mul_left_cancel₀ ha (mul_left_cancel₀ (by norm_num) (add_left_cancel h1))
  have h2' := mul_left_cancel₀ hb (mul_left_cancel₀ (by norm_num) (add_left_cancel h2))
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · exact h2'

/-- The circle of the twist in the chart is the ellipse. -/
theorem ellipseChart_tubeMap (t : ℝ) :
    ellipseChart δ x m a h b (tubeMap (t, 0)) = ellipse x m a h b t := by
  rw [tubeMap, ellipseChart_axisPoint]
  ext i
  fin_cases i <;> simp [ellipse, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

/-- A far ellipse does not meet the support of the twist. -/
theorem ellipse_notMem_support {x' m' a' h' b' : ℝ} (hδ : 0 < δ) (hx : δ < |x' - x|) (t : ℝ) :
    ellipse x' m' a' h' b' t ∉ ellipseChart δ x m a h b '' supportSet := by
  rintro ⟨p, ⟨hp, -⟩, he⟩
  rw [← axisPoint_coords p, ellipseChart_axisPoint] at he
  have h0 : x + δ * axisCoord p = x' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
  have h1 : |axisCoord p| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  rw [← h0, add_sub_cancel_left, abs_mul, abs_of_pos hδ] at hx
  nlinarith

/-- The ellipse is smooth. -/
theorem contDiff_ellipse : ContDiff ℝ ∞ (ellipse x m a h b) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_sin)

/-- The ellipse is closed. -/
theorem periodic_ellipse : Function.Periodic (ellipse x m a h b) (2 * Real.pi) := fun t => by
  simp [ellipse]

/-- An ellipse can be moved a little without meeting a closed set that it misses. -/
theorem eventually_ellipse_notMem {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F)
    (h0 : ∀ t, ellipse 0 m a h b t ∉ F) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, |x| ≤ ε → ∀ t, ellipse x m a h b t ∉ F := by
  obtain ⟨ρ, hρ, hρF⟩ := (periodic_ellipse.compact_of_continuous (by positivity)
    contDiff_ellipse.continuous).exists_thickening_subset_open hF.isOpen_compl
      (range_subset_iff.2 h0 : range (ellipse 0 m a h b) ⊆ Fᶜ)
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε x hx t
  have hd : dist (ellipse x m a h b t) (ellipse 0 m a h b t) = |x| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp [ellipse, Real.sqrt_sq_eq_abs]
  exact hρF (Metric.mem_thickening_iff.2 ⟨_, mem_range_self t, hd.trans_lt (hx.trans_lt hε.2)⟩)

/-- The linking number of an ellipse with a curve does not change when it moves without meeting the
curve. -/
theorem curveLinkingNumber_ellipse_eq {α : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α)
    (hp : Function.Periodic α (2 * Real.pi))
    (hne : ∀ y, |y| ≤ |x| → ∀ s t, ellipse y m a h b s ≠ α t) :
    curveLinkingNumber (ellipse x m a h b) α = curveLinkingNumber (ellipse 0 m a h b) α := by
  have hα1 : ContDiff ℝ 1 α := hα.of_le ENat.LEInfty.out
  have he : ∀ y, ContDiff ℝ 1 (ellipse y m a h b) := fun y =>
    contDiff_ellipse.of_le ENat.LEInfty.out
  rw [HalfSolvable.curveLinkingNumber_symm (he x) hα1 (hne x le_rfl),
    HalfSolvable.curveLinkingNumber_symm (he 0) hα1 (hne 0 (by simp))]
  refine (HalfSolvable.curveLinkingNumber_eq_of_homotopy hα1 hp (he 0) (he x)
    ⟨fun q => !₂[q.1 * x, m + a * (q.2 : ℂ).re, h + b * (q.2 : ℂ).im], by fun_prop⟩
    (fun q => ?_) (fun t => ?_) fun t => ?_).symm
  · obtain ⟨u, z⟩ := q
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    rintro ⟨s, hs⟩
    refine hne (u * x) ?_ t s (Eq.trans ?_ hs.symm)
    · rw [abs_mul, abs_of_nonneg u.2.1]
      exact mul_le_of_le_one_left (abs_nonneg x) u.2.2
    · simp [ellipse, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [ellipse, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [ellipse, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Ellipses in parallel planes are not linked. -/
theorem curveLinkingNumber_ellipse_ellipse {x' m' a' h' b' : ℝ} (hx : x' ≠ x) :
    curveLinkingNumber (ellipse x m a h b) (ellipse x' m' a' h' b') = 0 :=
  AlexanderOne.Chain.curveLinkingNumber_eq_zero_of_convex
    ((convex_singleton x).linear_preimage
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap)
    contDiff_ellipse contDiff_ellipse periodic_ellipse periodic_ellipse (fun _ => rfl) fun _ => hx

variable {n g r : ℕ} {ι : Type*} {u : ι → Fin r → ℤ} {S : Matrix (Fin r) (Fin r) ℤ} {c d : ι → ℝ}

/-- **Twists around ellipses in one plane.**  The surface misses ellipses with the same centres and
half axes in parallel planes. -/
theorem exists_realises_add_sum [Fintype ι] (hd : ∀ k, 0 < d k) (hb : 0 < b) (t : ι → ℤ)
    (H : Realises n g (fun k => ellipse 0 (c k) (d k) h b) u S) :
    ∃ x : ι → ℝ, Realises n g (fun k => ellipse (x k) (c k) (d k) h b) u
      (S + ∑ k, t k • Matrix.vecMulVec (u k) (u k)) := by
  obtain ⟨L, F, ν, α, hF, hg, hα, hαp, hαF, hcF, hu, hS⟩ := H
  have hFc : IsClosed F := (isCompact_iff_compactSpace.2 hg.compactSpace).isClosed
  obtain ⟨ε, hε, hε0⟩ := ((eventually_all.2 fun k => eventually_ellipse_notMem hFc (hcF k)).and
    self_mem_nhdsWithin).exists
  -- different planes for the ellipses
  let e := Fintype.equivFin ι
  set N : ℝ := Fintype.card ι + 1 with hN
  have hN0 : 0 < N := by positivity
  have hε0' : 0 < ε := hε0
  let x : ι → ℝ := fun k => ε / N * (e k : ℕ)
  have hx : ∀ k, |x k| ≤ ε := fun k => by
    have h1 : ((e k : ℕ) : ℝ) ≤ N := by
      have : ((e k : ℕ) : ℝ) ≤ Fintype.card ι := by exact_mod_cast (e k).2.le
      linarith
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (div_mul_cancel₀ ε hN0.ne')
  have hδ : 0 < ε / N / 2 := by positivity
  have hxd : ∀ j k, j ≠ k → ε / N / 2 < |x j - x k| := fun j k hjk => by
    have h1 : (1 : ℝ) ≤ |((e j : ℕ) : ℝ) - (e k : ℕ)| := by
      have h2 : ((e j : ℕ) : ℤ) - (e k : ℕ) ≠ 0 := fun h =>
        hjk (e.injective (Fin.ext (by omega)))
      exact_mod_cast Int.one_le_abs h2
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < ε / N)]
    nlinarith
  -- thin charts
  have hφ : ∀ k, ContDiff ℝ ∞ (ellipseChart (ε / N / 2) (x k) (c k) (d k) h b) := fun k =>
    contDiff_ellipseChart
  have hinj : ∀ k, InjOn (ellipseChart (ε / N / 2) (x k) (c k) (d k) h b) Skein.standardBall :=
    fun k => (ellipseChart_injective hδ (mul_pos (hd k) hb)).injOn
  have hdet : ∀ k p, 0 < (fderiv ℝ (ellipseChart (ε / N / 2) (x k) (c k) (d k) h b) p).det :=
    fun k => det_fderiv_ellipseChart_pos hδ (mul_pos (hd k) hb)
  have hcore : coreCurve hφ hinj hdet = fun k => ellipse (x k) (c k) (d k) h b :=
    funext fun k => funext fun t => ellipseChart_tubeMap t
  refine ⟨x, ?_⟩
  rw [← hcore]
  refine Realises.add_sum hφ hinj hdet (fun j k hjk s => ?_) (fun j k hjk => ?_) t ?_
  · rw [hcore]
    exact ellipse_notMem_support hδ (hxd j k hjk) s
  · rw [hcore]
    refine curveLinkingNumber_ellipse_ellipse fun h => ?_
    have := hxd j k hjk
    rw [h, sub_self, abs_zero] at this
    exact lt_asymm hδ this
  · rw [hcore]
    refine ⟨L, F, ν, α, hF, hg, hα, hαp, hαF, fun k => hε k (x k) (hx k), fun k i => ?_, hS⟩
    rw [← hu]
    exact curveLinkingNumber_ellipse_eq (hα i) (hαp i) fun y hy s t h =>
      hε k y (hy.trans (hx k)) s (h ▸ hαF i t)

/-- The ellipse around the points `y i` and `y j` of the second axis, at the height `h`. -/
def gapEllipse (y : Fin n → ℝ) (h b : ℝ) (i j : Fin n) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  ellipse 0 ((y i + y j) / 2) ((y j - y i) / 2) h b

/-- The curves in a surface of a knot are a basis of its first homology, if their linking numbers
with closed curves off the surface are the differences of the points of an affine frame. -/
theorem exists_isSurfaceSeifertMatrix
    {c : {p : Fin (2 * g + 1) × Fin (2 * g + 1) // p.1 < p.2} → ℝ → EuclideanSpace ℝ (Fin 3)}
    {S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {E : Fin (2 * g + 1) → Fin (2 * g) → ℤ}
    (hc : ∀ p, ContDiff ℝ ∞ (c p)) (hcp : ∀ p, Function.Periodic (c p) (2 * Real.pi))
    (hE : IsUnit (Matrix.of fun k l : Fin (2 * g) => E k.succ l - E 0 l).det)
    (H : Realises 1 g c (fun p => E p.1.2 - E p.1.1) S) :
    ∃ K F ν, Export.IsSurfaceSeifertMatrix (n := 1) K F ν S := by
  obtain ⟨K, F, ν, α, hF, hg, hα, hαp, hαF, hcF, hu, hS⟩ := H
  refine ⟨K, F, ν, hF, onSurface_of_isUnit_det (m := 0) rfl hF hg hα hαp hαF
    (c := fun k => c ⟨(0, k.succ), Fin.succ_pos k⟩) (fun k => (hc _).of_le ENat.LEInfty.out)
    (fun k => hcp _) (fun k => hcF _) ?_ hS⟩
  simp only [hu]
  exact hE

/-- **All Seifert matrices from one surface.**  Let the closed curves `α l` in a surface of genus
`g` of a knot have linking numbers `E j l - E i l` with the ellipses around the points `y i` and
`y j`, which the surface misses, and let the points `E i` be an affine frame.  Then every matrix `V`
with unimodular skew part is a Seifert matrix of a knot: twist the surface around the ellipses. -/
theorem exists_isSeifertMatrix {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface K F ν) (hg : Surface.IsOfType F g 1 0)
    {α : Fin (2 * g) → ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ∀ i, ContDiff ℝ ∞ (α i))
    (hαp : ∀ i, Function.Periodic (α i) (2 * Real.pi)) (hαF : ∀ i t, α i t ∈ F)
    {S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (hS : IsSeifertMatrix.OfCurves ν α S)
    {y : Fin (2 * g + 1) → ℝ} (hy : StrictMono y) (hb : 0 < b)
    (hmiss : ∀ i j, i < j → ∀ t, gapEllipse y h b i j t ∉ F)
    {E : Fin (2 * g + 1) → Fin (2 * g) → ℤ}
    (hE : ∀ i j, i < j → ∀ l, curveLinkingNumber (gapEllipse y h b i j) (α l) = E j l - E i l)
    (hunit : IsUnit (Matrix.of fun k l : Fin (2 * g) => E k.succ l - E 0 l).det)
    {V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (hV : IsUnit (V - Vᵀ).det) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsSeifertMatrix K' V := by
  have H : Realises 1 g (fun p : {p : Fin (2 * g + 1) × Fin (2 * g + 1) // p.1 < p.2} =>
      ellipse 0 ((y p.1.1 + y p.1.2) / 2) ((y p.1.2 - y p.1.1) / 2) h b)
      (fun p => E p.1.2 - E p.1.1) S :=
    ⟨K, F, ν, α, hF, hg, hα, hαp, hαF, fun p => hmiss _ _ p.2, fun p => hE _ _ p.2, hS⟩
  obtain ⟨K₀, F₀, ν₀, h₀⟩ := exists_isSurfaceSeifertMatrix (fun _ => contDiff_ellipse)
    (fun _ => periodic_ellipse) hunit H
  obtain ⟨P, M, hP, hM, rfl⟩ := Matrix.exists_eq_transpose_mul_add_mul
    (h₀.det_sub_transpose.symm ▸ isUnit_one) hV
  obtain ⟨t, rfl⟩ := Matrix.exists_eq_sum_vecMulVec_sub hunit hM
  obtain ⟨x, H'⟩ := exists_realises_add_sum (fun p => half_pos (sub_pos.2 (hy p.2))) hb t H
  obtain ⟨K', F', ν', h'⟩ := exists_isSurfaceSeifertMatrix (fun _ => contDiff_ellipse)
    (fun _ => periodic_ellipse) hunit H'
  exact ⟨K', F', ν', h'.congr hP⟩

end Knot.SeifertRealisation
