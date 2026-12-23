/-
The parity of the circle tube about a curve through two joined handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ChartParity
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SlideDetour
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ThreeArcs
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnFrames
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The parity of a curve through two joined handles

Two annular charts of a surface with a tube in a four-manifold are joined at a point.  A curve which
runs along a parallel of the core of the first chart, and through this point, differs from the core
by a closed curve which runs once along the core of the second chart.  The frames turn once along
it, so the parities of the circle tubes add up.

## Main results

* `HandleCalculus.Gompf.apply_chartFrame`: the value of a closed curve of frames in a chart.
* `HandleCalculus.Gompf.tubeParity_annulusTube_slide`: the sum of the parities.
-/

open Set Function Filter Topology Module Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {M : ClosedFour}
  {t : S × EuclideanSpace ℝ (Fin 2) → M.carrier} {P Q A : Circle × ℝ → S} {r : ℝ}
  {w : singularHomology 1 ↥(framesOn M.orientation (range t)) →+ ZMod 2}

/-! ### Closed curves of frames in a chart -/

section Chart

variable (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
  (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)

/-- The frames at a point of a chart, turned once, have the value one. -/
theorem apply_chartFrame_turn (hw : IsTurnOdd w) (p : ↥(chartSet o P)) :
    w (closedCurveClass ((chartFrame ht hto P).comp
      ((ContinuousMap.const Circle p).prodMk (.id Circle)))) = 1 := by
  obtain ⟨γ, hγ, h⟩ := exists_homotopic_isPlaneTurn finrank_circleModel
    (o := modelOrientation) (S := tubeSet o P) (modelFrame (corePoint p)) (corePoint_mem p.2)
    (i := Fin.cast finrank_circleModel.symm 2) (j := Fin.cast finrank_circleModel.symm 3)
    (by simp [Fin.ext_iff]) ((chartTurn o P).comp
      ((ContinuousMap.const Circle p).prodMk (.id Circle))) fun z => rfl
  let f := pushOn (o := modelOrientation) (o' := M.orientation) (T := range t) (annulusTube t P)
    isOpen_tubeSet (contMDiffOn_annulusTube ht hto)
    (fun _ hp => (annulusTube_positive ht hto hp).2) fun _ _ => mem_range_self _
  rw [← hw (f.comp γ) (isPlaneTurn_pushOn _ _ _ _ hγ)]
  exact congrArg w (closedCurveClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp h))

/-- An odd number is one modulo two. -/
private theorem intCast_of_odd {n : ℤ} (h : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := h
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast
  rw [h2, zero_mul, zero_add]

/-- The value of a closed curve in a chart which runs along the core an odd number of times, with
frames in one direction. -/
theorem apply_chartFrame_const (hP : ∀ θ, (θ, 0) ∈ chartSet o P) (p : C(Circle, ↥(chartSet o P)))
    {a : C(Circle, Circle)} (ha : Odd (Circle.degree a)) (hpa : ∀ z, (p z).1.1 = a z)
    (hp : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, (a z, s * (p z).1.2) ∈ chartSet o P) (c : Circle) :
    w (closedCurveClass ((chartFrame ht hto P).comp (p.prodMk (.const _ c)))) =
      w (closedCurveClass ((chartFrame ht hto P).comp ((coreCurve hP).prodMk (.const _ 1)))) := by
  obtain ⟨b, rfl⟩ := Circle.exp_surjective c
  have h1 := apply_comp_circle w ((chartFrame ht hto P).comp ((coreCurve hP).prodMk (.const _ 1))) a
  rw [intCast_of_odd ha, one_mul, ContinuousMap.comp_assoc] at h1
  rw [← h1]
  have h2 : (p.prodMk (.const _ (Circle.exp b))).Homotopic
      (((coreCurve hP).prodMk (.const _ 1)).comp a) := by
    refine ⟨⟨⟨fun x => (⟨(a x.2, (1 - x.1) * (p x.2).1.2), hp x.2 _ ⟨sub_nonneg.2 x.1.2.2,
      sub_le_self _ x.1.2.1⟩⟩, Circle.exp ((1 - x.1) * b)), ?_⟩, fun z => ?_, fun z => ?_⟩⟩
    · refine Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) ?_
      · exact a.continuous.comp continuous_snd
      · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.comp (continuous_subtype_val.comp (p.continuous.comp continuous_snd)))
      · exact Circle.exp.continuous.comp ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const)
    · refine Prod.ext (Subtype.ext (Prod.ext (hpa z).symm ?_)) ?_
      · show (1 - ((0 : unitInterval) : ℝ)) * (p z).1.2 = (p z).1.2
        simp
      · show Circle.exp ((1 - ((0 : unitInterval) : ℝ)) * b) = Circle.exp b
        simp
    · refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
      · show (1 - ((1 : unitInterval) : ℝ)) * (p z).1.2 = 0
        simp
      · show Circle.exp ((1 - ((1 : unitInterval) : ℝ)) * b) = 1
        simp
  exact congrArg w (closedCurveClass_eq_of_homotopic
    ((ContinuousMap.Homotopic.refl (chartFrame ht hto P)).comp h2))

/-- **The value of a closed curve in a chart** which runs along the core an odd number of times,
with frames which turn an odd number of times. -/
theorem apply_chartFrame (hw : IsTurnOdd w) (hP : ∀ θ, (θ, 0) ∈ chartSet o P)
    (p : C(Circle, ↥(chartSet o P))) {a τ : C(Circle, Circle)} (ha : Odd (Circle.degree a))
    (hτ : Odd (Circle.degree τ)) (hpa : ∀ z, (p z).1.1 = a z)
    (hp : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, (a z, s * (p z).1.2) ∈ chartSet o P) :
    w (closedCurveClass ((chartFrame ht hto P).comp (p.prodMk τ))) =
      w (closedCurveClass
        ((chartFrame ht hto P).comp ((coreCurve hP).prodMk (.const _ 1)))) + 1 := by
  rw [closedCurveClass_comp_prodMk, map_add, apply_chartFrame_const ht hto hP p ha hpa hp]
  congr 1
  have h1 := apply_comp_circle w ((chartFrame ht hto P).comp
    ((ContinuousMap.const Circle (p 1)).prodMk (.id Circle))) τ
  rw [intCast_of_odd hτ, one_mul, apply_chartFrame_turn ht hto hw, ContinuousMap.comp_assoc] at h1
  exact h1

/-- The frames along a parallel of the core of a chart, in another chart. -/
private theorem isMixable_parallel {b y c : ℝ} {α β : ℝ → ℝ} {z : Circle} (hc : 0 < c)
    (hα : HasDerivAt α (c * (z : ℂ).re) 0) (hβ : HasDerivAt β (c * (z : ℂ).im) 0)
    {p : ↥(chartSet o P)} {p' : ↥(chartSet o Q)} (hp : p.1 = (Circle.exp b, y))
    (hp' : p'.1 = (Circle.exp (α 0), β 0))
    (h : ∀ᶠ s in 𝓝 0, P (Circle.exp (b + s), y) = Q (Circle.exp (α s), β s)) :
    IsMixable (chartFrame ht hto P (p, 1)).1.1 (chartFrame ht hto Q (p', z)).1.1 :=
  isMixable_chartFrame ht hto one_pos hc (α := fun s => b + s) (β := fun _ => y) (z := 1)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add b) (by simpa using hasDerivAt_const (0 : ℝ) y)
    hα hβ (by simpa using hp) hp' h

end Chart

/-! ### The way through the second chart -/

/-- The coordinate of a circle at the other end. -/
private theorem exp_pi_add {x : ℝ} (hx : x ≠ 0) :
    Circle.exp (π + 2 * Real.arctan x) = Circle.exp (-2 * Real.arctan x⁻¹) := by
  rcases hx.lt_or_gt with h | h
  · rw [Real.arctan_inv_of_neg h]
    congr 1
    ring
  · rw [Real.arctan_inv_of_pos h, show π + 2 * Real.arctan x =
      -2 * (π / 2 - Real.arctan x) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- A chart near the core and a transversal. -/
private theorem exists_thin_wedge (hQ : ∀ θ, (θ, 0) ∈ chartSet o Q)
    (hQ1 : ∀ y ∈ Icc (-π) 0, (1, y) ∈ chartSet o Q) : ∃ η > 0, ∀ x, ∀ y ∈ Icc (-π) 0,
      |x| < η ∨ -η < y → (Circle.exp x, y) ∈ chartSet o Q := by
  have hO : IsOpen {p : ℝ × ℝ | (Circle.exp p.1, p.2) ∈ chartSet o Q} :=
    isOpen_chartSet.preimage (by fun_prop)
  obtain ⟨U, V, hU, -, hU0, hV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_Icc (a := -π) (b := 0)) hO (by
      rintro ⟨x, y⟩ ⟨rfl, hy⟩
      simpa using hQ1 y hy)
  obtain ⟨U', V', -, hV', hU'0, hV'0, hUV'⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℝ))) (isOpen_chartSet (o := o) (P := Q)) (by
      rintro ⟨θ, y⟩ ⟨-, rfl⟩
      exact hQ θ)
  obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.1 hU 0 (hU0 rfl)
  obtain ⟨η', hη', h2⟩ := Metric.isOpen_iff.1 hV' 0 (hV'0 rfl)
  refine ⟨min η η', lt_min hη hη', fun x y hy h => ?_⟩
  rcases h with h | h
  · exact hUV (show ((x, y) : ℝ × ℝ) ∈ U ×ˢ V from
      ⟨h1 (by simpa using h.trans_le (min_le_left _ _)), hV hy⟩)
  · refine hUV' ⟨hU'0 trivial, h2 ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonpos hy.2]
    linarith [min_le_right η η']

/-- The detour lies in the second chart. -/
private theorem detour_mem {η ρ : ℝ} (hρ : 0 < ρ) (hρη : 2 * Real.arctan (2 * ρ) < η)
    (hη : ∀ x, ∀ y ∈ Icc (-π) 0, |x| < η ∨ -η < y → (Circle.exp x, y) ∈ chartSet o Q)
    {z θ : Circle} (h1 : (z : ℂ).re ≤ 0 → θ = Circle.exp (-2 * Real.arctan (ρ * (z : ℂ).im)))
    (h2 : 0 ≤ (z : ℂ).re → θ = Circle.exp (π + 2 * Real.arctan ((z : ℂ).im / ρ))) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (θ, s * (-π + 2 * Real.arctan (max (z : ℂ).re 0 / ρ))) ∈ chartSet o Q := by
  have hy : s * (-π + 2 * Real.arctan (max (z : ℂ).re 0 / ρ)) ∈ Icc (-π) 0 := by
    have h3 := Real.arctan_lt_pi_div_two (max (z : ℂ).re 0 / ρ)
    have h4 : 0 ≤ Real.arctan (max (z : ℂ).re 0 / ρ) := Real.arctan_nonneg.2 (by positivity)
    constructor
    · nlinarith [hs.1, hs.2, Real.pi_pos]
    · exact mul_nonpos_of_nonneg_of_nonpos hs.1 (by linarith)
  have hsmall : ∀ x : ℝ, |x| ≤ 2 * ρ → |-2 * Real.arctan x| < η := fun x hx => by
    have h3 := Real.arctan_mono (abs_le.1 hx).2
    have h4 := Real.arctan_mono (abs_le.1 hx).1
    rw [Real.arctan_neg] at h4
    rw [abs_lt]
    constructor <;> linarith
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe z
    rwa [Complex.normSq_apply, ← sq, ← sq] at h
  rcases le_total (z : ℂ).re 0 with h | h
  · rw [h1 h]
    refine hη _ _ hy (.inl (hsmall _ ?_))
    rw [abs_mul, abs_of_pos hρ]
    nlinarith [abs_le_one_iff_mul_self_le_one.2 (show (z : ℂ).im * (z : ℂ).im ≤ 1 by nlinarith)]
  · rw [h2 h]
    rcases le_total (1 / 2) (z : ℂ).re with h3 | h3
    · refine hη _ _ hy (.inr ?_)
      have h4 : 0 < (z : ℂ).re / ρ := by positivity
      have h5 := Real.arctan_inv_of_pos h4
      have h6 : ((z : ℂ).re / ρ)⁻¹ ≤ 2 * ρ := by
        rw [inv_div, div_le_iff₀ (by linarith)]
        nlinarith
      have h7 := Real.arctan_mono h6
      rw [max_eq_left h]
      have h8 : 0 ≤ Real.arctan ((z : ℂ).re / ρ)⁻¹ := Real.arctan_nonneg.2 (by positivity)
      nlinarith [hs.1, hs.2]
    · have h4 : 1 / 2 ≤ |(z : ℂ).im| := by
        rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact sq_le_sq.1 (by nlinarith)
      have h5 : (z : ℂ).im ≠ 0 := fun h5 => by
        rw [h5, abs_zero] at h4
        norm_num at h4
      rw [exp_pi_add (div_ne_zero h5 hρ.ne')]
      refine hη _ _ hy (.inl (hsmall _ ?_))
      rw [inv_div, abs_div, abs_of_pos hρ, div_le_iff₀ (by linarith)]
      nlinarith

/-- The velocity of the inverted line in the coordinates of the second chart. -/
private theorem hasDerivAt_inversion {ρ x y : ℝ} (hρ : 0 < ρ) (h : y ^ 2 + x ^ 2 = 1) :
    HasDerivAt (fun s => π + 2 * Real.arctan ((ρ * x + s) / ((ρ * x + s) ^ 2 + (ρ * y) ^ 2)))
      (2 * (y ^ 2 - x ^ 2) / (ρ ^ 2 + x ^ 2)) 0 ∧
    HasDerivAt (fun s => -π - 2 * Real.arctan (-(ρ * y) / ((ρ * x + s) ^ 2 + (ρ * y) ^ 2)))
      (-4 * y * x / (ρ ^ 2 + y ^ 2)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ρ * x + s) 1 0 := (hasDerivAt_id _).const_add _
  have h2 : HasDerivAt (fun s : ℝ => (ρ * x + s) ^ 2 + (ρ * y) ^ 2) (2 * (ρ * x)) 0 := by
    simpa using (h1.pow 2).add_const ((ρ * y) ^ 2)
  have h3 : (ρ * x + 0) ^ 2 + (ρ * y) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * h
  have h4 : (ρ * x + 0) ^ 2 + (ρ * y) ^ 2 ≠ 0 := by rw [h3]; positivity
  have h5 : ρ ^ 2 + x ^ 2 ≠ 0 := by positivity
  have h6 : ρ ^ 2 + y ^ 2 ≠ 0 := by positivity
  constructor
  · refine (((h1.div h2 h4).arctan.const_mul 2).const_add π).congr_deriv ?_
    rw [Pi.div_apply, h3, add_zero]
    field_simp
    linear_combination -h
  · refine ((((hasDerivAt_const (0 : ℝ) (-(ρ * y))).div h2 h4).arctan.const_mul 2).const_sub
      (-π)).congr_deriv ?_
    rw [Pi.div_apply, h3]
    field_simp
    ring

/-! ### The curve below the parallel -/

/-- The angle of a point of the circle from the point at the angle `r`. -/
private def angleFrom (r : ℝ) : C(Circle, ℝ) :=
  ⟨fun θ => Real.arccos ((θ * Circle.exp (-r) : Circle) : ℂ).re, Real.continuous_arccos.comp
    (Complex.continuous_re.comp (continuous_subtype_val.comp (by fun_prop)))⟩

private theorem angleFrom_exp {r s : ℝ} (hs : |s| ≤ π) :
    angleFrom r (Circle.exp (r + s)) = |s| := by
  show Real.arccos ((Circle.exp (r + s) * Circle.exp (-r) : Circle) : ℂ).re = |s|
  rw [← Circle.exp_add, show r + s + -r = s by ring, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, Real.arccos_cos (abs_nonneg s) hs]

private theorem angleFrom_self {r : ℝ} : angleFrom r (Circle.exp r) = 0 := by
  simpa using angleFrom_exp (r := r) (s := 0) (by simpa using Real.pi_pos.le)

private theorem le_angleFrom {r ρ s : ℝ} (hρ : 0 < ρ) (hs : s ∈ Icc ρ (2 * π - ρ)) :
    ρ ≤ angleFrom r (Circle.exp (r + s)) := by
  rcases le_total s π with h | h
  · rw [angleFrom_exp (by rwa [abs_of_pos (hρ.trans_le hs.1)]), abs_of_pos (hρ.trans_le hs.1)]
    exact hs.1
  · have h1 : |s - 2 * π| = 2 * π - s := by rw [abs_of_nonpos (by linarith [hs.2]), neg_sub]
    rw [← Circle.exp_sub_two_pi, add_sub_assoc, angleFrom_exp (by linarith), h1]
    linarith [hs.2]

/-- The other curve of the detour: it leaves the curve at the angle `ρ` and passes the point at the
distance `ρ`. -/
private def detourHeight (r ρ : ℝ) : C(Circle, ℝ) :=
  ⟨fun θ => √(ρ ^ 2 - angleFrom r θ ^ 2), by fun_prop⟩

private theorem detourHeight_le {r ρ : ℝ} (hρ : 0 ≤ ρ) (θ : Circle) : detourHeight r ρ θ ≤ ρ := by
  show √(ρ ^ 2 - angleFrom r θ ^ 2) ≤ ρ
  exact Real.sqrt_le_iff.2 ⟨hρ, by nlinarith [sq_nonneg (angleFrom r θ)]⟩

/-- The parallel of the core with a detour lies in the first chart. -/
private theorem lower_mem
    (hP : ∀ θ, ∀ x ∈ Icc 0 r, (θ, x) ≠ (Circle.exp r, r) → (θ, x) ∈ chartSet o P) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (θ : Circle) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (θ, s * (r - detourHeight r ρ θ)) ∈ chartSet o P := by
  have h1 := detourHeight_le (r := r) hρ.le θ
  have h2 : 0 ≤ detourHeight r ρ θ := Real.sqrt_nonneg _
  refine hP θ _ ⟨mul_nonneg hs.1 (by linarith), by nlinarith [hs.1, hs.2]⟩ fun h => ?_
  obtain ⟨rfl, h3⟩ := Prod.ext_iff.1 h
  have h4 : detourHeight r ρ (Circle.exp r) = ρ := by
    show √(ρ ^ 2 - angleFrom r (Circle.exp r) ^ 2) = ρ
    rw [angleFrom_self, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hρ.le]
  simp only [h4] at h3
  nlinarith [hs.1, hs.2]

/-! ### The difference of the curves -/

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The joined curve near the point where the charts are joined. -/
private theorem joined_eq {δ : ℝ} (hδ : δ ≤ π)
    (hPQ : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ‖v‖ < δ → P (Circle.exp (r + v 0), r + v 1) =
      Q (Circle.exp (π + 2 * Real.arctan (v 0 / ‖v‖ ^ 2)), -π - 2 * Real.arctan (v 1 / ‖v‖ ^ 2)))
    (hA0 : A (Circle.exp r, 0) = Q (1, -π)) (hA1 : ∀ θ ≠ Circle.exp r, A (θ, 0) = P (θ, r)) {x : ℝ}
    (hx : |x| < δ) : A (Circle.exp (r + x), 0) = Q (Circle.exp (-2 * Real.arctan x), -π) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simpa using hA0
  have h1 : Circle.exp (r + x) ≠ Circle.exp r := fun h => h0 <| by
    have h2 := angleFrom_exp (r := r) (hx.le.trans hδ)
    rw [h, angleFrom_self] at h2
    exact abs_eq_zero.1 h2.symm
  have hv : ‖(!₂[x, 0] : EuclideanSpace ℝ (Fin 2))‖ = |x| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have h2 := hPQ !₂[x, 0] (by rw [← norm_ne_zero_iff, hv]; exact abs_ne_zero.2 h0) (hv ▸ hx)
  rw [hv, sq_abs] at h2
  have h3 : x / x ^ 2 = x⁻¹ := by field_simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h3, zero_div, Real.arctan_zero, add_zero,
    mul_zero, sub_zero, exp_pi_add (inv_ne_zero h0), inv_inv] at h2
  rw [hA1 _ h1, h2]

section Joined

variable (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
  (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)

/-- The frames along the joined curve, changed into those of the first chart away from the point
where the charts are joined. -/
private theorem exists_changed {ρ : ℝ} (hρ : 0 < ρ) (hA : ∀ θ, (θ, 0) ∈ chartSet o A)
    (hP : ∀ θ ≠ Circle.exp r, (θ, r) ∈ chartSet o P)
    (hA1 : ∀ θ ≠ Circle.exp r, A (θ, 0) = P (θ, r)) :
    ∃ F : C(Circle, ↥(framesOn M.orientation (range t))),
      (∀ θ, IsMixable (chartFrame ht hto A (coreCurve hA θ, 1)).1.1 (F θ).1.1) ∧
      ∀ θ, ρ ≤ angleFrom r θ → ∀ p : ↥(chartSet o P), p.1 = (θ, r) →
        F θ = chartFrame ht hto P (p, 1) := by
  let G : C(↥({Circle.exp r}ᶜ : Set Circle), ↥(framesOn M.orientation (range t))) :=
    (chartFrame ht hto P).comp
      ⟨fun θ => (⟨(θ.1, r), hP θ.1 θ.2⟩, 1), (Continuous.subtype_mk (by fun_prop) _).prodMk
        continuous_const⟩
  let χ : C(Circle, ℝ) := ⟨fun θ => max 0 (min 1 (2 * angleFrom r θ / ρ - 1)), by fun_prop⟩
  let F₀ := (chartFrame ht hto A).comp ((coreCurve hA).prodMk (.const _ 1))
  have hG : ∀ θ : ↥({Circle.exp r}ᶜ : Set Circle), IsMixable (F₀ θ).1.1 (G θ).1.1 := by
    rintro ⟨θ, hθ⟩
    obtain ⟨b, rfl⟩ := Circle.exp_surjective θ
    refine isMixable_parallel ht hto one_pos (b := b) (y := 0) (α := fun s => b + s)
      (β := fun _ => r) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add b)
      (by simpa using hasDerivAt_const (0 : ℝ) r) rfl (by simp) ?_
    filter_upwards [(isOpen_compl_singleton.preimage (by fun_prop : Continuous fun s : ℝ =>
      Circle.exp (b + s))).mem_nhds (by simpa using hθ)] with s hs using hA1 _ hs
  have hχ : ∀ θ ∉ ({Circle.exp r}ᶜ : Set Circle), χ =ᶠ[𝓝 θ] 0 := fun θ hθ => by
    obtain rfl : θ = Circle.exp r := not_not.1 hθ
    filter_upwards [(isOpen_Iio.preimage (angleFrom r).continuous).mem_nhds
      (show angleFrom r (Circle.exp r) < ρ / 2 by rw [angleFrom_self]; positivity)] with θ hθ
    have h1 : 2 * angleFrom r θ / ρ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hρ]
      linarith [show angleFrom r θ < ρ / 2 from hθ]
    exact max_eq_left ((min_le_right _ _).trans h1)
  obtain ⟨F, hF, hFG⟩ := exists_mixed isOpen_compl_singleton G hG
    (fun θ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) hχ
  refine ⟨F, hF, fun θ hθ p hp => ?_⟩
  have h0 : θ ≠ Circle.exp r := by
    rintro rfl
    rw [angleFrom_self] at hθ
    exact hθ.not_gt hρ
  refine (hFG ⟨θ, h0⟩ ?_).trans (congrArg (chartFrame ht hto P)
    (Prod.ext (Subtype.ext hp.symm) rfl))
  have h1 : 1 ≤ 2 * angleFrom r θ / ρ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hρ]
    linarith
  show max 0 (min 1 (2 * angleFrom r θ / ρ - 1)) = 1
  rw [min_eq_left h1, max_eq_right zero_le_one]

/-- The frames of the detour along the joined curve. -/
private theorem isMixable_joined {δ x : ℝ} (hA : ∀ θ, (θ, 0) ∈ chartSet o A)
    (h : ∀ y, |y| < δ → A (Circle.exp (r + y), 0) = Q (Circle.exp (-2 * Real.arctan y), -π))
    (hx : |x| < δ) {q : ↥(chartSet o Q)} (hq : q.1 = (Circle.exp (-2 * Real.arctan x), -π))
    {τ : Circle} (hτ : (τ : ℂ) = -1) :
    IsMixable (chartFrame ht hto A (coreCurve hA (Circle.exp (r + x)), 1)).1.1
      (chartFrame ht hto Q (q, τ)).1.1 := by
  refine isMixable_parallel ht hto (b := r + x) (y := 0) (c := 2 / (1 + x ^ 2))
    (α := fun s => -2 * Real.arctan (x + s)) (β := fun _ => -π) (by positivity) ?_ ?_ rfl ?_ ?_
  · refine (((hasDerivAt_id (0 : ℝ)).const_add x).arctan.const_mul (-2)).congr_deriv ?_
    rw [hτ, id, add_zero, Complex.neg_re, Complex.one_re]
    ring
  · refine (hasDerivAt_const (0 : ℝ) (-π)).congr_deriv ?_
    rw [hτ, Complex.neg_im, Complex.one_im, neg_zero, mul_zero]
  · rw [hq, add_zero]
  · have h1 : Continuous fun s => |x + s| := by fun_prop
    filter_upwards [(isOpen_Iio.preimage h1).mem_nhds
      (show |x + 0| < δ by rwa [add_zero])] with s hs
    rw [add_assoc]
    exact h _ hs

/-- The frames of the detour along the lower curve. -/
private theorem isMixable_lower {δ ρ : ℝ}
    (hPQ : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ‖v‖ < δ → P (Circle.exp (r + v 0), r + v 1) =
      Q (Circle.exp (π + 2 * Real.arctan (v 0 / ‖v‖ ^ 2)), -π - 2 * Real.arctan (v 1 / ‖v‖ ^ 2)))
    (hρ : 0 < ρ) (hρδ : ρ < δ) {x y c : ℝ} (h : y ^ 2 + x ^ 2 = 1) {p : ↥(chartSet o P)}
    {q : ↥(chartSet o Q)} (hp : p.1 = (Circle.exp (r + ρ * x), r - ρ * y))
    (hq : q.1 = (Circle.exp (π + 2 * Real.arctan (x / ρ)), -π + 2 * Real.arctan (y / ρ)))
    {τ : Circle} (hc : 0 < c) (h1 : c * (τ : ℂ).re = 2 * (y ^ 2 - x ^ 2) / (ρ ^ 2 + x ^ 2))
    (h2 : c * (τ : ℂ).im = -4 * y * x / (ρ ^ 2 + y ^ 2)) :
    IsMixable (chartFrame ht hto P (p, 1)).1.1 (chartFrame ht hto Q (q, τ)).1.1 := by
  obtain ⟨h3, h4⟩ := hasDerivAt_inversion hρ h
  rw [← h1] at h3
  rw [← h2] at h4
  have hv : ∀ s : ℝ, ‖(!₂[ρ * x + s, -(ρ * y)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (ρ * x + s) ^ 2 + (ρ * y) ^ 2 := fun s => by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have h0 : (ρ * x + 0) ^ 2 + (ρ * y) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * h
  refine isMixable_parallel ht hto hc h3 h4 hp ?_ ?_
  · rw [hq, h0]
    refine Prod.ext (congrArg (fun a => Circle.exp (π + 2 * Real.arctan a)) ?_) ?_
    · field_simp
      ring
    · show -π + 2 * Real.arctan (y / ρ) = -π - 2 * Real.arctan (-(ρ * y) / ρ ^ 2)
      rw [show -(ρ * y) / ρ ^ 2 = -(y / ρ) by field_simp, Real.arctan_neg]
      ring
  · have h5 : Continuous fun s : ℝ => ‖(!₂[ρ * x + s, -(ρ * y)] : EuclideanSpace ℝ (Fin 2))‖ :=
      continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        exacts [continuous_const.add continuous_id, continuous_const]))
    have h6 : ‖(!₂[ρ * x + 0, -(ρ * y)] : EuclideanSpace ℝ (Fin 2))‖ = ρ := by
      have h7 := hv 0
      rw [h0] at h7
      exact (pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).1 h7
    filter_upwards [(isOpen_Ioo.preimage h5).mem_nhds
      (show ‖(!₂[ρ * x + 0, -(ρ * y)] : EuclideanSpace ℝ (Fin 2))‖ ∈ Ioo 0 δ by
        rw [h6]; exact ⟨hρ, hρδ⟩)] with s hs
    have h7 := hPQ _ (norm_pos_iff.1 hs.1) hs.2
    rw [hv] at h7
    simpa only [add_assoc, sub_eq_add_neg, Matrix.cons_val_zero, Matrix.cons_val_one] using h7

/-- The radius of the detour. -/
private theorem exists_radius {δ η : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ρ > 0, ρ ≤ r ∧ ρ < δ ∧ 2 * Real.arctan (2 * ρ) < η := by
  have h1 : Continuous fun ρ : ℝ => 2 * Real.arctan (2 * ρ) := by fun_prop
  have h2 := h1.tendsto 0
  rw [mul_zero, Real.arctan_zero, mul_zero] at h2
  obtain ⟨ρ, h3, h4⟩ := ((eventually_mem_set.2
    (Ioo_mem_nhdsGT (lt_min hr hδ))).and
      ((h2.eventually_lt_const hη).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ρ, h3.1, (h3.2.trans_le (min_le_left _ _)).le, h3.2.trans_le (min_le_right _ _), h4⟩

/-- **The difference of the curves**: it runs along the joined curve and back below it. -/
private theorem exists_difference [PathConnectedSpace ↥(framesOn M.orientation (range t))]
    {ρ : ℝ} (hρ : 0 < ρ) (hρπ : ρ < π) (hρr : ρ ≤ r)
    (hP : ∀ θ, ∀ x ∈ Icc 0 r, (θ, x) ≠ (Circle.exp r, r) → (θ, x) ∈ chartSet o P)
    (hP0 : ∀ θ, (θ, 0) ∈ chartSet o P) (hA : ∀ θ, (θ, 0) ∈ chartSet o A)
    (hA1 : ∀ θ ≠ Circle.exp r, A (θ, 0) = P (θ, r)) :
    ∃ D : C(Circle, ↥(framesOn M.orientation (range t))),
      (∀ z : Circle, (z : ℂ).re ≤ 0 → IsMixable (chartFrame ht hto A
        (coreCurve hA (Circle.exp (r + ρ * (z : ℂ).im)), 1)).1.1 (D z).1.1) ∧
      (∀ z : Circle, 0 ≤ (z : ℂ).re → ∃ p : ↥(chartSet o P),
        p.1 = (Circle.exp (r + ρ * (z : ℂ).im), r - ρ * (z : ℂ).re) ∧
          D z = chartFrame ht hto P (p, 1)) ∧
      w (closedCurveClass ((chartFrame ht hto A).comp ((coreCurve hA).prodMk (.const _ 1)))) =
        w (closedCurveClass ((chartFrame ht hto P).comp ((coreCurve hP0).prodMk (.const _ 1)))) +
          w (closedCurveClass D) := by
  obtain ⟨F, hF, hF1⟩ := exists_changed ht hto hρ hA (fun θ hθ => hP θ r
    ⟨(hρ.trans_le hρr).le, le_rfl⟩ fun h => hθ (congrArg Prod.fst h)) hA1
  have hp : ∀ θ, (θ, r - detourHeight r ρ θ) ∈ chartSet o P := fun θ => by
    simpa only [one_mul] using lower_mem hP hρ hρr θ ⟨zero_le_one, le_rfl⟩
  let p : C(Circle, ↥(chartSet o P)) :=
    ⟨fun θ => ⟨_, hp θ⟩, Continuous.subtype_mk (by fun_prop) hp⟩
  have hFG : ∀ s ∈ Icc ρ (2 * π - ρ), F (Circle.exp (r + s)) =
      (chartFrame ht hto P).comp (p.prodMk (.const _ 1)) (Circle.exp (r + s)) := fun s hs => by
    have h1 := le_angleFrom (r := r) hρ hs
    refine hF1 _ h1 _ (Prod.ext rfl ?_)
    show r - √(ρ ^ 2 - angleFrom r (Circle.exp (r + s)) ^ 2) = r
    rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), sub_zero]
  obtain ⟨D, hD1, hD2, hD⟩ := exists_closedCurve_of_eq_off_arc w hρ hρπ hFG
  refine ⟨D, fun z h => hD1 z h ▸ hF _, fun z h => ⟨_, Prod.ext rfl ?_, hD2 z h⟩, ?_⟩
  · have h1 : |ρ * (z : ℂ).im| ≤ π := by
      rw [abs_mul, abs_of_pos hρ]
      exact (mul_le_of_le_one_right hρ.le ((Complex.abs_im_le_norm z).trans_eq
        (Circle.norm_coe z))).trans hρπ.le
    have h2 := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h2
    show r - √(ρ ^ 2 - angleFrom r (Circle.exp (r + ρ * (z : ℂ).im)) ^ 2) = r - ρ * (z : ℂ).re
    rw [angleFrom_exp h1, sq_abs, show ρ ^ 2 - (ρ * (z : ℂ).im) ^ 2 = (ρ * (z : ℂ).re) ^ 2 by
      linear_combination -ρ ^ 2 * h2, Real.sqrt_sq (by positivity)]
  · exact (congrArg w (closedCurveClass_eq_of_homotopic (homotopic_of_isMixable hF))).trans
      (hD.trans (congrArg (· + w (closedCurveClass D)) (apply_chartFrame_const ht hto hP0 p
        (a := .id Circle) (by rw [Circle.degree_id]; exact odd_one) (fun _ => rfl)
          (fun θ s hs => lower_mem hP hρ hρr θ hs) 1)))

/-- **The values of the three closed curves of frames.** -/
private theorem apply_slide [PathConnectedSpace ↥(framesOn M.orientation (range t))]
    (hw : IsTurnOdd w) (hr : 0 < r)
    (hP : ∀ θ, ∀ x ∈ Icc 0 r, (θ, x) ≠ (Circle.exp r, r) → (θ, x) ∈ chartSet o P)
    (hP0 : ∀ θ, (θ, 0) ∈ chartSet o P) (hQ : ∀ θ, (θ, 0) ∈ chartSet o Q)
    (hQ1 : ∀ y ∈ Icc (-π) 0, (1, y) ∈ chartSet o Q)
    (hPQ : ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), P (Circle.exp (r + v 0), r + v 1) =
      Q (Circle.exp (π + 2 * Real.arctan (v 0 / ‖v‖ ^ 2)), -π - 2 * Real.arctan (v 1 / ‖v‖ ^ 2)))
    (hA : ∀ θ, (θ, 0) ∈ chartSet o A) (hA0 : A (Circle.exp r, 0) = Q (1, -π))
    (hA1 : ∀ θ ≠ Circle.exp r, A (θ, 0) = P (θ, r)) :
    w (closedCurveClass ((chartFrame ht hto A).comp ((coreCurve hA).prodMk (.const _ 1)))) =
      w (closedCurveClass ((chartFrame ht hto P).comp ((coreCurve hP0).prodMk (.const _ 1)))) +
        (w (closedCurveClass ((chartFrame ht hto Q).comp ((coreCurve hQ).prodMk (.const _ 1)))) +
          1) := by
  obtain ⟨δ, hδ, hPQ⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hPQ)
  obtain ⟨η, hη, hQη⟩ := exists_thin_wedge hQ hQ1
  obtain ⟨ρ, hρ, hρr, hρδ, hρη⟩ := exists_radius hr (lt_min hδ Real.pi_pos) hη
  replace hPQ : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ‖v‖ < min δ π →
      P (Circle.exp (r + v 0), r + v 1) = Q (Circle.exp (π + 2 * Real.arctan (v 0 / ‖v‖ ^ 2)),
        -π - 2 * Real.arctan (v 1 / ‖v‖ ^ 2)) :=
    fun v h0 hv => hPQ (by simpa using hv.trans_le (min_le_left _ _)) h0
  obtain ⟨D, hD1, hD2, hD⟩ := exists_difference (w := w) ht hto hρ
    (hρδ.trans_le (min_le_right _ _)) hρr hP hP0 hA hA1
  obtain ⟨a, τ, ha, hτ, ha1, ha2⟩ := exists_detour hρ
  have hq : ∀ z : Circle, ∀ s ∈ Icc (0 : ℝ) 1,
      (a z, s * (-π + 2 * Real.arctan (max (z : ℂ).re 0 / ρ))) ∈ chartSet o Q := fun z s hs =>
    detour_mem hρ hρη hQη (fun h => (ha1 z h).1) (fun h => (ha2 z h).1) hs
  have hq1 : ∀ z : Circle, (a z, -π + 2 * Real.arctan (max (z : ℂ).re 0 / ρ)) ∈ chartSet o Q :=
    fun z => by simpa only [one_mul] using hq z 1 ⟨zero_le_one, le_rfl⟩
  let q : C(Circle, ↥(chartSet o Q)) :=
    ⟨fun z => ⟨_, hq1 z⟩, (a.continuous.prodMk (by fun_prop)).subtype_mk hq1⟩
  have hDQ : ∀ z, IsMixable (D z).1.1 (chartFrame ht hto Q (q z, τ z)).1.1 := fun z => by
    rcases le_total (z : ℂ).re 0 with h | h
    · refine (hD1 z h).symm.trans (isMixable_joined ht hto hA
        (fun y hy => joined_eq (min_le_right δ π) hPQ hA0 hA1 hy) ?_ (Prod.ext (ha1 z h).1 ?_)
        (ha1 z h).2)
      · rw [abs_mul, abs_of_pos hρ]
        exact (mul_le_of_le_one_right hρ.le ((Complex.abs_im_le_norm z).trans_eq
          (Circle.norm_coe z))).trans_lt hρδ
      · show -π + 2 * Real.arctan (max (z : ℂ).re 0 / ρ) = -π
        rw [max_eq_right h, zero_div, Real.arctan_zero, mul_zero, add_zero]
    · obtain ⟨h1, c, hc, h2, h3⟩ := ha2 z h
      obtain ⟨p, hp, hDp⟩ := hD2 z h
      have hz := Circle.normSq_coe z
      rw [Complex.normSq_apply, ← sq, ← sq] at hz
      rw [hDp]
      refine isMixable_lower ht hto hPQ hρ hρδ hz hp (Prod.ext h1 ?_) hc h2 h3
      show -π + 2 * Real.arctan (max (z : ℂ).re 0 / ρ) = -π + 2 * Real.arctan ((z : ℂ).re / ρ)
      rw [max_eq_left h]
  exact hD.trans (congrArg (w _ + ·) ((congrArg w (closedCurveClass_eq_of_homotopic
    (homotopic_of_isMixable (F' := (chartFrame ht hto Q).comp (q.prodMk τ)) hDQ))).trans
      (apply_chartFrame ht hto hw hQ q ha hτ (fun _ => rfl) hq)))

end Joined

/-- **The parity of a curve through two joined handles**: the parities of the circle tubes about the
cores of the two charts add up. -/
theorem tubeParity_annulusTube_slide [ConnectedSpace M.carrier] [ConnectedSpace S]
    (hM : ∀ x : M.carrier, ¬TurnBounds univ x)
    (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t) (hti : Injective t)
    (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)
    (hn : ∀ γ : C(Circle, M.carrier), (∀ θ, γ θ ∈ range fun p => t (p, 0)) → γ.Nullhomotopic)
    (hr : 0 < r)
    (hP : ∀ θ, ∀ x ∈ Icc 0 r, (θ, x) ≠ (Circle.exp r, r) → (θ, x) ∈ chartSet o P)
    (hPi : Injective fun θ => P (θ, 0)) (hQ : ∀ θ, (θ, 0) ∈ chartSet o Q)
    (hQ1 : ∀ y ∈ Icc (-π) 0, (1, y) ∈ chartSet o Q) (hQi : Injective fun θ => Q (θ, 0))
    (hPQ : ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), P (Circle.exp (r + v 0), r + v 1) =
      Q (Circle.exp (π + 2 * Real.arctan (v 0 / ‖v‖ ^ 2)), -π - 2 * Real.arctan (v 1 / ‖v‖ ^ 2)))
    (hA : ∀ θ, (θ, 0) ∈ chartSet o A) (hAi : Injective fun θ => A (θ, 0))
    (hA0 : A (Circle.exp r, 0) = Q (1, -π)) (hA1 : ∀ θ ≠ Circle.exp r, A (θ, 0) = P (θ, r)) :
    tubeParity (annulusTube t A) =
      tubeParity (annulusTube t P) + tubeParity (annulusTube t Q) := by
  obtain ⟨w, hw, hw0⟩ := exists_turnClass_range hM ht hti hn
  have hP0 : ∀ θ, (θ, 0) ∈ chartSet o P := fun θ => hP θ 0 ⟨le_rfl, hr.le⟩ fun h =>
    hr.ne (congrArg Prod.snd h)
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 2) S
  have : PathConnectedSpace ↥(range t) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_range ht.isLocalHomeomorph.continuous)
  have := pathConnectedSpace_framesOn finrank_euclideanSpace_fin
    (chartFrame ht hto P (coreCurve hP0 1, 1))
  rw [tubeParity_annulusTube_eq ht hto hti hn hw0 hA hAi,
    tubeParity_annulusTube_eq ht hto hti hn hw0 hP0 hPi,
    tubeParity_annulusTube_eq ht hto hti hn hw0 hQ hQi,
    apply_slide ht hto hw hr hP hP0 hQ hQ1 hPQ hA hA0 hA1]
  generalize w _ = a
  generalize w _ = b
  revert a b
  decide

end HandleCalculus.Gompf
