/-
Heights on the product of the pair of pants and the circle.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.GluedFoliation
import Canon.Lemmas.FurtherProofs.GraphManifold.TorusHeights

/-!
# Heights on the pair of pants times the circle

The pair of pants is cut open along two strips, one from the inner circle to the outer circle and
one from the inner circle to the hole.  Outside the strips the leaves are horizontal.  In the strips
the heights only depend on the direction from which the inner circle is seen, after a reflection
that brings the hole to the inner circle.  So they come from one function on the torus.

## Main definitions

* `GraphManifold.pantsHeights ε f`: the heights that come from the function `f`, where the fibres
  run upwards if `ε = 1` and downwards if `ε = -1`.
* `GraphManifold.IsPantsFamily`: the functions on the boundary tori that belong to them.

## Main results

* `GraphManifold.isFoliatedAt_pantsHeights`: the heights define a foliation.
* `GraphManifold.IsPantsFamily.isProductNear`: near the boundary tori it is a product.
-/

open Topology Set Real Manifold3

noncomputable section

namespace FurtherProofs.GraphManifold

/-! ### Folding the pair of pants -/

/-- The direction of a complex number. -/
def circleDir (z : ℂ) : Circle :=
  Circle.exp z.arg

theorem coe_circleDir {z : ℂ} (hz : z ≠ 0) : (circleDir z : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (by simpa using hz), mul_comm, circleDir, Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

theorem circleDir_mul {r : ℝ} (hr : 0 < r) (u : Circle) : circleDir (r * u) = u := by
  rw [circleDir, Complex.arg_real_mul _ hr, Circle.exp_arg]

theorem continuousAt_circleDir {z : ℂ} (hz : z ≠ 0) : ContinuousAt circleDir z := by
  refine (IsInducing.subtypeVal.continuousAt_iff (x := z)).2 ?_
  refine ContinuousAt.congr (f := fun z : ℂ => z / ‖z‖) ?_ ?_
  · exact continuousAt_id.div (by fun_prop) (by simpa using hz)
  · filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (coe_circleDir hw).symm

/-- The real part of a point with real part `x` after the reflection that brings the right half of
the pair of pants, about the hole, to the left half, about the inner circle. -/
def foldedRe (x : ℝ) : ℝ :=
  min x (3 / 4 - x)

/-- The plane is folded along the line in the middle between the centres `0` and `3 / 4` of the
inner circle and the hole. -/
def folded (p : ℂ) : ℂ :=
  ⟨foldedRe p.re, p.im⟩

theorem continuous_folded : Continuous folded := by
  have h : Continuous fun p : ℂ => (foldedRe p.re, p.im) := by
    unfold foldedRe
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

/-- Coordinates on the pair of pants times the circle: the direction of the folded point, the point
of the circle and the real part. -/
def foldedChart : OpenPartialHomeomorph ((Circle × Circle) × ℝ) (ℂ × Circle) where
  toFun x := (⟨x.2, foldedRe x.2 * ((x.1.1 : ℂ).im / (x.1.1 : ℂ).re)⟩, x.1.2)
  invFun q := ((circleDir (folded q.1), q.2), q.1.re)
  source := {x | 0 < (x.1.1 : ℂ).re * foldedRe x.2}
  target := {q | foldedRe q.1.re ≠ 0}
  map_source' x hx := right_ne_zero_of_mul (ne_of_gt hx)
  map_target' q hq := by
    have h0 : folded q.1 ≠ 0 := fun h => hq (congrArg Complex.re h)
    have h1 : (0 : ℝ) < ‖folded q.1‖ := norm_pos_iff.2 h0
    change 0 < (circleDir (folded q.1) : ℂ).re * foldedRe q.1.re
    rw [coe_circleDir h0, Complex.div_ofReal_re]
    rw [div_mul_eq_mul_div]
    exact div_pos (mul_self_pos.2 hq) h1
  left_inv' x hx := by
    have h1 : (x.1.1 : ℂ).re ≠ 0 := left_ne_zero_of_mul (ne_of_gt hx)
    have h2 : 0 < foldedRe x.2 / (x.1.1 : ℂ).re := by
      rw [← mul_div_mul_left _ _ h1]
      exact div_pos hx (mul_self_pos.2 h1)
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    convert circleDir_mul h2 x.1.1 using 2
    refine Complex.ext ?_ ?_
    · simp [folded, h1]
    · simp [folded]
      ring
  right_inv' q hq := by
    have h0 : folded q.1 ≠ 0 := fun h => hq (congrArg Complex.re h)
    have h1 : (‖folded q.1‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 h0
    refine Prod.ext (Complex.ext rfl ?_) rfl
    simp only [coe_circleDir h0, Complex.div_ofReal_re, Complex.div_ofReal_im]
    change foldedRe q.1.re * (q.1.im / _ / (foldedRe q.1.re / _)) = _
    rw [div_div_div_cancel_right₀ h1]
    exact mul_div_cancel₀ _ hq
  open_source := isOpen_lt continuous_const (by unfold foldedRe; fun_prop)
  open_target := isOpen_ne_fun (by unfold foldedRe; fun_prop) continuous_const
  continuousOn_toFun := by
    have h : ContinuousOn (fun x : (Circle × Circle) × ℝ =>
        ((x.2, foldedRe x.2 * ((x.1.1 : ℂ).im / (x.1.1 : ℂ).re)), x.1.2))
        {x | 0 < (x.1.1 : ℂ).re * foldedRe x.2} := by
      unfold foldedRe
      refine ContinuousOn.prodMk (.prodMk (by fun_prop) (.mul (by fun_prop) (.div (by fun_prop)
        (by fun_prop) fun x hx => left_ne_zero_of_mul (ne_of_gt hx)))) (by fun_prop)
    exact (Complex.equivRealProdCLM.symm.continuous.prodMap continuous_id).comp_continuousOn h
  continuousOn_invFun q hq := by
    have h0 : folded q.1 ≠ 0 := fun h => hq (congrArg Complex.re h)
    refine ContinuousAt.continuousWithinAt (.prodMk (.prodMk ?_ continuousAt_snd) (by fun_prop))
    exact ContinuousAt.comp (f := fun q : ℂ × Circle => folded q.1) (continuousAt_circleDir h0)
      (continuous_folded.comp continuous_fst).continuousAt

/-- The point `p` of the pair of pants lies outside the strips, where the leaves are horizontal. -/
def IsFlat (p : ℂ) : Prop :=
  3 / 4 < p.re ∨ |foldedRe p.re| < |p.im|

theorem continuous_foldedRe : Continuous foldedRe := by
  unfold foldedRe
  fun_prop

theorem isOpen_isFlat : IsOpen {p | IsFlat p} :=
  (isOpen_lt continuous_const Complex.continuous_re).union
    (isOpen_lt (continuous_foldedRe.comp Complex.continuous_re).abs Complex.continuous_im.abs)

open Classical in
/-- The heights on the pair of pants times the circle: outside the strips the angle of the fibre, up
to the sign `ε`, and in the strips the heights on the torus that come from the function `f`, at the
direction of the folded point. -/
def pantsHeights (ε : ℝ) (f : (Fin 2 → ℝ) → ℝ) (q q' : ℂ × Circle) : ℝ :=
  if IsFlat q.1 then ε * angleNear q.2 q'.2
  else torusHeights f (circleDir (folded q.1), q.2) (circleDir (folded q'.1), q'.2)

/-- Outside the strips there are charts. -/
theorem isFoliatedAt_pantsHeights_of_isFlat {ε : ℝ} (hε : ε ^ 2 = 1) (f : (Fin 2 → ℝ) → ℝ)
    {q : ℂ × Circle} (hq : IsFlat q.1) : IsFoliatedAt (pantsHeights ε f) q := by
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  have hloc : IsLocalHomeomorph fun t : ℝ => Circle.exp (2 * π * (ε * t)) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.comp ((Homeomorph.mulLeft₀ ε hε0).trans
      (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne')).isLocalHomeomorph
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Circle.exp (2 * π * (ε * t)) = q.2 :=
    ⟨ε⁻¹ * angleNear 1 q.2, by rw [mul_inv_cancel_left₀ hε0, exp_angleNear]⟩
  obtain ⟨e, he, he'⟩ := hloc t
  have hq2 : q.2 ∈ e.target := by
    have h := e.map_source he
    rw [← he'] at h
    exact ht ▸ h
  refine ⟨((OpenPartialHomeomorph.refl ℂ).prod e.symm).restrOpen {q | IsFlat q.1}
    (isOpen_isFlat.preimage continuous_fst), by simpa using ⟨hq2, hq⟩, fun y hy => ?_⟩
  obtain ⟨hy, hy'⟩ : y.2 ∈ e.target ∧ IsFlat y.1 := by simpa using hy
  obtain ⟨n, hn⟩ := exists_angleNear_exp (ε * e.symm y.2)
  have h1 : Filter.Tendsto (fun z : ℂ × Circle => ε * e.symm z.2) (𝓝 y) (𝓝 (ε * e.symm y.2)) :=
    ((e.continuousAt_symm hy).comp continuousAt_snd).const_mul ε
  have h2 : (fun z : ℂ × Circle => e.symm z.2 + ε * n) =ᶠ[𝓝 y] pantsHeights ε f y := by
    filter_upwards [h1.eventually hn, continuousAt_snd.eventually (e.open_target.mem_nhds hy)]
      with z hz hz'
    have h3 : ∀ w ∈ e.target, Circle.exp (2 * π * (ε * e.symm w)) = w := fun w hw => by
      rw [congrFun he', e.right_inv hw]
    rw [h3 _ hy, h3 _ hz'] at hz
    rw [pantsHeights, if_pos hy', hz]
    linear_combination (- e.symm z.2) * hε
  exact (SameOrder.of_strictMono (u := fun t => t + ε * n) (fun _ _ h => by simpa using h) y
    (fun z : ℂ × Circle => e.symm z.2)).symm.trans (.of_eventuallyEq h2)

variable {ρ : Lattice →* (ℝ ≃o ℝ)} {v : Fin 2 → ℤ} {f : (Fin 2 → ℝ) → ℝ} {ε : ℝ}

/-- The points of the strips. -/
theorem bounds_of_not_isFlat {p : ℂ} (h0 : p ≠ 0) (h1 : p ≠ 3 / 4) (h : ¬ IsFlat p) :
    p.re < 3 / 4 ∧ foldedRe p.re ≠ 0 ∧ |p.im| ≤ |foldedRe p.re| := by
  obtain ⟨h2, h3⟩ : p.re ≤ 3 / 4 ∧ |p.im| ≤ |foldedRe p.re| := by
    simpa [IsFlat, not_or] using h
  have hm : foldedRe p.re ≠ 0 := fun h => by
    rw [h, abs_zero, abs_nonpos_iff] at h3
    rcases min_choice p.re (3 / 4 - p.re) with h4 | h4
    · exact h0 (Complex.ext (h4.symm.trans h) h3)
    · refine h1 (Complex.ext ?_ ?_)
      · have := h4.symm.trans h
        norm_num
        linarith
      · simpa using h3
  exact ⟨lt_of_le_of_ne h2 fun h => hm (by norm_num [foldedRe, h]), hm, h3⟩

/-- **The heights define a foliation** if the function `f` only depends on the angle of the fibre
outside the strips. -/
theorem isFoliatedAt_pantsHeights (hε : ε ^ 2 = 1) (hf : IsTorusFunction ρ v f)
    (hflat : ∀ x : Circle × Circle, |(x.1 : ℂ).re| < |(x.1 : ℂ).im| →
      SameOrder x (torusHeights f x) fun y => ε * angleNear x.2 y.2)
    {q : ℂ × Circle} (h0 : q.1 ≠ 0) (h1 : q.1 ≠ 3 / 4) : IsFoliatedAt (pantsHeights ε f) q := by
  by_cases hq : IsFlat q.1
  · exact isFoliatedAt_pantsHeights_of_isFlat hε f hq
  obtain ⟨hq3, hm, -⟩ := bounds_of_not_isFlat h0 h1 hq
  have h2 := isFoliatedAt_collarHeights (F := fun p => f p.1) (p := foldedChart.symm q)
    (hf.continuous.comp continuous_fst) (.of_forall fun _ => hf)
  have h3 := h2.map foldedChart (foldedChart.map_target hm) (H' := pantsHeights ε f) ?_
  · rwa [foldedChart.right_inv hm] at h3
  have h4 : (foldedChart.symm q).2 < 3 / 4 := hq3
  filter_upwards [foldedChart.open_source.mem_nhds (foldedChart.map_target hm),
    continuousAt_snd.eventually (isOpen_Iio.mem_nhds h4)] with y hy hy'
  have h5 : ∀ z ∈ foldedChart.source,
      (circleDir (folded (foldedChart z).1), (foldedChart z).2) = z.1 :=
    fun z hz => congrArg Prod.fst (foldedChart.left_inv hz)
  by_cases hy2 : IsFlat (foldedChart y).1
  · have h6 : |(y.1.1 : ℂ).re| < |(y.1.1 : ℂ).im| := by
      have h7 := hy2.resolve_left (not_lt.2 (le_of_lt hy'))
      have h8 : 0 < |foldedRe y.2| := abs_pos.2 (right_ne_zero_of_mul (ne_of_gt hy))
      have h9 : 0 < |(y.1.1 : ℂ).re| := abs_pos.2 (left_ne_zero_of_mul (ne_of_gt hy))
      change |foldedRe y.2| < |foldedRe y.2 * ((y.1.1 : ℂ).im / (y.1.1 : ℂ).re)| at h7
      rw [abs_mul, abs_div, lt_mul_iff_one_lt_right h8, one_lt_div h9] at h7
      exact h7
    refine .trans (.of_eventuallyEq ?_) ((hflat _ h6).comp (q := Prod.fst) continuousAt_fst).symm
    exact .of_forall fun z => by simp only [Function.comp_apply, pantsHeights, if_pos hy2]; rfl
  · refine .of_eventuallyEq ?_
    filter_upwards [foldedChart.open_source.mem_nhds hy] with z hz
    simp only [Function.comp_apply, pantsHeights, if_neg hy2, h5 y hy, h5 z hz]
    rfl

/-! ### Distances and directions -/

theorem circle_re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  rw [← Circle.normSq_coe u, Complex.normSq_apply]
  ring

theorem foldedRe_of_le {x : ℝ} (h : x ≤ 3 / 8) : foldedRe x = x :=
  min_eq_left (by linarith)

theorem foldedRe_of_ge {x : ℝ} (h : 3 / 8 ≤ x) : foldedRe x = 3 / 4 - x :=
  min_eq_right (by linarith)

theorem circleDir_folded_of_le {r : ℝ} (hr : 0 < r) {u : Circle} (h : r * (u : ℂ).re ≤ 3 / 8) :
    circleDir (folded (r * u)) = u := by
  convert circleDir_mul hr u using 2
  refine Complex.ext ?_ (by simp [folded])
  simpa [folded] using foldedRe_of_le h

theorem mul_re_le {r : ℝ} (hr : r ≤ 3 / 8) (h0 : 0 ≤ r) (u : Circle) :
    r * (u : ℂ).re ≤ 3 / 8 := by
  have h1 := Complex.re_le_norm (u : ℂ)
  rw [Circle.norm_coe] at h1
  nlinarith

/-- The strips near the inner circle. -/
theorem isFlat_mul_iff {r : ℝ} (hr : 0 < r) {u : Circle} (h : r * (u : ℂ).re ≤ 3 / 8) :
    IsFlat (r * u) ↔ |(u : ℂ).re| < |(u : ℂ).im| := by
  rw [IsFlat, Complex.re_ofReal_mul, Complex.im_ofReal_mul, foldedRe_of_le h, abs_mul, abs_mul,
    mul_lt_mul_iff_right₀ (abs_pos.2 hr.ne'), or_iff_right (by linarith)]

/-- The strip near the outer circle. -/
theorem re_neg_of_not_isFlat {r : ℝ} (hr : 3 / 2 ≤ r) {u : Circle} (h : ¬ IsFlat (r * u)) :
    (u : ℂ).re < 0 := by
  by_contra h0
  have h0 : 0 ≤ r * (u : ℂ).re := mul_nonneg (by linarith) (not_lt.1 h0)
  rw [IsFlat, Complex.re_ofReal_mul, Complex.im_ofReal_mul, not_or, not_lt, not_lt] at h
  have h1 : |foldedRe (r * (u : ℂ).re)| ≤ 3 / 8 := by
    rw [abs_le]
    constructor
    · exact le_min (by linarith) (by linarith [h.1])
    · rcases le_total (r * (u : ℂ).re) (3 / 8) with h2 | h2
      · exact (min_le_left _ _).trans h2
      · exact (min_le_right _ _).trans (by linarith)
  have h2 := abs_le.1 (h.2.trans h1)
  have h3 := pow_le_pow_left₀ h0 h.1 2
  have h4 := sq_le_sq' h2.1 h2.2
  have h5 : r ^ 2 = (r * (u : ℂ).re) ^ 2 + (r * (u : ℂ).im) ^ 2 := by
    linear_combination -r ^ 2 * circle_re_sq_add_im_sq u
  nlinarith

/-- The reflection brings the circle of the hole to the inner circle. -/
theorem folded_hole (r : ℝ) (u : Circle) :
    folded (3 / 4 + r * (u⁻¹ : Circle)) = folded (r * (-u : Circle)) := by
  rw [Circle.coe_inv_eq_conj]
  refine Complex.ext ?_ ?_
  · have h : ((3 / 4 : ℂ)).re = 3 / 4 := by norm_num
    simp only [folded, foldedRe, Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re,
      Circle.coe_neg, Complex.neg_re, h]
    rw [min_comm]
    congr 1 <;> ring
  · simp [folded]

/-- The distances of a point from the centres of the holes. -/
theorem norm_sub_bounds (p : ℂ) : 3 / 4 ≤ ‖p‖ + ‖p - 3 / 4‖ ∧ ‖p‖ ≤ ‖p - 3 / 4‖ + 3 / 4 := by
  have h := norm_sub_le p (p - 3 / 4)
  have h' := norm_add_le (p - 3 / 4) (3 / 4)
  rw [sub_sub_cancel] at h
  rw [sub_add_cancel] at h'
  norm_num at h h'
  exact ⟨h, h'⟩

theorem norm_boundaryCircle_zero (u : Circle) : ‖(boundaryCircle 1 0 u : ℂ)‖ = 2 := by
  simp [boundaryCircle_zero, Circle.norm_coe]

theorem norm_boundaryCircle_one (u : Circle) : ‖(boundaryCircle 1 1 u : ℂ)‖ = 1 / 4 := by
  rw [boundaryCircle_one, norm_mul, Circle.norm_coe]
  norm_num

theorem norm_boundaryCircle_two (u : Circle) : ‖(boundaryCircle 1 2 u : ℂ) - 3 / 4‖ = 1 / 4 := by
  rw [boundaryCircle_two, add_sub_cancel_left, norm_mul, Circle.norm_coe]
  norm_num

/-! ### Round collars -/

/-- The round collar of a boundary circle of the pair of pants, times the circle. -/
theorem isOpenEmbedding_roundCollar {a : ℂ} {R s : ℝ} {κ : Circle ≃ₜ Circle} (hs : s ≠ 0)
    (h0 : ∀ r ∈ Icc (0 : ℝ) 1, 0 < R + s * r)
    (hmem : ∀ u, ∀ r ∈ Icc (0 : ℝ) 1, a + ((R + s * r : ℝ) : ℂ) * κ u ∈ holedAnnulus 1)
    (hpos : ∀ p ∈ holedAnnulus 1, 0 ≤ (‖p - a‖ - R) / s) :
    IsOpenEmbedding fun x : (Circle × Circle) × CollarHeight =>
      ((⟨a + ((R + s * x.2 : ℝ) : ℂ) * κ x.1.1, hmem _ _ ⟨x.2.2.1, x.2.2.2.le⟩⟩ :
        holedAnnulus 1), x.1.2) := by
  let c : (Circle × Circle) × Icc (0 : ℝ) 1 → holedAnnulus 1 × Circle := fun x =>
    (⟨a + ((R + s * x.2 : ℝ) : ℂ) * κ x.1.1, hmem _ _ x.2.2⟩, x.1.2)
  have hc : IsClosedEmbedding c := by
    refine Continuous.isClosedEmbedding (by fun_prop) fun x y h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := eq_of_mul_circle_eq (h0 _ x.2.2) (h0 _ y.2.2).le
      (add_left_cancel (congrArg Subtype.val h1))
    exact Prod.ext (Prod.ext (κ.injective h4) h2)
      (Subtype.ext (mul_left_cancel₀ hs (add_left_cancel h3)))
  let ι : CollarHeight → Icc (0 : ℝ) 1 := fun r => ⟨r, r.2.1, r.2.2.le⟩
  have hι : IsEmbedding ι := .of_comp (by fun_prop) continuous_subtype_val .subtypeVal
  refine ⟨hc.isEmbedding.comp (IsEmbedding.id.prodMap hι), ?_⟩
  have h1 : range (c ∘ Prod.map id ι) = {x | (‖(x.1 : ℂ) - a‖ - R) / s < 1} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have h2 : ‖a + ((R + s * y.2 : ℝ) : ℂ) * κ y.1.1 - a‖ = R + s * y.2 := by
        rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (h0 _ (ι y.2).2).le]
      change (‖a + ((R + s * y.2 : ℝ) : ℂ) * κ y.1.1 - a‖ - R) / s < 1
      rw [h2, add_sub_cancel_left, mul_div_cancel_left₀ _ hs]
      exact y.2.2.2
    · intro hx
      obtain ⟨u, hu⟩ := exists_circle_mul ((x.1 : ℂ) - a)
      obtain ⟨v, rfl⟩ := κ.surjective u
      refine ⟨((v, x.2), ⟨_, hpos _ x.1.2, hx⟩), Prod.ext (Subtype.ext ?_) rfl⟩
      change a + ((R + s * ((‖(x.1 : ℂ) - a‖ - R) / s) : ℝ) : ℂ) * κ v = x.1
      rw [mul_div_cancel₀ _ hs, add_sub_cancel, ← hu, add_sub_cancel]
  exact h1 ▸ isOpen_lt (by fun_prop) continuous_const

/-- The heights near a boundary torus with the function `g`: outside the strips `g` has to increase
with the angle of the fibre, and in the strips it has to be `f`, up to the map `k` of the circle. -/
theorem sameOrder_pantsHeights {P : Circle × CollarHeight → ℂ} {k : Circle → Circle}
    {g : (Fin 2 → ℝ) → ℝ} {y : Circle × Circle} {r : CollarHeight}
    (h1 : IsFlat (P (y.1, r)) → SameOrder y (torusHeights g y) fun z => ε * angleNear y.2 z.2)
    (h2 : ¬ IsFlat (P (y.1, r)) → (∀ᶠ z in 𝓝 (y.1, r), circleDir (folded (P z)) = k z.1) ∧
      SameOrder y (torusHeights g y) (torusHeights f (k y.1, y.2) ∘ Prod.map k id)) :
    SameOrder (y, r) (pantsHeights ε f (P (y.1, r), y.2) ∘ fun z => (P (z.1.1, z.2), z.1.2))
      (torusHeights g y ∘ Prod.fst) := by
  by_cases h : IsFlat (P (y.1, r))
  · refine .trans (.of_eventuallyEq (.of_forall fun z => ?_)) ((h1 h).comp continuousAt_fst).symm
    simp only [Function.comp_apply, pantsHeights, if_pos h]
  · refine .trans (.of_eventuallyEq ?_) ((h2 h).2.comp continuousAt_fst).symm
    have h3 : ContinuousAt (fun z : (Circle × Circle) × CollarHeight => (z.1.1, z.2)) (y, r) := by
      fun_prop
    filter_upwards [h3.eventually (h2 h).1] with z hz
    simp only [Function.comp_apply, pantsHeights, if_neg h, hz, (h2 h).1.self_of_nhds]
    rfl

/-- The functions `g i` on the boundary tori of the pair of pants times the circle belong to the
foliation with the heights `pantsHeights ε f`.  Seen from the inner circle there is a strip in the
direction of the hole and one in the opposite direction; the outer circle and the hole have one
strip each, at the point `-1` of the circle. -/
structure IsPantsFamily (ε : ℝ) (f : (Fin 2 → ℝ) → ℝ) (g : Fin 3 → (Fin 2 → ℝ) → ℝ) : Prop where
  flat : ∀ x : Circle × Circle, |(x.1 : ℂ).re| < |(x.1 : ℂ).im| →
    SameOrder x (torusHeights f x) fun y => ε * angleNear x.2 y.2
  outer : ∀ x : Circle × Circle, (x.1 : ℂ).re < 0 →
    SameOrder x (torusHeights (g 0) x) (torusHeights f x)
  inner : ∀ x : Circle × Circle,
    SameOrder x (torusHeights (g 1) x) (torusHeights f (x.1⁻¹, x.2) ∘ Prod.map Inv.inv id)
  hole : ∀ x : Circle × Circle, (x.1 : ℂ).re < 0 →
    SameOrder x (torusHeights (g 2) x) (torusHeights f (-x.1, x.2) ∘ Prod.map Neg.neg id)
  flat_of_ne : ∀ i ≠ 1, ∀ x : Circle × Circle,
    0 ≤ (x.1 : ℂ).re ∨ |(x.1 : ℂ).re| < |(x.1 : ℂ).im| →
      SameOrder x (torusHeights (g i) x) fun y => ε * angleNear x.2 y.2

variable {g : Fin 3 → (Fin 2 → ℝ) → ℝ}

/-- The collar of the outer boundary torus. -/
theorem IsPantsFamily.isProductNear_zero (h : IsPantsFamily ε f g) :
    IsProductNear (fun x y : holedAnnulus 1 × Circle => pantsHeights ε f (x.1, x.2) (y.1, y.2))
      (pantsTorus 0) (torusHeights (g 0)) (⋃ k ∈ ({0} : Set (Fin 3))ᶜ, range (pantsTorus k)) := by
  have h0 : ∀ r ∈ Icc (0 : ℝ) 1, 3 / 2 ≤ 2 + -1 / 2 * r := fun r hr => by linarith [hr.2]
  have hc := isOpenEmbedding_roundCollar (a := 0) (R := 2) (s := -1 / 2) (κ := .refl Circle)
    (by norm_num) (fun r hr => by linarith [h0 r hr]) (fun u r hr => by
      rw [zero_add]
      exact mem_pants_of_one_le (by linarith [h0 r hr]) (by linarith [hr.1]) u) fun p hp => by
      have := (mem_pants.1 hp).2.1
      rw [sub_zero]
      exact div_nonneg_of_nonpos (by linarith) (by norm_num)
  refine ⟨_, hc, fun y => Prod.ext (Subtype.ext ?_) rfl, ?_, fun y r hr => ?_⟩
  · rw [pantsTorus, boundaryCircle_zero]
    simp [CollarHeight.zero]
  · rw [disjoint_iUnion₂_right]
    refine fun k hk => disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    have h1 := norm_pantsCircle_le hk z.1
    have h2 := h0 y.2 ⟨y.2.2.1, y.2.2.2.le⟩
    rw [show (boundaryCircle 1 k z.1 : ℂ) = _ from congrArg (fun x => (x.1 : ℂ)) hz] at h1
    simp only [zero_add, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one] at h1
    rw [Real.norm_of_nonneg (by linarith)] at h1
    linarith
  · have h1 : 3 / 2 ≤ 2 + -1 / 2 * (r : ℝ) := h0 r ⟨r.2.1, r.2.2.le⟩
    refine sameOrder_pantsHeights (P := fun z => 0 + ((2 + -1 / 2 * z.2 : ℝ) : ℂ) * z.1) (k := id)
      (fun h3 => h.flat_of_ne 0 (by decide) y ?_) fun h3 => ?_
    · rw [zero_add] at h3
      refine (le_or_gt 0 (y.1 : ℂ).re).imp id fun h4 => (isFlat_mul_iff (by linarith) ?_).1 h3
      nlinarith
    · rw [zero_add] at h3
      have h4 := re_neg_of_not_isFlat h1 h3
      refine ⟨?_, h.outer y h4⟩
      have h5 : ContinuousAt (fun z : Circle × CollarHeight => (z.1 : ℂ).re) (y.1, r) := by fun_prop
      filter_upwards [h5.eventually (isOpen_Iio.mem_nhds h4)] with z hz
      have h6 : 3 / 2 ≤ 2 + -1 / 2 * (z.2 : ℝ) := h0 _ ⟨z.2.2.1, z.2.2.2.le⟩
      rw [zero_add]
      exact circleDir_folded_of_le (by linarith) (by nlinarith [show (z.1 : ℂ).re < 0 from hz])

/-- The heights near the inner boundary torus. -/
theorem IsPantsFamily.sameOrder_one (h : IsPantsFamily ε f g) (y : Circle × Circle)
    (r : CollarHeight) :
    SameOrder (y, r) (pantsHeights ε f (0 + ((1 / 4 + 1 / 8 * r : ℝ) : ℂ) * (y.1⁻¹ : Circle), y.2) ∘
      fun z : (Circle × Circle) × CollarHeight =>
        (0 + ((1 / 4 + 1 / 8 * z.2 : ℝ) : ℂ) * (z.1.1⁻¹ : Circle), z.1.2))
      (torusHeights (g 1) y ∘ Prod.fst) := by
  have h2 : ∀ z : Circle × CollarHeight, (0 : ℝ) < 1 / 4 + 1 / 8 * z.2 := fun z => by
    linarith [z.2.2.1]
  have h1 : ∀ z : Circle × CollarHeight,
      (1 / 4 + 1 / 8 * z.2 : ℝ) * ((z.1⁻¹ : Circle) : ℂ).re ≤ 3 / 8 := fun z =>
    mul_re_le (by linarith [z.2.2.2]) (h2 z).le _
  refine sameOrder_pantsHeights (k := Inv.inv)
    (P := fun z => 0 + ((1 / 4 + 1 / 8 * z.2 : ℝ) : ℂ) * (z.1⁻¹ : Circle))
    (fun h3 => (h.inner y).trans ((h.flat (y.1⁻¹, y.2) ?_).comp (q := Prod.map Inv.inv id)
      (by fun_prop))) fun h3 => ⟨.of_forall fun z => ?_, h.inner y⟩
  · rw [zero_add] at h3
    exact (isFlat_mul_iff (h2 (y.1, r)) (h1 (y.1, r))).1 h3
  · rw [zero_add]
    exact circleDir_folded_of_le (h2 z) (h1 z)

/-- The collar of the inner boundary torus. -/
theorem IsPantsFamily.isProductNear_one (h : IsPantsFamily ε f g) :
    IsProductNear (fun x y : holedAnnulus 1 × Circle => pantsHeights ε f (x.1, x.2) (y.1, y.2))
      (pantsTorus 1) (torusHeights (g 1)) (⋃ k ∈ ({1} : Set (Fin 3))ᶜ, range (pantsTorus k)) := by
  have h0 : ∀ r ∈ Icc (0 : ℝ) 1, 1 / 4 ≤ 1 / 4 + 1 / 8 * r ∧ 1 / 4 + 1 / 8 * r ≤ 3 / 8 :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hn : ∀ (u : Circle), ∀ r ∈ Icc (0 : ℝ) 1,
      ‖0 + ((1 / 4 + 1 / 8 * r : ℝ) : ℂ) * u‖ = 1 / 4 + 1 / 8 * r := fun u r hr => by
    rw [zero_add, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h0 r hr])]
  have hc := isOpenEmbedding_roundCollar (a := 0) (R := 1 / 4) (s := 1 / 8) (κ := .inv Circle)
    (by norm_num) (fun r hr => by linarith [h0 r hr]) (fun u r hr => by
      have h1 := hn (Homeomorph.inv Circle u) r hr
      have h2 := norm_sub_bounds (0 + ((1 / 4 + 1 / 8 * r : ℝ) : ℂ) * Homeomorph.inv Circle u)
      have h3 := h0 r hr
      rw [h1] at h2
      exact mem_pants.2 ⟨by linarith, by linarith, by linarith⟩)
    fun p hp => by
      have := (mem_pants.1 hp).1
      rw [sub_zero]
      exact div_nonneg (by linarith) (by norm_num)
  refine ⟨_, hc, fun y => Prod.ext (Subtype.ext ?_) rfl, ?_, fun y r hr => ?_⟩
  · rw [pantsTorus, boundaryCircle_one]
    simp [CollarHeight.zero]
  · rw [disjoint_iUnion₂_right]
    refine fun k hk => disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    have hy : (y.2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨y.2.2.1, y.2.2.2.le⟩
    have h1 := hn (Homeomorph.inv Circle y.1.1) y.2 hy
    have h2 := h0 y.2 hy
    have h1 : ‖(boundaryCircle 1 k z.1 : ℂ)‖ = _ :=
      (congrArg (fun x : holedAnnulus 1 × Circle => ‖(x.1 : ℂ)‖) hz).trans h1
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · linarith [norm_boundaryCircle_zero z.1]
    · exact hk rfl
    · linarith [norm_boundaryCircle_two z.1, norm_sub_bounds (boundaryCircle 1 2 z.1)]
  · exact h.sameOrder_one y r

/-- The strip near the hole. -/
theorem isFlat_hole_iff {r : ℝ} (hr : 0 < r) (hr' : r ≤ 3 / 8) (u : Circle) :
    IsFlat (3 / 4 + r * (u⁻¹ : Circle)) ↔ 0 < (u : ℂ).re ∨ |(u : ℂ).re| < |(u : ℂ).im| := by
  have h1 : (3 / 4 + r * (u⁻¹ : Circle) : ℂ).re = 3 / 4 + r * (u : ℂ).re := by
    rw [Circle.coe_inv_eq_conj, Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re]
    norm_num
  have h2 := isFlat_mul_iff hr (mul_re_le hr' hr.le (-u))
  have h3 : ¬ 3 / 4 < ((r : ℂ) * (-u : Circle)).re := by
    rw [Complex.re_ofReal_mul]
    linarith [mul_re_le hr' hr.le (-u)]
  have h4 : ∀ p, IsFlat p ↔ 3 / 4 < p.re ∨ |(folded p).re| < |(folded p).im| := fun _ => .rfl
  rw [h4, folded_hole, h1]
  refine or_congr ?_ ((or_iff_right h3).symm.trans (h2.trans ?_))
  · rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left hr]
  · simp

/-- The collar of the boundary torus of the hole. -/
theorem IsPantsFamily.isProductNear_two (h : IsPantsFamily ε f g) :
    IsProductNear (fun x y : holedAnnulus 1 × Circle => pantsHeights ε f (x.1, x.2) (y.1, y.2))
      (pantsTorus 2) (torusHeights (g 2)) (⋃ k ∈ ({2} : Set (Fin 3))ᶜ, range (pantsTorus k)) := by
  have h0 : ∀ r ∈ Icc (0 : ℝ) 1, 1 / 4 ≤ 1 / 4 + 1 / 8 * r ∧ 1 / 4 + 1 / 8 * r ≤ 3 / 8 :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hn : ∀ (u : Circle), ∀ r ∈ Icc (0 : ℝ) 1,
      ‖3 / 4 + ((1 / 4 + 1 / 8 * r : ℝ) : ℂ) * u - 3 / 4‖ = 1 / 4 + 1 / 8 * r := fun u r hr => by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h0 r hr])]
  have hc := isOpenEmbedding_roundCollar (a := 3 / 4) (R := 1 / 4) (s := 1 / 8) (κ := .inv Circle)
    (by norm_num) (fun r hr => by linarith [h0 r hr]) (fun u r hr => by
      have h1 := hn (Homeomorph.inv Circle u) r hr
      have h2 := norm_sub_bounds (3 / 4 + ((1 / 4 + 1 / 8 * r : ℝ) : ℂ) * Homeomorph.inv Circle u)
      have h3 := h0 r hr
      rw [h1] at h2
      exact mem_pants.2 ⟨by linarith, by linarith, by linarith⟩)
    fun p hp => div_nonneg (by linarith [(mem_pants.1 hp).2.2]) (by norm_num)
  refine ⟨_, hc, fun y => Prod.ext (Subtype.ext ?_) rfl, ?_, fun y r hr => ?_⟩
  · rw [pantsTorus, boundaryCircle_two]
    simp [CollarHeight.zero]
  · rw [disjoint_iUnion₂_right]
    refine fun k hk => disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    have hy : (y.2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨y.2.2.1, y.2.2.2.le⟩
    have h1 := hn (Homeomorph.inv Circle y.1.1) y.2 hy
    have h2 := h0 y.2 hy
    have h1 : ‖(boundaryCircle 1 k z.1 : ℂ) - 3 / 4‖ = _ :=
      (congrArg (fun x : holedAnnulus 1 × Circle => ‖(x.1 : ℂ) - 3 / 4‖) hz).trans h1
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · linarith [norm_boundaryCircle_zero z.1, norm_sub_bounds (boundaryCircle 1 0 z.1)]
    · linarith [norm_boundaryCircle_one z.1, norm_sub_bounds (boundaryCircle 1 1 z.1)]
    · exact hk rfl
  · have h1 : ∀ z : Circle × CollarHeight, (0 : ℝ) < 1 / 4 + 1 / 8 * z.2 ∧
        1 / 4 + 1 / 8 * (z.2 : ℝ) ≤ 3 / 8 := fun z => by
      have := h0 _ ⟨z.2.2.1, z.2.2.2.le⟩
      exact ⟨by linarith, this.2⟩
    refine sameOrder_pantsHeights (k := Neg.neg)
      (P := fun z => 3 / 4 + ((1 / 4 + 1 / 8 * z.2 : ℝ) : ℂ) * (z.1⁻¹ : Circle))
      (fun h3 => h.flat_of_ne 2 (by decide) y ?_) fun h3 => ⟨.of_forall fun z => ?_, h.hole y ?_⟩
    · exact ((isFlat_hole_iff (h1 (y.1, r)).1 (h1 (y.1, r)).2 _).1 h3).imp le_of_lt id
    · rw [folded_hole]
      exact circleDir_folded_of_le (h1 z).1 (mul_re_le (h1 z).2 (h1 z).1.le _)
    · rw [isFlat_hole_iff (h1 (y.1, r)).1 (h1 (y.1, r)).2, not_or, not_lt, not_lt] at h3
      refine lt_of_le_of_ne h3.1 fun h4 => ?_
      have h5 := circle_re_sq_add_im_sq y.1
      rw [h4, abs_zero, abs_nonpos_iff] at h3
      rw [h4, h3.2] at h5
      norm_num at h5

/-- **Near the boundary tori the foliation is a product.** -/
theorem IsPantsFamily.isProductNear (h : IsPantsFamily ε f g) (i : Fin 3) :
    IsProductNear (fun x y : holedAnnulus 1 × Circle => pantsHeights ε f (x.1, x.2) (y.1, y.2))
      (pantsTorus i) (torusHeights (g i)) (⋃ k ∈ ({i} : Set (Fin 3))ᶜ, range (pantsTorus k)) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  exacts [h.isProductNear_zero, h.isProductNear_one, h.isProductNear_two]

end FurtherProofs.GraphManifold
