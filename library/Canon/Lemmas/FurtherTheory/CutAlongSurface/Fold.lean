/-
The thickened torus with one end folded.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# Folding one end of the thickened torus

The map `FurtherTheory.CutFold.fold` of the thickened torus `T² × [0, 1]` onto the solid torus
keeps one end and folds the other one, along two circles, onto an annulus in the interior.  The
points of the open annulus have two preimages, both in the boundary, and the map is one-to-one
over the rest of the solid torus; but it is not one-to-one near a fold point.  So the thickened
torus is not the solid torus cut along the open annulus, which is not a closed set.

## Main definitions and results

* `FurtherTheory.CutFold.fold`, `FurtherTheory.CutFold.slit`: the map and the open annulus.
* `FurtherTheory.CutFold.clauses_fold`: what it shares with a cutting map.
* `FurtherTheory.CutFold.not_injOn_fold`: it is not one-to-one near a fold point.
* `FurtherTheory.CutFold.not_isClosed_slit`: the open annulus is not closed.
-/

open Set Metric Topology TopManifold

noncomputable section

namespace FurtherTheory.CutFold

/-- The annulus `S¹ × [0, 1]` pressed onto the disc: the circle at height `t` goes to the ellipse
with semiaxes `(1 + t) / 2` and `t`. -/
def press (a : Circle) (t : unitInterval) : ℂ := ⟨(1 + t) / 2 * (a : ℂ).re, t * (a : ℂ).im⟩

/-- The coordinates of a point of the circle. -/
theorem re_sq_add_im_sq (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := congrArg (· ^ 2) a.norm_coe
  simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
  linarith

/-- The ellipses lie in the disc. -/
theorem press_mem (a : Circle) (t : unitInterval) : press a t ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨h0, h1⟩ := t.2
  have h := re_sq_add_im_sq a
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) one_pos.le, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [press]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (a : ℂ).re), mul_nonneg (sub_nonneg.2 h1)
    (sq_nonneg (a : ℂ).im), mul_nonneg h0 (sq_nonneg (a : ℂ).re), mul_nonneg h0
    (sq_nonneg (a : ℂ).im), mul_nonneg h0 (mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (a : ℂ).re)),
    mul_nonneg h0 (mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (a : ℂ).im))]

/-- The thickened torus is mapped onto the solid torus; one end is folded onto an annulus. -/
def fold (p : (Circle × Circle) × unitInterval) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨press p.1.1 p.2, press_mem _ _⟩, p.1.2)

/-- The open annulus in the solid torus. -/
def slit : Set (closedBall (0 : ℂ) 1 × Circle) := {q | (q.1 : ℂ).im = 0 ∧ |(q.1 : ℂ).re| < 1 / 2}

/-- The map is continuous. -/
theorem continuous_fold : Continuous fold := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
  have h : (fun p : (Circle × Circle) × unitInterval => press p.1.1 p.2) = fun p =>
      (((1 + (p.2 : ℝ)) / 2 * (p.1.1 : ℂ).re : ℝ) : ℂ) +
        ((p.2 * (p.1.1 : ℂ).im : ℝ) : ℂ) * Complex.I := by
    funext p
    exact (Complex.re_add_im (press p.1.1 p.2)).symm
  rw [h]
  fun_prop

/-- A point of the circle with given coordinates. -/
theorem exists_circle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ a : Circle, (a : ℂ).re = x ∧ (a : ℂ).im = y := by
  refine ⟨⟨⟨x, y⟩, mem_sphere_zero_iff_norm.2 ?_⟩, rfl, rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [one_pow]
  linarith

/-- The ellipses and the segment fill the disc. -/
theorem exists_press {w : ℂ} (hw : ‖w‖ ≤ 1) : ∃ a t, press a t = w := by
  have hw2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have h : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg w]
  by_cases hi : w.im = 0
  · rcases le_total |w.re| (1 / 2) with hr | hr
    · obtain ⟨hl, hr⟩ := abs_le.1 hr
      obtain ⟨a, ha, -⟩ := exists_circle (x := 2 * w.re) (y := √(1 - (2 * w.re) ^ 2))
        (by rw [Real.sq_sqrt (by nlinarith)]; ring)
      exact ⟨a, 0, Complex.ext (by simp [press, ha]) (by simp [press, hi])⟩
    · have h1 : |w.re| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg w.im])
      obtain ⟨a, ha, ha'⟩ := exists_circle (x := w.re / |w.re|) (y := 0) (by
        have h0 : |w.re| ≠ 0 := by linarith
        rw [div_pow, sq_abs, div_self (by simpa using h0)]
        ring)
      refine ⟨a, ⟨2 * |w.re| - 1, by linarith, by linarith⟩,
        Complex.ext ?_ (by simp [press, ha', hi])⟩
      have h0 : |w.re| ≠ 0 := by linarith
      simp only [press, ha]
      field_simp
      ring
  · let G : ℝ → ℝ := fun t => (2 * w.re * t) ^ 2 + (w.im * (1 + t)) ^ 2 - (t * (1 + t)) ^ 2
    obtain ⟨t, ⟨h0, h1⟩, ht⟩ : (0 : ℝ) ∈ G '' Icc 0 1 :=
      intermediate_value_Icc' zero_le_one (by fun_prop)
        ⟨by simp only [G]; nlinarith, by simp only [G]; nlinarith [sq_nonneg w.im]⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp [G, hi] at ht
    have ht1 : 1 + t ≠ 0 := by linarith
    obtain ⟨a, ha, ha'⟩ := exists_circle (x := 2 * w.re / (1 + t)) (y := w.im / t) (by
      simp only [G] at ht
      field_simp
      linarith)
    refine ⟨a, ⟨t, h0, h1⟩, Complex.ext ?_ ?_⟩
    · simp only [press, ha]
      field_simp
    · simp only [press, ha']
      field_simp

/-- The map is onto. -/
theorem surjective_fold : Function.Surjective fold := by
  rintro ⟨⟨w, hw⟩, b⟩
  obtain ⟨a, t, h⟩ := exists_press (mem_closedBall_zero_iff.1 hw)
  exact ⟨((a, b), t), Prod.ext (Subtype.ext h) rfl⟩

/-- A point goes to the open annulus exactly when it lies on the folded end and is no fold
point. -/
theorem fold_mem_slit_iff (p : (Circle × Circle) × unitInterval) :
    fold p ∈ slit ↔ p.2 = 0 ∧ |(p.1.1 : ℂ).re| < 1 := by
  obtain ⟨⟨a, b⟩, t⟩ := p
  have ha := re_sq_add_im_sq a
  obtain ⟨h0, h1⟩ := t.2
  show (t : ℝ) * (a : ℂ).im = 0 ∧ |(1 + (t : ℝ)) / 2 * (a : ℂ).re| < 1 / 2 ↔
    t = 0 ∧ |(a : ℂ).re| < 1
  constructor
  · rintro ⟨h, h'⟩
    rcases mul_eq_zero.1 h with h | h
    · obtain rfl : t = 0 := Subtype.ext h
      refine ⟨rfl, ?_⟩
      rw [abs_mul] at h'
      norm_num at h'
      linarith
    · exfalso
      have hr : |(a : ℂ).re| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) one_pos.le, sq_abs]
        nlinarith
      rw [abs_mul, hr, abs_of_nonneg (by linarith)] at h'
      linarith
  · rintro ⟨rfl, h⟩
    refine ⟨by simp, ?_⟩
    rw [abs_mul]
    norm_num
    linarith

/-- Points with the same image lie at the same height. -/
theorem height_eq {a a' : Circle} {t t' : unitInterval} (h : press a t = press a' t') :
    t ≤ t' := by
  by_contra! hlt
  have ha := re_sq_add_im_sq a
  have ha' := re_sq_add_im_sq a'
  have hlt : (t' : ℝ) < t := hlt
  have h0 := t'.2.1
  have hr : (1 + (t : ℝ)) * (a : ℂ).re = (1 + t') * (a' : ℂ).re := by
    have := congrArg Complex.re h
    simp only [press] at this
    linarith
  have hi : (t : ℝ) * (a : ℂ).im = t' * (a' : ℂ).im := congrArg Complex.im h
  have hr2 : (1 + (t : ℝ)) ^ 2 * (a : ℂ).re ^ 2 = (1 + (t' : ℝ)) ^ 2 * (a' : ℂ).re ^ 2 := by
    rw [← mul_pow, ← mul_pow, hr]
  have hi2 : (t : ℝ) ^ 2 * (a : ℂ).im ^ 2 = (t' : ℝ) ^ 2 * (a' : ℂ).im ^ 2 := by
    rw [← mul_pow, ← mul_pow, hi]
  have e : (t' : ℝ) ^ 2 * (((1 + (t : ℝ)) ^ 2 - (1 + (t' : ℝ)) ^ 2) * (a : ℂ).re ^ 2) +
      (1 + (t' : ℝ)) ^ 2 * (((t : ℝ) ^ 2 - (t' : ℝ) ^ 2) * (a : ℂ).im ^ 2) = 0 := by
    linear_combination (t' : ℝ) ^ 2 * hr2 + (1 + (t' : ℝ)) ^ 2 * hi2 +
      (t' : ℝ) ^ 2 * (1 + (t' : ℝ)) ^ 2 * (ha' - ha)
  have c1 : 0 < (1 + (t : ℝ)) ^ 2 - (1 + (t' : ℝ)) ^ 2 := by nlinarith
  have c2 : 0 < (t : ℝ) ^ 2 - (t' : ℝ) ^ 2 := by nlinarith
  have c3 : 0 < (1 + (t' : ℝ)) ^ 2 := by positivity
  have h1 := mul_nonneg (sq_nonneg (t' : ℝ)) (mul_nonneg c1.le (sq_nonneg (a : ℂ).re))
  have h2 := mul_nonneg c2.le (sq_nonneg (a : ℂ).im)
  have h3 : ((t : ℝ) ^ 2 - (t' : ℝ) ^ 2) * (a : ℂ).im ^ 2 = 0 := by
    by_contra h4
    have := mul_pos c3 (lt_of_le_of_ne h2 (Ne.symm h4))
    linarith
  have h4 : (a : ℂ).im ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_left c2.ne'
  have h5 : (a : ℂ).re ^ 2 = 1 := by linarith
  rw [h5, mul_one] at hr2
  nlinarith [mul_nonneg c3.le (sq_nonneg (a' : ℂ).im)]

/-- Off the open annulus the map is one-to-one. -/
theorem injOn_fold : InjOn fold (fold ⁻¹' slit)ᶜ := by
  rintro ⟨⟨a, b⟩, t⟩ hp ⟨⟨a', b'⟩, t'⟩ hp' h
  have h1 : press a t = press a' t' := congrArg (fun q => (q.1 : ℂ)) h
  obtain rfl : b = b' := congrArg Prod.snd h
  obtain rfl : t = t' := le_antisymm (height_eq h1) (height_eq h1.symm)
  have ha := re_sq_add_im_sq a
  have ha' := re_sq_add_im_sq a'
  have h0 := t.2.1
  have hr : (a : ℂ).re = (a' : ℂ).re := by
    have : (1 + (t : ℝ)) / 2 * (a : ℂ).re = (1 + t) / 2 * (a' : ℂ).re := congrArg Complex.re h1
    exact mul_left_cancel₀ (by positivity) this
  have hi : (a : ℂ).im = (a' : ℂ).im := by
    have h2 : (t : ℝ) * (a : ℂ).im = t * (a' : ℂ).im := congrArg Complex.im h1
    by_cases ht : t = 0
    · have hb : ∀ c : Circle, ¬ |(c : ℂ).re| < 1 → (c : ℂ).im = 0 := fun c hc => by
        have hc2 := re_sq_add_im_sq c
        have : 1 ≤ (c : ℂ).re ^ 2 := by
          rw [← sq_abs]
          nlinarith [not_lt.1 hc]
        nlinarith [sq_nonneg (c : ℂ).im]
      rw [hb a fun h => hp ((fold_mem_slit_iff _).2 ⟨ht, h⟩),
        hb a' fun h => hp' ((fold_mem_slit_iff _).2 ⟨ht, h⟩)]
    · exact mul_left_cancel₀ (fun h => ht (Subtype.ext h)) h2
  rw [show a = a' from Circle.ext (Complex.ext hr hi)]

/-- The points over the open annulus are boundary points. -/
theorem preimage_slit_subset_boundary :
    fold ⁻¹' slit ⊆ boundary 3 ((Circle × Circle) × unitInterval) := fun p hp => by
  rw [boundary_torus_prod_unitInterval]
  exact Or.inl ((fold_mem_slit_iff p).1 hp).1

/-- Each point of the open annulus has two preimages. -/
theorem ncard_preimage_fold : ∀ q ∈ slit, (fold ⁻¹' {q}).ncard = 2 := by
  rintro ⟨⟨w, hw⟩, b⟩ hq
  have hi : w.im = 0 := hq.1
  obtain ⟨hl, hr⟩ := abs_lt.1 (show |w.re| < 1 / 2 from hq.2)
  have hpos : 0 < 1 - (2 * w.re) ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hpos.le
  obtain ⟨a, ha, ha'⟩ := exists_circle (x := 2 * w.re) (y := √(1 - (2 * w.re) ^ 2))
    (by rw [hs]; ring)
  obtain ⟨c, hc, hc'⟩ := exists_circle (x := 2 * w.re) (y := -√(1 - (2 * w.re) ^ 2))
    (by rw [neg_sq, hs]; ring)
  have e : fold ⁻¹' {(⟨w, hw⟩, b)} = {((a, b), 0), ((c, b), 0)} := by
    ext ⟨⟨z, b'⟩, t⟩
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Prod.mk.injEq]
    constructor
    · intro h
      have h1 : press z t = w := congrArg (fun q => (q.1 : ℂ)) h
      obtain rfl : b' = b := congrArg Prod.snd h
      obtain ⟨ht, -⟩ := (fold_mem_slit_iff ((z, b'), t)).1 (h ▸ hq)
      obtain rfl : t = 0 := ht
      have hz : (z : ℂ).re = 2 * w.re := by
        rw [← h1]
        simp [press]
      have hz2 := re_sq_add_im_sq z
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (z : ℂ).im ^ 2 = √(1 - (2 * w.re) ^ 2) ^ 2 by
        rw [hs, ← hz]; linarith) with h3 | h3
      · exact Or.inl ⟨⟨Circle.ext (Complex.ext (hz.trans ha.symm) (h3.trans ha'.symm)), rfl⟩, rfl⟩
      · exact Or.inr ⟨⟨Circle.ext (Complex.ext (hz.trans hc.symm) (h3.trans hc'.symm)), rfl⟩, rfl⟩
    · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩)
      · exact Prod.ext (Subtype.ext (Complex.ext (by simp [fold, press, ha])
          (by simp [fold, press, hi]))) rfl
      · exact Prod.ext (Subtype.ext (Complex.ext (by simp [fold, press, hc])
          (by simp [fold, press, hi]))) rfl
  rw [e, ncard_pair]
  intro h
  have h1 : a = c := congrArg (fun q => q.1.1) h
  rw [h1, hc'] at ha'
  linarith [Real.sqrt_pos.2 hpos]

/-- The thickened torus, the map and the open annulus satisfy every clause of a cutting map but
the one that the map is one-to-one near every point. -/
theorem clauses_fold : CompactSpace ((Circle × Circle) × unitInterval) ∧
    IsTopologicalManifold 3 ((Circle × Circle) × unitInterval) ∧ Continuous fold ∧
    Function.Surjective fold ∧ InjOn fold (fold ⁻¹' slit)ᶜ ∧
    fold ⁻¹' slit ⊆ boundary 3 ((Circle × Circle) × unitInterval) ∧
    ∀ q ∈ slit, (fold ⁻¹' {q}).ncard = 2 :=
  ⟨inferInstance, isTopologicalManifold_torus.prod_one isTopologicalManifold_unitInterval,
    continuous_fold, surjective_fold, injOn_fold, preimage_slit_subset_boundary,
    ncard_preimage_fold⟩

/-- Near the fold point there are points of the folded end on both sides. -/
theorem eventually_sin_pos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < Real.sin θ :=
  Filter.mem_of_superset (Ioo_mem_nhdsGT Real.pi_pos) fun _ h => Real.sin_pos_of_mem_Ioo h

/-- The open annulus is not closed: the images of the fold points are missing. -/
theorem not_isClosed_slit : ¬ IsClosed slit := by
  intro h
  have hc : Continuous fun θ : ℝ => fold ((Circle.exp θ, 1), 0) :=
    continuous_fold.comp (by fun_prop)
  have h0 : fold ((Circle.exp 0, 1), 0) ∈ slit :=
    h.mem_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_sin_pos.mono fun θ hθ => (fold_mem_slit_iff _).2 ⟨rfl, by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← sq_lt_one_iff_abs_lt_one]
        nlinarith [Real.sin_sq_add_cos_sq θ]⟩)
  have := ((fold_mem_slit_iff _).1 h0).2
  simp at this

/-- The map is not one-to-one near a fold point. -/
theorem not_injOn_fold {U : Set ((Circle × Circle) × unitInterval)}
    (hU : U ∈ 𝓝 (((1 : Circle), (1 : Circle)), (0 : unitInterval))) : ¬ InjOn fold U := by
  intro h
  have hc : ∀ ε : ℝ, ∀ᶠ θ : ℝ in 𝓝[>] 0, ((Circle.exp (ε * θ), 1), 0) ∈ U := fun ε => by
    have hc : Continuous fun θ : ℝ =>
        (((Circle.exp (ε * θ), 1), 0) : (Circle × Circle) × unitInterval) := by fun_prop
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_mem (by simpa using hU)
  obtain ⟨θ, h1, h2, hs⟩ := ((hc 1).and ((hc (-1)).and eventually_sin_pos)).exists
  have hr : (Circle.exp (1 * θ) : ℂ).re = (Circle.exp (-1 * θ) : ℂ).re := by
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      one_mul, neg_one_mul, Real.cos_neg]
  have e := h h1 h2 (Prod.ext (Subtype.ext (Complex.ext
    (congrArg ((1 + ((0 : unitInterval) : ℝ)) / 2 * ·) hr) (by simp [fold, press]))) rfl)
  have e1 := congrArg (fun q => ((q.1.1 : Circle) : ℂ).im) e
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, one_mul, neg_one_mul, Real.sin_neg] at e1
  linarith

end FurtherTheory.CutFold
