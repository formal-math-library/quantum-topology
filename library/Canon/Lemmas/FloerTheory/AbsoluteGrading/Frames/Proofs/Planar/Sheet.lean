/-
The upper sheet of the standard surface opened into the plane.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Planar.Scales

/-!
# The upper sheet in the plane

The plane coordinates, opened radially round every hole and stretched at the outer circle, carry
the upper sheet of the standard surface, with all its circles, injectively and regularly onto a
disc with round holes.

## Main definitions

* `FloerTheory.AbsoluteGrading.Planar.upperMap g`: the map, defined on space.

## Main results

* `FloerTheory.AbsoluteGrading.Planar.upperMap_injOn`: it is injective on the upper sheet.
* `FloerTheory.AbsoluteGrading.Planar.norm_upperMap_le`: its image lies in a disc.
* `FloerTheory.AbsoluteGrading.Planar.eq_zero_of_fderiv_upperMap`: it is an immersion there.
-/

open Set Real Canon Canon.HandlebodyProfile Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerTheory.AbsoluteGrading.Planar

variable {g : ℕ} {p p' : EuclideanSpace ℝ (Fin 3)}

/-- The radius of the outer circle. -/
def outerRadius (g : ℕ) : ℝ := 3 * g + 2

/-- The centre of a hole. -/
def holeCentre (i : Fin g) : ℂ := 3 * ((i : ℂ) + 1)

/-- The plane coordinates with the holes opened. -/
def innerMap (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  planeCoord p +
    ∑ i, (holeScale (factor g (some i) p) (p 2) - 1) • (planeCoord p - holeCentre i)

/-- The opened map of the upper sheet. -/
def upperMap (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  rimScale (outerRadius g) (factor g none p) (p 2) • innerMap g p

/-- The outer radius is at least two. -/
theorem two_le_outerRadius (g : ℕ) : 2 ≤ outerRadius g :=
  le_add_of_nonneg_left (by positivity)

/-- The factor of a hole. -/
theorem factor_some (i : Fin g) (p : EuclideanSpace ℝ (Fin 3)) :
    factor g (some i) p = Complex.normSq (planeCoord p - holeCentre i) - 1 := by
  simp [factor, holeCentre, planeCoord_apply, Complex.normSq_apply]
  ring

/-- The factor of the outer circle. -/
theorem factor_none (p : EuclideanSpace ℝ (Fin 3)) :
    factor g none p = outerRadius g ^ 2 - Complex.normSq (planeCoord p) := by
  simp [factor, outerRadius, planeCoord_apply, Complex.normSq_apply]
  ring

/-- The distance from the centre of a hole. -/
theorem norm_planeCoord_sub (i : Fin g) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖planeCoord p - holeCentre i‖ = √(1 + factor g (some i) p) := by
  rw [factor_some, Complex.norm_def]
  congr 1
  ring

/-- The distance from the middle. -/
theorem norm_planeCoord (p : EuclideanSpace ℝ (Fin 3)) :
    ‖planeCoord p‖ = √(outerRadius g ^ 2 - factor g none p) := by
  rw [factor_none, Complex.norm_def]
  congr 1
  ring

/-- The factor of the outer circle is at most its squared radius. -/
theorem factor_none_le (p : EuclideanSpace ℝ (Fin 3)) :
    factor g none p ≤ outerRadius g ^ 2 := by
  rw [factor_none]
  linarith [Complex.normSq_nonneg (planeCoord p)]

/-- The centres lie on the axis, inside the outer circle. -/
theorem norm_holeCentre (i : Fin g) :
    ‖holeCentre i‖ = 3 * ((i : ℕ) + 1) ∧ 3 ≤ ‖holeCentre i‖ ∧ ‖holeCentre i‖ ≤ 3 * g := by
  have h : ‖holeCentre i‖ = 3 * ((i : ℕ) + 1) := by
    rw [holeCentre, show (3 : ℂ) * ((i : ℂ) + 1) = ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  exact ⟨h, by rw [h]; linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)], by rw [h]; linarith⟩

/-- Two centres are three apart. -/
theorem three_le_norm_holeCentre_sub {i j : Fin g} (h : i ≠ j) :
    3 ≤ ‖holeCentre i - holeCentre j‖ := by
  have hij : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
    Int.one_le_abs (sub_ne_zero.2 fun e => h (Fin.ext (by exact_mod_cast e)))
  rw [holeCentre, holeCentre,
    show (3 : ℂ) * ((i : ℂ) + 1) - 3 * ((j : ℂ) + 1) =
      ((3 * (((i : ℕ) : ℝ) - (j : ℕ)) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by exact_mod_cast hij
  linarith

/-- The square of the height near a circle. -/
theorem sq_height (h : rounded g p = 0) {k : Option (Fin g)} (hk : factor g k p < 1 / 2) :
    p 2 ^ 2 = edge - bump (1 - 2 * factor g k p) := by
  rw [rounded, profile_eq_of_factor_lt hk] at h
  linarith

/-- The factors are not negative on the surface. -/
theorem factor_nonneg_of_rounded (h : rounded g p = 0) (k : Option (Fin g)) :
    0 ≤ factor g k p :=
  factor_nonneg (show 0 ≤ profile g p by
    rw [rounded] at h
    linarith [sq_nonneg (p 2)]) k

/-- Near a hole the opening is radial. -/
theorem innerMap_of_hole {i : Fin g} (hi : factor g (some i) p < 1 / 2) :
    innerMap g p =
      holeCentre i + holeScale (factor g (some i) p) (p 2) • (planeCoord p - holeCentre i) := by
  rw [innerMap, Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h]
  · rw [sub_smul, one_smul]
    abel
  · rw [holeScale_of_half_le (half_le_factor hi fun e => hj (Option.some.inj e).symm), sub_self,
      zero_smul]

/-- Away from the holes the opening does nothing. -/
theorem innerMap_of_forall (h : ∀ i, 1 / 2 ≤ factor g (some i) p) :
    innerMap g p = planeCoord p := by
  rw [innerMap, Finset.sum_eq_zero fun i _ => by
    rw [holeScale_of_half_le (h i), sub_self, zero_smul], add_zero]

/-- In the outer collar the map is radial. -/
theorem upperMap_of_rim (h : factor g none p < 1 / 2) :
    upperMap g p = rimScale (outerRadius g) (factor g none p) (p 2) • planeCoord p := by
  rw [upperMap, innerMap_of_forall fun i => half_le_factor h (by simp)]

/-- Inside the outer collar the map is the opening. -/
theorem upperMap_of_half_le (h : 1 / 2 ≤ factor g none p) :
    upperMap g p = innerMap g p := by
  rcases (factor_none_le (g := g) p).eq_or_lt with e | e
  · have hq : planeCoord p = 0 := by
      rw [← norm_eq_zero, norm_planeCoord (g := g), e, sub_self, sqrt_zero]
    have hi : ∀ i, 1 / 2 ≤ factor g (some i) p := fun i => by
      have := (norm_holeCentre i).2.1
      rw [factor_some, hq, zero_sub, Complex.normSq_neg, Complex.normSq_eq_norm_sq]
      nlinarith
    rw [upperMap, innerMap_of_forall hi, hq, smul_zero]
  · rw [upperMap, rimScale_of_half_le h e, one_smul]

/-- Round a hole the opened radius. -/
theorem norm_innerMap_sub (h : rounded g p = 0) (hp : 0 ≤ p 2) {i : Fin g}
    (hi : factor g (some i) p < 1 / 2) :
    ‖innerMap g p - holeCentre i‖ = holeRadius (factor g (some i) p) (p 2) := by
  have hf := factor_nonneg_of_rounded h (some i)
  rw [innerMap_of_hole hi, add_sub_cancel_left, norm_smul, norm_planeCoord_sub, holeScale,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg (holeRadius_pos hf hp).le (sqrt_nonneg _)),
    div_mul_cancel₀ _ (sqrt_pos.2 (by linarith)).ne']

/-- An opened radius at a hole is between seven tenths and five quarters. -/
theorem holeRadius_bounds (h : rounded g p = 0) (hp : 0 ≤ p 2) {i : Fin g}
    (hi : factor g (some i) p < 1 / 2) :
    7 / 10 ≤ holeRadius (factor g (some i) p) (p 2) ∧
      holeRadius (factor g (some i) p) (p 2) ^ 2 < 3 / 2 := by
  have hf := factor_nonneg_of_rounded h (some i)
  have h1 := half_le_holeRadius_sq hf hp
  have h2 := collarHeight_nonneg (f := factor g (some i) p) (h := p 2)
    (by linarith [sqrt_edge_pos])
  refine ⟨?_, by rw [holeRadius, sq_sqrt (by linarith)]; linarith⟩
  rw [holeRadius, le_sqrt (by norm_num) (by linarith)]
  linarith

/-- Inside the outer collar the opened map stays inside the collar. -/
theorem sq_norm_innerMap_le (h : rounded g p = 0) (hp : 0 ≤ p 2)
    (hn : 1 / 2 ≤ factor g none p) : ‖innerMap g p‖ ^ 2 ≤ outerRadius g ^ 2 - 1 / 2 := by
  by_cases hj : ∃ j, factor g (some j) p < 1 / 2
  · obtain ⟨j, hj⟩ := hj
    obtain ⟨-, hhi⟩ := holeRadius_bounds h hp hj
    rw [← norm_innerMap_sub h hp hj] at hhi
    have h3 := (norm_holeCentre j).2.2
    have := norm_le_norm_add_norm_sub' (innerMap g p) (holeCentre j)
    have : ‖innerMap g p‖ ≤ 3 * g + 5 / 4 := by
      nlinarith [norm_nonneg (innerMap g p - holeCentre j)]
    rw [outerRadius]
    nlinarith [norm_nonneg (innerMap g p), Nat.cast_nonneg (α := ℝ) g]
  · push Not at hj
    rw [innerMap_of_forall hj, norm_planeCoord (g := g),
      sq_sqrt (sub_nonneg.2 (factor_none_le p))]
    linarith

/-- In the outer collar the opened radius. -/
theorem norm_upperMap_of_rim (h : factor g none p < 1 / 2) :
    ‖upperMap g p‖ = rimRadius (outerRadius g) (factor g none p) (p 2) := by
  have hR := two_le_outerRadius g
  have hlt : factor g none p < outerRadius g ^ 2 := by nlinarith
  rw [upperMap_of_rim h, norm_smul, norm_planeCoord (g := g), rimScale, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (rimRadius_pos (by linarith) hlt).le (sqrt_nonneg _)),
    div_mul_cancel₀ _ (sqrt_pos.2 (by linarith)).ne']

/-- In the outer collar the map is outside the rest. -/
theorem lt_sq_norm_upperMap (h : rounded g p = 0) (hp : 0 ≤ p 2)
    (hn : factor g none p < 1 / 2) : outerRadius g ^ 2 - 1 / 2 < ‖upperMap g p‖ ^ 2 := by
  have hR := two_le_outerRadius g
  have hf := factor_nonneg_of_rounded h none
  set f := factor g none p
  rw [norm_upperMap_of_rim hn]
  have hsR : √(outerRadius g ^ 2 - f) ≤ outerRadius g :=
    (sqrt_le_sqrt (by linarith)).trans (sqrt_sq (by linarith)).le
  obtain ⟨hb, -⟩ := rimBlend_mem f
  have hm : √(outerRadius g ^ 2 - f) ≤ rimRadius (outerRadius g) f (p 2) := by
    refine le_trans ?_ (le_mul_of_one_le_right (rimMix_pos (by linarith) (by nlinarith)).le
      (one_le_exp (collarHeight_nonneg (by linarith [sqrt_edge_pos]))))
    nlinarith
  calc outerRadius g ^ 2 - 1 / 2 < √(outerRadius g ^ 2 - f) ^ 2 := by
        rw [sq_sqrt (by nlinarith)]; linarith
    _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) hm 2

/-- Points of the upper sheet over one point of the plane coincide. -/
theorem eq_of_planeCoord_eq (h : rounded g p = 0) (h' : rounded g p' = 0) (hp : 0 ≤ p 2)
    (hp' : 0 ≤ p' 2) (e : planeCoord p = planeCoord p') : p = p' := by
  rw [planeCoord_apply, planeCoord_apply, Complex.ext_iff] at e
  have e2 : p 2 = p' 2 := by
    rw [rounded, profile_congr (q' := p') e.1 e.2] at h
    rw [rounded] at h'
    nlinarith
  ext k
  fin_cases k
  exacts [e.1, e.2, e2]

/-- A radial map with strictly monotone radius is injective at the points. -/
theorem planeCoord_eq_of_smul_eq {c : ℂ} {q q' : ℂ} {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (e : s • (q - c) = s' • (q' - c)) (hn : ‖q - c‖ = ‖q' - c‖) (h0 : q - c ≠ 0) : q = q' := by
  have h := congrArg norm e
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hs',
    hn] at h
  obtain rfl : s = s' := mul_right_cancel₀ (by rw [← hn]; exact norm_ne_zero_iff.2 h0) h
  exact sub_left_injective (smul_right_injective ℂ hs.ne' e)

/-- **The opened map is injective on the upper sheet.** -/
theorem upperMap_injOn : InjOn (upperMap g) {p | rounded g p = 0 ∧ 0 ≤ p 2} := by
  rintro p ⟨h, hp⟩ p' ⟨h', hp'⟩ e
  refine eq_of_planeCoord_eq h h' hp hp' ?_
  have hR := two_le_outerRadius g
  have hF := fun i => factor_nonneg_of_rounded h (some i)
  have hF' := fun i => factor_nonneg_of_rounded h' (some i)
  have hn := factor_nonneg_of_rounded h none
  have hn' := factor_nonneg_of_rounded h' none
  rcases lt_or_ge (factor g none p) (1 / 2) with hc | hc <;>
    rcases lt_or_ge (factor g none p') (1 / 2) with hc' | hc'
  · have hm := congrArg norm e
    rw [norm_upperMap_of_rim hc, norm_upperMap_of_rim hc'] at hm
    have hf : factor g none p = factor g none p' := by
      rcases lt_trichotomy (factor g none p) (factor g none p') with l | l | l
      · exact absurd hm (rimRadius_lt (by linarith) hn l (by nlinarith) hp hp' (sq_height h hc)
          (sq_height h' hc')).ne'
      · exact l
      · exact absurd hm (rimRadius_lt (by linarith) hn' l (by nlinarith) hp' hp (sq_height h' hc')
          (sq_height h hc)).ne
    rw [upperMap_of_rim hc, upperMap_of_rim hc'] at e
    have hpos : ∀ {f x : ℝ}, f < 1 / 2 → 0 < rimScale (outerRadius g) f x := fun {f x} hf =>
      div_pos (rimRadius_pos (by linarith) (by nlinarith)) (sqrt_pos.2 (by nlinarith))
    refine planeCoord_eq_of_smul_eq (c := 0) (hpos hc) (hpos hc') (by simpa using e) ?_ ?_
    · simp [norm_planeCoord (g := g), hf]
    · rw [sub_zero, ← norm_ne_zero_iff, norm_planeCoord (g := g)]
      exact (sqrt_pos.2 (by nlinarith)).ne'
  · have := lt_sq_norm_upperMap h hp hc
    rw [e, upperMap_of_half_le hc'] at this
    linarith [sq_norm_innerMap_le h' hp' hc']
  · have := lt_sq_norm_upperMap h' hp' hc'
    rw [← e, upperMap_of_half_le hc] at this
    linarith [sq_norm_innerMap_le h hp hc]
  rw [upperMap_of_half_le hc, upperMap_of_half_le hc'] at e
  -- a point in a collar cannot meet one out of it
  have hout : ∀ {x y : EuclideanSpace ℝ (Fin 3)} {i}, rounded g x = 0 → 0 ≤ x 2 →
      factor g (some i) x < 1 / 2 → (∀ j, 1 / 2 ≤ factor g (some j) y) →
      innerMap g x ≠ innerMap g y := fun {x y i} hx hx2 hxi hy eq => by
    obtain ⟨-, hhi⟩ := holeRadius_bounds hx hx2 hxi
    rw [← norm_innerMap_sub hx hx2 hxi, eq, innerMap_of_forall hy, norm_planeCoord_sub,
      sq_sqrt (by linarith [hy i])] at hhi
    linarith [hy i]
  by_cases hj : ∃ j, factor g (some j) p < 1 / 2
  · obtain ⟨i, hi⟩ := hj
    by_cases hj' : ∃ j, factor g (some j) p' < 1 / 2
    · obtain ⟨j, hj'⟩ := hj'
      obtain rfl : i = j := by
        by_contra hij
        obtain ⟨-, h1⟩ := holeRadius_bounds h hp hi
        obtain ⟨-, h2⟩ := holeRadius_bounds h' hp' hj'
        rw [← norm_innerMap_sub h hp hi] at h1
        rw [← norm_innerMap_sub h' hp' hj', ← e] at h2
        have := three_le_norm_holeCentre_sub hij
        have := norm_sub_le_norm_sub_add_norm_sub (holeCentre i) (innerMap g p) (holeCentre j)
        rw [norm_sub_rev (holeCentre i) (innerMap g p)] at this
        have : ‖innerMap g p - holeCentre i‖ < 5 / 4 := by
          nlinarith [norm_nonneg (innerMap g p - holeCentre i)]
        have : ‖innerMap g p - holeCentre j‖ < 5 / 4 := by
          nlinarith [norm_nonneg (innerMap g p - holeCentre j)]
        linarith
      have hm := congrArg (fun x => ‖x - holeCentre i‖) e
      simp only [norm_innerMap_sub h hp hi, norm_innerMap_sub h' hp' hj'] at hm
      have hf : factor g (some i) p = factor g (some i) p' := by
        rcases lt_trichotomy (factor g (some i) p) (factor g (some i) p') with l | l | l
        · exact absurd hm (holeRadius_lt (hF i) l hp hp' (sq_height h hi) (sq_height h' hj')).ne
        · exact l
        · exact absurd hm (holeRadius_lt (hF' i) l hp' hp (sq_height h' hj') (sq_height h hi)).ne'
      rw [innerMap_of_hole hi, innerMap_of_hole hj', add_right_inj] at e
      refine planeCoord_eq_of_smul_eq (div_pos (holeRadius_pos (hF i) hp)
        (sqrt_pos.2 (by linarith [hF i]))) (div_pos (holeRadius_pos (hF' i) hp')
        (sqrt_pos.2 (by linarith [hF' i]))) e ?_ ?_
      · simp [norm_planeCoord_sub, hf]
      · rw [← norm_ne_zero_iff, norm_planeCoord_sub]
        exact (sqrt_pos.2 (by linarith [hF i])).ne'
    · push Not at hj'
      exact absurd e (hout h hp hi hj')
  · push Not at hj
    by_cases hj' : ∃ j, factor g (some j) p' < 1 / 2
    · obtain ⟨j, hj'⟩ := hj'
      exact absurd e.symm (hout h' hp' hj' hj)
    · push Not at hj'
      rwa [innerMap_of_forall hj, innerMap_of_forall hj'] at e

/-- **The image lies in the disc of radius `e R`**, and inside it off the outer circle. -/
theorem norm_upperMap_le (h : rounded g p = 0) (hp : 0 ≤ p 2) :
    ‖upperMap g p‖ ≤ outerRadius g * exp 1 ∧
      (factor g none p ≠ 0 → ‖upperMap g p‖ < outerRadius g * exp 1) := by
  have hR := two_le_outerRadius g
  have he : 1 < exp 1 := one_lt_exp_iff.2 one_pos
  have hn := factor_nonneg_of_rounded h none
  rcases lt_or_ge (factor g none p) (1 / 2) with hc | hc
  · have h0 : rimRadius (outerRadius g) 0 0 = outerRadius g * exp 1 := by
      rw [rimRadius_of_le (by norm_num),
        collarHeight_eq (by linarith [sqrt_edge_pos]) (by simp [edge])]
      simp
    rw [norm_upperMap_of_rim hc]
    rcases hn.eq_or_lt with e | l
    · have hp0 : p 2 = 0 := by
        have := sq_height h hc
        rw [← e, mul_zero, sub_zero] at this
        simpa [edge] using this
      exact ⟨by rw [← e, hp0, h0], fun ne => absurd e.symm ne⟩
    · have := rimRadius_lt (R := outerRadius g) (h := 0) (by linarith) le_rfl l (by nlinarith)
        le_rfl hp (by simp [edge]) (sq_height h hc)
      rw [h0] at this
      exact ⟨this.le, fun _ => this⟩
  · have := sq_norm_innerMap_le h hp hc
    rw [upperMap_of_half_le hc]
    have hlt : ‖innerMap g p‖ < outerRadius g := by nlinarith [norm_nonneg (innerMap g p)]
    have : ‖innerMap g p‖ < outerRadius g * exp 1 := by nlinarith
    exact ⟨this.le, fun _ => this⟩

end FloerTheory.AbsoluteGrading.Planar
