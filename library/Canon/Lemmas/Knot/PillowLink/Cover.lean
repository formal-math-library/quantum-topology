/-
Schubert's normal form and its complement in terms of the walls.
-/
import Canon.Lemmas.Knot.PillowLink.Parts
import Canon.Lemmas.Knot.PillowLink.Position
import Canon.Lemmas.TwoBridgeCover.ExactTorusMap
import Canon.Lemmas.TwoBridgeCover.SlopeArcs

/-!
# The complement of Schubert's normal form

The complement of the four arcs of Schubert's normal form is the union of the upper part, which is
cut along the cone over the bridges, of the two caps beneath the bridges, and of the lower part,
which is cut along the cone over the two arcs beneath the pillowcase.

## Main results

* `Knot.PillowLink.mem_arcs_iff`
* `Knot.PillowLink.compl_arcs`
* `Knot.PillowLink.inter_lower`: the lower part meets the rest off the second wall.
-/

open Real Set Metric Function Knot.TwoBridgeCover Homeomorph.SphereCone

noncomputable section

namespace Knot.PillowLink

/-- The point of the torus with the coordinates `x` and `y`. -/
def torusPt (x y : ℝ) : Circle × Circle := (Circle.exp (π * x), Circle.exp (π * y))

variable {Γ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {p : ℕ} {q b d : ℤ}

/-- The point of the pillowcase with given coordinates. -/
theorem pillowVec_torusPt (x y : ℝ) : pillowVec (torusPt x y).1 (torusPt x y).2 =
    vec (cos (π * x)) (cos (π * y)) (sin (π * x) * sin (π * y)) := by
  simp only [torusPt, pillowVec, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The points of the two pillowcases in the three-sphere. -/
theorem eq_pillowPoint_iff {ε : ℝ} (hε : ε ^ 2 = 1) (x y : ℝ) : z.1 = pillowPoint ε x y ↔
    shadow z = pillowVec (torusPt x y).1 (torusPt x y).2 ∧ 0 ≤ ε * z.1 2 := by
  have e : pillowPoint ε x y = (hemisphere ε hε (innerPillow (torusPt x y))).1 :=
    (coe_hemisphere_innerPillow hε x y).symm
  have h2 : shadow z = √2 • (ballProj z).1 := rfl
  have h3 : ∀ w, √2 • (innerPillow w).1 = pillowVec w.1 w.2 := fun w => by
    rw [innerPillow, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [e, SetCoe.ext_iff]
  constructor
  · intro h
    refine ⟨by rw [h2, h, ballProj_hemisphere, h3], ?_⟩
    have h4 : ε * z.1 2 = ε ^ 2 * √(1 - ‖(innerPillow (torusPt x y)).1‖ ^ 2) := by
      rw [h, sq, mul_assoc]
      rfl
    rw [h4, hε, one_mul]
    exact sqrt_nonneg _
  · rintro ⟨h, h0⟩
    rw [h2, ← h3] at h
    rw [← hemisphere_ballProj hε h0,
      Subtype.ext (smul_right_injective _ (by positivity : √2 ≠ 0) h)]

/-- The points over the wall are those over the images of the two bridges. -/
theorem exists_of_mem_wall (h : z ∈ wall Γ) (h0 : shadow z ≠ 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, n < 2 ∧ ∃ r : ℝ, 0 < r ∧
      shadow z = r • (Γ (pillow (torusPt t n))).1 := by
  obtain ⟨h2, h1⟩ := h
  set v := cone Γ.symm (shadow z) with hv
  have hback : cone Γ v = shadow z := by rw [hv, cone_cone, Γ.self_comp_symm, cone_id]
  have hv1 : v 1 ≠ 0 := fun h3 => by
    have hv0 : v 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (h1.trans (by simp [h3])) (sq_nonneg _))
    refine h0 ?_
    rw [← hback, show v = 0 by ext i; fin_cases i <;> simpa, cone_zero]
  have habs := abs_pos.2 hv1
  obtain ⟨hlo, hhi⟩ := abs_le.1 (show abs (v 0 / |v 1|) ≤ 1 by
    rw [abs_div, abs_abs, div_le_one habs]
    exact sq_le_sq.1 h1)
  have hcos : cos (π * (arccos (v 0 / |v 1|) / π)) = v 0 / |v 1| := by
    rw [mul_div_cancel₀ _ pi_ne_zero, cos_arccos hlo hhi]
  refine ⟨arccos (v 0 / |v 1|) / π, ⟨div_nonneg (arccos_nonneg _) pi_pos.le,
    (div_le_one pi_pos).2 (arccos_le_pi _)⟩, if 0 < v 1 then 0 else 1, by split_ifs <;> simp, ?_⟩
  set n : ℕ := if 0 < v 1 then 0 else 1 with hn
  set t := arccos (v 0 / |v 1|) / π
  have hvec : v = |v 1| • pillowVec (torusPt t n).1 (torusPt t n).2 := by
    have hs : cos (π * n) * |v 1| = v 1 ∧ sin (π * n) = 0 := by
      rw [hn]
      split_ifs with h3
      · simp [abs_of_pos h3]
      · simp [abs_of_nonpos (not_lt.1 h3)]
    rw [pillowVec_torusPt, hcos, hs.2]
    ext i
    fin_cases i
    · simp [mul_div_cancel₀ _ habs.ne']
    · simp [mul_comm |v 1|, hs.1]
    · simp [h2]
  have hp : 0 < ‖pillowVec (torusPt t n).1 (torusPt t n).2‖ :=
    norm_pos_iff.2 (pillowVec_ne_zero _ _)
  refine ⟨|v 1| * ‖pillowVec (torusPt t n).1 (torusPt t n).2‖, by positivity, ?_⟩
  have hpv : pillowVec (torusPt t n).1 (torusPt t n).2 =
      ‖pillowVec (torusPt t n).1 (torusPt t n).2‖ • (pillow (torusPt t n)).1 := by
    rw [coe_pillow, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have e : v = (|v 1| * ‖pillowVec (torusPt t n).1 (torusPt t n).2‖) •
      (pillow (torusPt t n)).1 := by
    rw [mul_smul, ← hpv]
    exact hvec
  exact hback.symm.trans ((congrArg _ e).trans (by
    rw [cone_smul _ (by positivity),
      cone_of_norm_eq_one _ (mem_sphere_zero_iff_norm.1 (pillow _).2)]))

/-- The points over the images of the lines with integral second coordinate are on the wall. -/
theorem mem_wall_iff {x y r : ℝ} (hr : 0 < r) (h : shadow z = r • (Γ (pillow (torusPt x y))).1) :
    z ∈ wall Γ ↔ sin (π * y) = 0 := by
  have hp : 0 < ‖pillowVec (torusPt x y).1 (torusPt x y).2‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (pillowVec_ne_zero _ _))
  have e : cone Γ.symm (shadow z) = (r * ‖pillowVec (torusPt x y).1 (torusPt x y).2‖⁻¹) •
      vec (cos (π * x)) (cos (π * y)) (sin (π * x) * sin (π * y)) := by
    rw [h, cone_smul _ hr, cone_of_norm_eq_one _ (mem_sphere_zero_iff_norm.1 (Γ _).2),
      ← pillowVec_torusPt, mul_smul, ← coe_pillow]
    simp
  have hx := sin_sq_add_cos_sq (π * x)
  have hy := sin_sq_add_cos_sq (π * y)
  have hpos := mul_pos hr hp
  simp only [wall, mem_ofPred_eq, e, PiLp.smul_apply, vec_apply_zero, vec_apply_one, vec_apply_two,
    smul_eq_mul, mul_pow, mul_eq_zero, hpos.ne', false_or]
  rw [mul_le_mul_iff_right₀ (by positivity)]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · rw [h1] at hx
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    · exact h1
  · intro h1
    rw [h1] at hy
    exact ⟨.inr h1, by nlinarith [sq_nonneg (sin (π * x))]⟩

/-- The affine map of the torus in the coordinates. -/
theorem torusFun_torusPt (a b c d : ℤ) (x y : ℝ) :
    torusFun a b c d 1 1 (torusPt x y) = torusPt (a * x + b * y) (c * x + d * y) := by
  have he : ∀ (m n : ℤ), Circle.exp (π * x) ^ m * Circle.exp (π * y) ^ n =
      Circle.exp (π * (m * x + n * y)) := fun m n => by
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 1
    ring
  simp only [torusFun, torusPt, one_mul, he]

/-- A point of the torus depends on its coordinates modulo two. -/
theorem torusPt_add_two_mul (x y : ℝ) (k l : ℤ) :
    torusPt (x + 2 * k) (y + 2 * l) = torusPt x y := by
  have h : ∀ (x : ℝ) (k : ℤ), Circle.exp (π * (x + 2 * k)) = Circle.exp (π * x) := fun x k => by
    rw [show π * (x + 2 * k) = π * x + k * (2 * π) by ring, Circle.exp_add,
      Circle.exp_int_mul_two_pi, mul_one]
  rw [torusPt, h, h, torusPt]

/-- A point of the pillowcase lies on the ray of its direction. -/
theorem eq_norm_smul_pillow (w : Circle × Circle) :
    pillowVec w.1 w.2 = ‖pillowVec w.1 w.2‖ • (pillow w).1 := by
  rw [coe_pillow, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (pillowVec_ne_zero _ _)), one_smul]

/-- A point of the pillowcase is known from its direction. -/
theorem eq_pillowVec {v : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {w : Circle × Circle} (hr : 0 < r)
    (h : v = r • (pillow w).1) (hv : gauge v = 1) : v = pillowVec w.1 w.2 := by
  have hn := norm_pos_iff.2 (pillowVec_ne_zero w.1 w.2)
  have h1 : v = (r * ‖pillowVec w.1 w.2‖⁻¹) • pillowVec w.1 w.2 := by
    rw [h, coe_pillow, smul_smul]
  rw [h1, gauge_smul (by positivity), gauge_pillowVec, mul_one] at hv
  rw [h1, hv, one_smul]

/-- **The four arcs in terms of the walls**: they lie on the two pillowcases, above the equator over
the two bridges and below it over the lines of direction `(q, p)`. -/
theorem mem_arcs_iff (hΓ : IsExactTorusMap Γ q b p d) (hb : Even b) :
    z ∈ arcs p q ↔ gauge (shadow z) = 1 ∧
      (0 ≤ z.1 2 ∧ z ∈ wall (Homeomorph.refl _) ∨ z.1 2 ≤ 0 ∧ z ∈ wall Γ) := by
  have hdet : (q : ℝ) * d - b * p = 1 := by exact_mod_cast hΓ.1
  constructor
  · rintro ⟨t, -, c, hc, h | h⟩
    · obtain ⟨h1, h2⟩ := (eq_pillowPoint_iff (one_pow 2) t c).1 h
      refine ⟨by rw [h1, gauge_pillowVec], .inl ⟨by simpa using h2, ?_⟩⟩
      refine (mem_wall_iff (norm_pos_iff.2 (pillowVec_ne_zero _ _))
        (h1.trans (eq_norm_smul_pillow (torusPt t c)))).2 ?_
      rcases hc with rfl | rfl <;> simp
    · obtain ⟨h1, h2⟩ := (eq_pillowPoint_iff neg_one_sq _ _).1 h
      refine ⟨by rw [h1, gauge_pillowVec], .inr ⟨by linarith, ?_⟩⟩
      have e : pillow (torusPt (q * t) (p * t + c)) = Γ (pillow (torusPt (t - b * c) (q * c))) := by
        rw [hΓ.2, torusFun_torusPt]
        congr 2
        · ring
        · push_cast
          linear_combination -c * hdet
      have h3 := h1.trans (eq_norm_smul_pillow (torusPt (q * t) (p * t + c)))
      rw [e] at h3
      refine (mem_wall_iff (norm_pos_iff.2 (pillowVec_ne_zero _ _)) h3).2 ?_
      rcases hc with rfl | rfl
      · simp
      · rw [mul_one, mul_comm]
        exact sin_int_mul_pi q
  · rintro ⟨hg, ⟨h2, h⟩ | ⟨h2, h⟩⟩
    all_goals
      have h0 : shadow z ≠ 0 := fun h0 => by simp [h0, TwoBridgeCover.gauge, gaugeSq] at hg
      obtain ⟨t, ht, n, hn, r, hr, e⟩ := exists_of_mem_wall h h0
      refine ⟨t, ht, n, by interval_cases n <;> simp, ?_⟩
    · exact .inl ((eq_pillowPoint_iff (one_pow 2) t n).2 ⟨eq_pillowVec hr e hg, by simpa using h2⟩)
    · refine .inr ((eq_pillowPoint_iff neg_one_sq _ _).2 ⟨eq_pillowVec hr ?_ hg, by linarith⟩)
      rw [e, hΓ.2, torusFun_torusPt]
      obtain ⟨k, rfl⟩ := hb
      obtain ⟨l, hl⟩ : Odd d := by
        rw [← Int.not_even_iff_odd]
        rintro ⟨l, rfl⟩
        have h3 : (2 : ℤ) ∣ 1 := hΓ.1 ▸ ⟨q * l - k * p, by ring⟩
        omega
      rw [← torusPt_add_two_mul (q * t) (p * t + n) (k * n) (l * n), hl]
      congr 4
      · push_cast
        ring
      · push_cast
        ring

/-- The squares of the coordinates of the point beneath. -/
theorem shadow_sq (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : shadow z 0 ^ 2 = 2 * z.1 0 ^ 2 ∧
    shadow z 1 ^ 2 = 2 * z.1 1 ^ 2 ∧ shadow z 2 ^ 2 = 2 * z.1 3 ^ 2 := by
  simp only [shadow, PiLp.smul_apply, vec_apply_zero, vec_apply_one, vec_apply_two, smul_eq_mul,
    mul_pow, sq_sqrt zero_le_two, and_self]

/-- On the equator only the corners are not between the two pillowcases. -/
theorem gauge_shadow_of_height_eq_zero (h : z.1 2 = 0) (hg : gauge (shadow z) ≤ 1) :
    gauge (shadow z) = 1 ∧ z ∈ wall (Homeomorph.refl _) := by
  obtain ⟨h0, h1, h2⟩ := shadow_sq z
  have hs := sum_sq_eq_one z
  rw [h] at hs
  obtain ⟨g0, g1, g2⟩ := (gauge_le_one_iff _).1 hg
  rw [h0] at g0
  rw [h1] at g1
  rw [h0, h1, h2] at g2
  have hA : 2 * z.1 0 ^ 2 = 1 := by nlinarith
  have hB : 2 * z.1 1 ^ 2 = 1 := by nlinarith
  refine ⟨le_antisymm hg ?_, mem_wall_refl_iff.2 ⟨?_, by linarith⟩⟩
  · have h3 := norm_sq_le_gaugeSq (shadow z)
    rw [← gauge_sq, norm_sq_eq, h0, h1, h2] at h3
    nlinarith [TwoBridgeCover.gauge_nonneg (shadow z)]
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- Between the two pillowcases the upper part and the caps fill everything. -/
theorem mem_upper_of_one_lt (hg : 1 < gauge (shadow z)) :
    z ∈ part 1 (Homeomorph.refl _) ∪ ⋃ i, cap i := by
  by_cases h : z ∈ wall (Homeomorph.refl _)
  · refine .inr (mem_iUnion.2 ?_)
    obtain ⟨h3, h4⟩ := mem_wall_refl_iff.1 h
    obtain ⟨h0, h1, h2⟩ := shadow_sq z
    have h5 : 1 < (√2 * z.1 1) ^ 2 := by
      rw [mul_pow, sq_sqrt zero_le_two]
      by_contra! h5
      refine hg.not_ge ((gauge_le_one_iff _).2 ⟨by linarith, by linarith, ?_⟩)
      rw [h0, h1, h2, h3]
      have : 0 ≤ (1 - 2 * z.1 0 ^ 2) * (1 - 2 * z.1 1 ^ 2) :=
        mul_nonneg (by linarith) (by linarith)
      simpa using this
    rcases (one_lt_sq_iff_one_lt_abs _).1 h5 |> lt_abs.1 with h6 | h6
    · exact ⟨1, by simpa [cap, sgn] using h6⟩
    · exact ⟨0, by simpa [cap, sgn] using h6⟩
  · exact .inl (.inr ⟨h, .inr hg⟩)

/-- **The complement of Schubert's arcs** is the union of the upper part, the two caps and the lower
part. -/
theorem compl_arcs (hΓ : IsExactTorusMap Γ q b p d) (hb : Even b) :
    (part 1 (Homeomorph.refl _) ∪ ⋃ i, cap i) ∪ part (-1) Γ = (arcs p q)ᶜ := by
  ext z
  rw [mem_compl_iff, mem_arcs_iff hΓ hb]
  constructor
  · rintro (((⟨-, h⟩ | ⟨h1, h2⟩) | h) | (⟨-, h⟩ | ⟨h1, h2⟩)) ⟨hg, h3⟩
    · exact h.ne hg
    · have h4 : 0 < z.1 2 := by simpa [hg] using h2
      exact h3.elim (fun h => h1 h.2) fun h => h.1.not_gt h4
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (one_lt_gauge_of_mem_cap hi).ne' hg
    · exact h.ne hg
    · have h4 : z.1 2 < 0 := by simpa [hg] using h2
      exact h3.elim (fun h => h.1.not_gt h4) fun h => h1 h.2
  · intro h
    rcases lt_trichotomy (gauge (shadow z)) 1 with hg | hg | hg
    · rcases lt_trichotomy (z.1 2) 0 with h2 | h2 | h2
      · exact .inr (.inl ⟨by linarith, hg⟩)
      · exact absurd (gauge_shadow_of_height_eq_zero h2 hg.le).1 hg.ne
      · exact .inl (.inl (.inl ⟨by linarith, hg⟩))
    · rcases lt_trichotomy (z.1 2) 0 with h2 | h2 | h2
      · exact .inr (.inr ⟨fun h3 => h ⟨hg, .inr ⟨h2.le, h3⟩⟩, .inl (by linarith)⟩)
      · exact absurd ⟨hg, .inl ⟨h2.ge, (gauge_shadow_of_height_eq_zero h2 hg.le).2⟩⟩ h
      · exact .inl (.inl (.inr ⟨fun h3 => h ⟨hg, .inl ⟨h2.le, h3⟩⟩, .inl (by linarith)⟩))
    · exact .inl (mem_upper_of_one_lt hg)

/-- The overlap of the lower part with the rest. -/
theorem inter_lower : (part 1 (Homeomorph.refl _) ∪ ⋃ i, cap i) ∩ part (-1) Γ =
    {z | z ∉ wall Γ ∧ 1 < gauge (shadow z)} := by
  ext z
  constructor
  · rintro ⟨h, h'⟩
    have hg : 1 < gauge (shadow z) := by
      rcases h with (⟨h1, h2⟩ | ⟨-, h2 | h2⟩) | h
      · rcases h' with ⟨h3, -⟩ | ⟨-, h3 | h3⟩
        exacts [by linarith, by linarith, h3]
      · rcases h' with ⟨h3, -⟩ | ⟨-, h3 | h3⟩
        exacts [by linarith, by linarith, h3]
      · exact h2
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact one_lt_gauge_of_mem_cap hi
    exact ⟨h'.elim (fun h => absurd hg h.2.not_gt) fun h => h.1, hg⟩
  · exact fun h => ⟨mem_upper_of_one_lt h.2, .inr ⟨h.1, .inr h.2⟩⟩

end Knot.PillowLink
