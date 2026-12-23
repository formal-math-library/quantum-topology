/-
Convex sets of the hyperbolic plane that are invariant under the level two group or under a
dilation.
-/
import Canon.Lemmas.Hyperbolic.PleatedExamples
import Canon.Lemmas.Teichmuller.Moebius
import Canon.Teichmuller.Uniformization
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Invariant convex sets of the hyperbolic plane

A set `A` of the hyperbolic plane is convex when it contains every point `u` with
`dist z u + dist u w = dist z w` for `z, w ∈ A`.  The points between two points of a vertical
line are those of the segment that they bound, and the arc of the half-circle orthogonal to the
real axis between two of its points consists of points between them.  It follows that the only
non-empty convex set that is invariant under the level two group is the whole plane, and that a
non-empty closed convex set invariant under `z ↦ exp (2 π) z` contains the imaginary axis, which
is itself convex.

* `Hyperbolic.PlaneConvexity.dist_add_dist_of_re_eq`, `dist_add_dist_of_semicircle`,
  `exists_between`: points between two points.
* `Hyperbolic.PlaneConvexity.re_eq_zero_of_dist_add_dist`: the imaginary axis is convex.
* `Hyperbolic.PlaneConvexity.eq_univ_of_gammaTwo`: convex sets invariant under the level two
  group; `isUniformization_sphereProj`: the sphere with three punctures as a quotient.
* `Hyperbolic.PlaneConvexity.axis_subset_of_dilation`: convex sets invariant under a dilation;
  `annulusProj`, `isUniformization_annulusProj`: the annulus with one closed geodesic as a
  quotient.
* `Hyperbolic.PlaneConvexity.exists_axis_parameter`: the isometric lines in the imaginary axis.
* `Hyperbolic.PlaneConvexity.sInter_convex_sphereProj`, `sInter_convex_annulusProj`,
  `lines_over_core_circle`: the cores of these two surfaces and the lines in the second one.
* `Hyperbolic.PlaneConvexity.false_of_isotopy_reversing`: a map of the annulus homotopic to the
  identity does not reverse its core circle.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

namespace PlaneConvexity

/-! ### Points between two points -/

/-- On a vertical line, a point at an intermediate height is between the two others. -/
theorem dist_add_dist_of_re_eq {z w u : ℍ} (hz : u.re = z.re) (hw : u.re = w.re)
    (h₁ : z.im ≤ u.im) (h₂ : u.im ≤ w.im) : dist z u + dist u w = dist z w := by
  rw [dist_of_re_eq hz.symm, dist_of_re_eq hw, dist_of_re_eq (hz.symm.trans hw)]
  have e₁ := Real.log_le_log z.im_pos h₁
  have e₂ := Real.log_le_log u.im_pos h₂
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- The distance of two points of the half-circle of centre `c` and radius `R`, in terms of the
parameter `log ((R + (x - c)) / y)`. -/
theorem dist_of_semicircle {c R : ℝ} (hR : 0 < R) {z w : ℍ}
    (hz : (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2) (hw : (w.re - c) ^ 2 + w.im ^ 2 = R ^ 2) :
    dist z w =
      |Real.log ((R + (z.re - c)) / z.im) - Real.log ((R + (w.re - c)) / w.im)| := by
  have hz' : 0 < R + (z.re - c) := by nlinarith [pow_pos z.im_pos 2]
  have hw' : 0 < R + (w.re - c) := by nlinarith [pow_pos w.im_pos 2]
  have hzi := z.im_pos
  have hwi := w.im_pos
  refine Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 (abs_nonneg _)) ?_
  rw [Real.cosh_abs, ← Real.log_div (by positivity) (by positivity),
    Real.cosh_log (by positivity), cosh_dist']
  have h : (R + (z.re - c)) ^ 2 * w.im ^ 2 + (R + (w.re - c)) ^ 2 * z.im ^ 2 =
      ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) * ((R + (z.re - c)) * (R + (w.re - c))) := by
    linear_combination ((R + (w.re - c)) ^ 2 - (R + (z.re - c)) * (R + (w.re - c))) * hz
      + ((R + (z.re - c)) ^ 2 - (R + (z.re - c)) * (R + (w.re - c))) * hw
  field_simp
  linear_combination -h

/-- On a half-circle orthogonal to the real axis, a point with intermediate real part is between
the two others. -/
theorem dist_add_dist_of_semicircle {c R : ℝ} (hR : 0 < R) {z w u : ℍ}
    (hz : (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2) (hw : (w.re - c) ^ 2 + w.im ^ 2 = R ^ 2)
    (hu : (u.re - c) ^ 2 + u.im ^ 2 = R ^ 2) (h₁ : z.re ≤ u.re) (h₂ : u.re ≤ w.re) :
    dist z u + dist u w = dist z w := by
  have key : ∀ {a b : ℍ}, (a.re - c) ^ 2 + a.im ^ 2 = R ^ 2 → (b.re - c) ^ 2 + b.im ^ 2 = R ^ 2 →
      a.re ≤ b.re → Real.log ((R + (a.re - c)) / a.im) ≤ Real.log ((R + (b.re - c)) / b.im) := by
    intro a b ha hb hab
    have ha' : 0 < R + (a.re - c) := by nlinarith [pow_pos a.im_pos 2]
    have hb' : 0 < R + (b.re - c) := by nlinarith [pow_pos b.im_pos 2]
    have hai := a.im_pos
    have hbi := b.im_pos
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hai hbi]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have h : 0 ≤ (R + (a.re - c)) * (R + (b.re - c)) * (2 * R * (b.re - a.re)) := by
      have : 0 ≤ b.re - a.re := sub_nonneg.2 hab
      positivity
    linear_combination h + (R + (a.re - c)) ^ 2 * hb - (R + (b.re - c)) ^ 2 * ha
  rw [dist_of_semicircle hR hz hu, dist_of_semicircle hR hu hw, dist_of_semicircle hR hz hw,
    abs_of_nonpos (sub_nonpos.2 (key hz hu h₁)), abs_of_nonpos (sub_nonpos.2 (key hu hw h₂)),
    abs_of_nonpos (sub_nonpos.2 ((key hz hu h₁).trans (key hu hw h₂)))]
  ring

/-- Between two points with different real parts there is a point over every intermediate real
number, and the squared absolute value is affine in the real part along the arc that they
form. -/
theorem exists_between {z w : ℍ} {x : ℝ} (hzw : z.re < w.re) (h₁ : z.re ≤ x) (h₂ : x ≤ w.re) :
    ∃ u : ℍ, u.re = x ∧ dist z u + dist u w = dist z w ∧
      (u.re ^ 2 + u.im ^ 2) * (w.re - z.re) =
        (z.re ^ 2 + z.im ^ 2) * (w.re - x) + (w.re ^ 2 + w.im ^ 2) * (x - z.re) := by
  have hd : 0 < w.re - z.re := sub_pos.2 hzw
  set c := (w.re ^ 2 + w.im ^ 2 - (z.re ^ 2 + z.im ^ 2)) / (2 * (w.re - z.re)) with hc
  set R := √((z.re - c) ^ 2 + z.im ^ 2) with hR
  have hRpos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hz : (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hc' : c * (2 * (w.re - z.re)) = w.re ^ 2 + w.im ^ 2 - (z.re ^ 2 + z.im ^ 2) := by
    rw [hc, div_mul_cancel₀]; positivity
  have hw : (w.re - c) ^ 2 + w.im ^ 2 = R ^ 2 := by linear_combination hz - hc'
  have hy : 0 < R ^ 2 - (x - c) ^ 2 := by
    rcases le_total x c with h | h
    · nlinarith [pow_pos z.im_pos 2]
    · nlinarith [pow_pos w.im_pos 2]
  refine ⟨⟨⟨x, √(R ^ 2 - (x - c) ^ 2)⟩, Real.sqrt_pos.2 hy⟩, rfl, ?_, ?_⟩
  · refine dist_add_dist_of_semicircle hRpos hz hw ?_ h₁ h₂
    change (x - c) ^ 2 + √(R ^ 2 - (x - c) ^ 2) ^ 2 = R ^ 2
    rw [Real.sq_sqrt hy.le]; ring
  · change (x ^ 2 + √(R ^ 2 - (x - c) ^ 2) ^ 2) * (w.re - z.re) = _
    rw [Real.sq_sqrt hy.le]
    linear_combination -(w.re - z.re) * hz + (x - z.re) * hc'

/-- The imaginary axis is convex: a point between two of its points lies on it. -/
theorem re_eq_zero_of_dist_add_dist {z w u : ℍ} (hz : z.re = 0) (hw : w.re = 0)
    (h : dist z u + dist u w = dist z w) : u.re = 0 := by
  by_contra hu
  have hzw : dist z w = |Real.log z.im - Real.log w.im| := by
    rw [dist_of_re_eq (hz.trans hw.symm), Real.dist_eq]
  have h₁ : |Real.log z.im - Real.log u.im| < dist z u := by
    rw [← Real.cosh_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 (abs_nonneg _))
      (Set.mem_Ici.2 dist_nonneg), Real.cosh_abs,
      ← Real.log_div z.im_pos.ne' u.im_pos.ne', Real.cosh_log (div_pos z.im_pos u.im_pos),
      cosh_dist', hz, inv_div, div_add_div _ _ u.im_pos.ne' z.im_pos.ne', div_div,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < u.re ^ 2 * (u.im * z.im) := by positivity
    nlinarith
  have h₂ : |Real.log u.im - Real.log w.im| ≤ dist u w := by
    simpa only [Real.dist_eq] using dist_log_im_le u w
  linarith [abs_sub_le (Real.log z.im) (Real.log u.im) (Real.log w.im)]

/-! ### Convex sets invariant under the level two group -/

open Pleated
open FareySet.Modular (sanov mem_sanov)

/-- A matrix with even entries off the diagonal belongs to the level two group up to sign. -/
theorem mem_sanov_or_neg_mem {γ : SL(2, ℤ)} (hb : (2 : ℤ) ∣ γ 0 1) (hc : (2 : ℤ) ∣ γ 1 0) :
    γ ∈ sanov ∨ -γ ∈ sanov := by
  obtain ⟨b, hb'⟩ := hb
  obtain ⟨c, hc'⟩ := hc
  have hdet : γ 0 0 * γ 1 1 = 1 + 4 * (b * c) := by
    have := γ.det_coe
    rw [Matrix.det_fin_two, hb', hc'] at this
    linear_combination this
  have hmod : γ 0 0 % 4 = 1 ∧ γ 1 1 % 4 = 1 ∨ γ 0 0 % 4 = 3 ∧ γ 1 1 % 4 = 3 := by
    have h : (γ 0 0 * γ 1 1) % 4 = 1 := by rw [hdet]; omega
    rw [Int.mul_emod] at h
    have ha₀ := Int.emod_nonneg (γ 0 0) (b := 4) (by norm_num)
    have ha₁ := Int.emod_lt_of_pos (γ 0 0) (b := 4) (by norm_num)
    have hd₀ := Int.emod_nonneg (γ 1 1) (b := 4) (by norm_num)
    have hd₁ := Int.emod_lt_of_pos (γ 1 1) (b := 4) (by norm_num)
    interval_cases ha : γ 0 0 % 4 <;> interval_cases hd : γ 1 1 % 4 <;> simp_all
  rcases hmod with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · exact Or.inl (mem_sanov.2 ⟨by omega, ⟨b, hb'⟩, ⟨c, hc'⟩, by omega⟩)
  · refine Or.inr (mem_sanov.2 ?_)
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    exact ⟨by omega, ⟨-b, by omega⟩, ⟨-c, by omega⟩, by omega⟩

/-- A convex set that is invariant under the translations by even integers and has a point of
height `h` contains every point of height at least `h + 1`. -/
theorem mem_of_translations {A : Set ℍ}
    (hA : ∀ z w u : ℍ, z ∈ A → w ∈ A → dist z u + dist u w = dist z w → u ∈ A)
    (hT : ∀ n : ℤ, ∀ z ∈ A, ((2 * n : ℝ) +ᵥ z) ∈ A) {z : ℍ} (hz : z ∈ A) {u : ℍ}
    (hu : z.im + 1 ≤ u.im) : u ∈ A := by
  -- a point of `A` below `u` on the vertical line through `u`
  obtain ⟨v, hv, hvre, hvim⟩ : ∃ v ∈ A, v.re = u.re ∧ v.im ≤ z.im + 1 := by
    set k : ℤ := ⌊(u.re - z.re) / 2⌋
    have hk₁ := Int.floor_le ((u.re - z.re) / 2)
    have hk₂ := Int.lt_floor_add_one ((u.re - z.re) / 2)
    rw [le_div_iff₀ two_pos] at hk₁
    rw [div_lt_iff₀ two_pos] at hk₂
    obtain ⟨v, hv, hb, hsq⟩ := exists_between (z := (2 * (k : ℝ)) +ᵥ z)
      (w := (2 * ((k + 1 : ℤ) : ℝ)) +ᵥ z) (x := u.re) (by simp [vadd_re])
      (by simp [vadd_re]; linarith) (by simp [vadd_re]; linarith)
    refine ⟨v, hA _ _ v (hT k z hz) (hT (k + 1) z hz) hb, hv, ?_⟩
    simp only [vadd_re, vadd_im, Int.cast_add, Int.cast_one, hv] at hsq
    set a := 2 * (k : ℝ) + z.re with ha
    have : v.im ^ 2 = z.im ^ 2 + (u.re - a) * (a + 2 - u.re) := by
      refine mul_right_cancel₀ (two_ne_zero' ℝ) ?_
      rw [ha]
      linear_combination hsq
    have hle : (u.re - a) * (a + 2 - u.re) ≤ 1 := by nlinarith [sq_nonneg (u.re - a - 1)]
    nlinarith [v.im_pos, z.im_pos]
  -- a point of `A` above `u`
  obtain ⟨n, hn⟩ := exists_nat_ge u.im
  obtain ⟨w, hw, hb, hsq⟩ := exists_between (z := (2 * ((-n - 1 : ℤ) : ℝ)) +ᵥ v)
    (w := (2 * ((n + 1 : ℤ) : ℝ)) +ᵥ v) (x := v.re)
    (by simp [vadd_re]; linarith [Nat.cast_nonneg (α := ℝ) n])
    (by simp [vadd_re]; linarith [Nat.cast_nonneg (α := ℝ) n])
    (by simp [vadd_re]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hwA := hA _ _ w (hT _ v hv) (hT _ v hv) hb
  simp only [vadd_re, vadd_im, Int.cast_add, Int.cast_one, Int.cast_sub, Int.cast_neg,
    Int.cast_natCast, hw] at hsq
  have hwim : w.im ^ 2 = v.im ^ 2 + (2 * (n : ℝ) + 2) ^ 2 := by
    refine mul_right_cancel₀ (b := 4 * (n : ℝ) + 4) (by positivity) ?_
    linear_combination hsq
  refine hA v w u hv hwA (dist_add_dist_of_re_eq hvre.symm (hvre.symm.trans hw.symm) ?_ ?_)
  · linarith
  · nlinarith [w.im_pos, u.im_pos, Nat.cast_nonneg (α := ℝ) n, sq_nonneg v.im]

/-- The only non-empty convex set of the hyperbolic plane that is invariant under the level two
group is the whole plane. -/
theorem eq_univ_of_gammaTwo {A : Set ℍ}
    (hA : ∀ z w u : ℍ, z ∈ A → w ∈ A → dist z u + dist u w = dist z w → u ∈ A)
    (hne : A.Nonempty) (hinv : ∀ γ ∈ sanov, ∀ z ∈ A, γ • z ∈ A) : A = Set.univ := by
  have hinv' : ∀ γ : SL(2, ℤ), (2 : ℤ) ∣ γ 0 1 → (2 : ℤ) ∣ γ 1 0 → ∀ z ∈ A, γ • z ∈ A := by
    intro γ hb hc z hz
    rcases mem_sanov_or_neg_mem hb hc with h | h
    · exact hinv γ h z hz
    · have := hinv (-γ) h z hz
      rwa [ModularGroup.SL_neg_smul] at this
  -- a horoball at every rational cusp
  have hhoro : ∀ g : SL(2, ℤ), ∃ H : ℝ, ∀ w : ℍ, H ≤ w.im → g • w ∈ A := by
    intro g
    obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨(g⁻¹ • z₀).im + 1, fun w hw => mem_of_translations (A := {w | g • w ∈ A})
      (fun a b v ha hb h => hA _ _ _ ha hb ?_)
      (fun n v hv => ?_) (z := g⁻¹ • z₀) (by simpa using hz₀) hw⟩
    · have e : ∀ p : ℍ, g • p = (g : SL(2, ℝ)) • p := fun p => rfl
      rw [e a, e v, e b]; simpa only [dist_smul] using h
    have hT : ((2 * n : ℝ) +ᵥ v) = ModularGroup.T ^ (2 * n) • v := by
      rw [modular_T_zpow_smul]; push_cast; ring_nf
    have hconj := hinv' (g * ModularGroup.T ^ (2 * n) * g⁻¹)
      ⟨g 0 0 * g 0 0 * n, by
        simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow,
          Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        ring⟩
      ⟨-(g 1 0 * g 1 0 * n), by
        simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow,
          Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        ring⟩ (g • v) hv
    rw [Set.mem_ofPred_eq, hT]
    simpa [mul_smul] using hconj
  -- the vertical lines over the rational numbers
  have hline : ∀ (r : ℚ) (u : ℍ), u.re = r → u ∈ A := by
    intro r u hu
    obtain ⟨g, hg₀, hg₁⟩ : ∃ g : SL(2, ℤ), g 0 0 = r.num ∧ g 1 0 = r.den := by
      obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.2
        (show Int.gcd r.num r.den = 1 by simpa [Int.gcd] using r.reduced)
      exact ⟨⟨!![r.num, -y; (r.den : ℤ), x], by rw [Matrix.det_fin_two_of]; linarith⟩, rfl, rfl⟩
    obtain ⟨H, hH⟩ := hhoro g
    obtain ⟨H', hH'⟩ := hhoro 1
    set den : ℝ := (r.den : ℝ) with hden
    have hdpos : 0 < den := by rw [hden]; exact_mod_cast r.den_pos
    set s := min u.im (1 / (den ^ 2 * (|H| + 1))) with hs
    have hspos : 0 < s := lt_min u.im_pos (by positivity)
    set S' := max u.im H' with hS'
    have hlow : (⟨⟨r, s⟩, hspos⟩ : ℍ) ∈ A := by
      have him : H ≤ (g⁻¹ • (⟨⟨r, s⟩, hspos⟩ : ℍ)).im := by
        rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
        have e : Complex.normSq ((((g⁻¹) 1 0 : ℤ) : ℂ) * ((⟨⟨r, s⟩, hspos⟩ : ℍ) : ℂ) +
            (((g⁻¹) 1 1 : ℤ) : ℂ)) = den ^ 2 * s ^ 2 := by
          have hr : (r : ℝ) * den = r.num := by
            rw [hden]; exact_mod_cast Rat.mul_den_eq_num r
          simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hg₀, hg₁,
            Complex.normSq_apply, ← hden]
          linear_combination ((r : ℝ) * den - r.num) * hr
        rw [e]
        change H ≤ s / (den ^ 2 * s ^ 2)
        rw [le_div_iff₀ (by positivity)]
        have h : s * (den ^ 2 * (|H| + 1)) ≤ 1 :=
          (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        have h' : 0 ≤ den ^ 2 * s ^ 2 * (|H| + 1 - H) :=
          mul_nonneg (by positivity) (by linarith [le_abs_self H])
        nlinarith
      simpa using hH _ him
    have hhigh : (⟨⟨r, S'⟩, lt_max_of_lt_left u.im_pos⟩ : ℍ) ∈ A := by
      simpa using hH' ⟨⟨r, S'⟩, lt_max_of_lt_left u.im_pos⟩ (le_max_right _ _)
    exact hA _ _ u hlow hhigh (dist_add_dist_of_re_eq hu hu (min_le_left _ _) (le_max_left _ _))
  -- every point lies on an arc between two of these lines
  refine Set.eq_univ_of_forall fun u => ?_
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show u.re - u.im < u.re by linarith [u.im_pos])
  obtain ⟨r', hr₁', hr₂'⟩ := exists_rat_btwn (show u.re < u.re + u.im by linarith [u.im_pos])
  have hy : 0 < u.im ^ 2 - ((r : ℝ) - u.re) ^ 2 := by nlinarith
  have hy' : 0 < u.im ^ 2 - ((r' : ℝ) - u.re) ^ 2 := by nlinarith
  refine hA ⟨⟨r, √(u.im ^ 2 - ((r : ℝ) - u.re) ^ 2)⟩, Real.sqrt_pos.2 hy⟩
    ⟨⟨r', √(u.im ^ 2 - ((r' : ℝ) - u.re) ^ 2)⟩, Real.sqrt_pos.2 hy'⟩ u
    (hline r _ rfl) (hline r' _ rfl)
    (dist_add_dist_of_semicircle u.im_pos (c := u.re) ?_ ?_ (by ring) hr₂.le hr₁'.le)
  · change ((r : ℝ) - u.re) ^ 2 + √(u.im ^ 2 - ((r : ℝ) - u.re) ^ 2) ^ 2 = u.im ^ 2
    rw [Real.sq_sqrt hy.le]; ring
  · change ((r' : ℝ) - u.re) ^ 2 + √(u.im ^ 2 - ((r' : ℝ) - u.re) ^ 2) ^ 2 = u.im ^ 2
    rw [Real.sq_sqrt hy'.le]; ring

/-- The projection of the upper half-plane onto the sphere with three punctures presents it as
the quotient by the level two group, seen in `SL(2, ℝ)`. -/
theorem isUniformization_sphereProj :
    Teichmuller.IsUniformization (sanov.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))
      (sphereProj : ℍ → _) := by
  refine ⟨(Matrix.SpecialLinearGroup.discreteSpecialLinearGroupIntRangeSL (n := Fin 2)).of_subset
    (Subgroup.map_le_range _ _), isQuotientCoveringMap_sphereProjFun.toIsQuotientMap,
    isCoveringMap_sphereProj.isLocalHomeomorph, fun z w => ?_⟩
  rw [eq_comm, sphereProj_eq_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨_, ⟨γ.1, γ.2, rfl⟩, hγ⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, h⟩
    exact ⟨⟨γ, hγ⟩, h⟩

/-! ### Convex sets invariant under a dilation -/

open Teichmuller (dil dil_zpow dil_smul_coe dil_wandering discreteTopology_of_wandering)

/-- The integral powers of `z ↦ exp (2 π) z`, in coordinates. -/
theorem zpow_dil_smul (n : ℤ) (z : ℍ) :
    ((dil Real.pi ^ n • z : ℍ) : ℂ) = (Real.exp (2 * (n * Real.pi)) : ℂ) * z := by
  rw [dil_zpow, dil_smul_coe]

/-- A non-empty closed convex set that is invariant under `z ↦ exp (2 π) z` and its inverse
contains the imaginary axis. -/
theorem axis_subset_of_dilation {A : Set ℍ} (hcl : IsClosed A)
    (hA : ∀ z w u : ℍ, z ∈ A → w ∈ A → dist z u + dist u w = dist z w → u ∈ A)
    (hne : A.Nonempty) (hinv : ∀ n : ℤ, ∀ z ∈ A, dil Real.pi ^ n • z ∈ A) :
    {z : ℍ | z.re = 0} ⊆ A := by
  have hre : ∀ (n : ℤ) (z : ℍ), (dil Real.pi ^ n • z).re = Real.exp (2 * (n * Real.pi)) * z.re :=
    fun n z => (congrArg Complex.re (zpow_dil_smul n z)).trans (Complex.re_ofReal_mul _ _)
  have him : ∀ (n : ℤ) (z : ℍ), (dil Real.pi ^ n • z).im = Real.exp (2 * (n * Real.pi)) * z.im :=
    fun n z => (congrArg Complex.im (zpow_dil_smul n z)).trans (Complex.im_ofReal_mul _ _)
  -- one point of the axis
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ A, v.re = 0 := by
    obtain ⟨z, hz⟩ := hne
    rcases eq_or_ne z.re 0 with h | h
    · exact ⟨z, hz, h⟩
    set N : ℝ := z.re ^ 2 + z.im ^ 2 with hN
    have hNpos : 0 < N := by have := z.im_pos; positivity
    have hex : ∀ m : ℕ, ∃ u ∈ A,
        u.re = 2 * z.re / (Real.exp (2 * (((m + 1 : ℕ) : ℝ) * Real.pi)) +
          (Real.exp (2 * (((m + 1 : ℕ) : ℝ) * Real.pi)))⁻¹) ∧
        u.re ^ 2 + u.im ^ 2 = N := by
      intro m
      set L := Real.exp (2 * (((m + 1 : ℕ) : ℝ) * Real.pi)) with hL
      have hL1 : 1 < L := Real.one_lt_exp_iff.2 (by positivity)
      have hL0 : 0 < L := by positivity
      have e₁ : ∀ w : ℍ, (dil Real.pi ^ (-(m + 1 : ℕ) : ℤ) • w).re = L⁻¹ * w.re ∧
          (dil Real.pi ^ (-(m + 1 : ℕ) : ℤ) • w).im = L⁻¹ * w.im := fun w => by
        rw [hre, him, hL, ← Real.exp_neg]; push_cast; ring_nf; simp
      have e₂ : ∀ w : ℍ, (dil Real.pi ^ ((m + 1 : ℕ) : ℤ) • w).re = L * w.re ∧
          (dil Real.pi ^ ((m + 1 : ℕ) : ℤ) • w).im = L * w.im := fun w => by
        rw [hre, him, hL]; push_cast; simp
      have hLinv : L * L⁻¹ = 1 := mul_inv_cancel₀ hL0.ne'
      have hLi1 : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
      have hsum : 0 < L + L⁻¹ := by positivity
      have hin : ∀ x : ℝ, 0 ≤ x →
          L⁻¹ * x ≤ 2 * x / (L + L⁻¹) ∧ 2 * x / (L + L⁻¹) ≤ L * x := by
        intro x hx
        rw [le_div_iff₀ hsum, div_le_iff₀ hsum]
        have hi0 : 0 < L⁻¹ := inv_pos.2 hL0
        constructor <;> nlinarith [mul_nonneg hx (sq_nonneg (1 - L⁻¹)),
          mul_nonneg hx (mul_nonneg hi0.le (sub_nonneg.2 hLi1.le)),
          mul_nonneg hx (mul_nonneg hL0.le (sub_nonneg.2 hL1.le))]
      have hzi := hinv (-(m + 1 : ℕ) : ℤ) z hz
      have hzo := hinv ((m + 1 : ℕ) : ℤ) z hz
      rcases lt_or_gt_of_ne h with hneg | hpos
      · obtain ⟨hlo, hhi⟩ := hin (-z.re) (by linarith)
        simp only [mul_neg, neg_div] at hlo hhi
        obtain ⟨u, hu, hb, hsq⟩ := exists_between
          (z := dil Real.pi ^ ((m + 1 : ℕ) : ℤ) • z)
          (w := dil Real.pi ^ (-(m + 1 : ℕ) : ℤ) • z) (x := 2 * z.re / (L + L⁻¹))
          (by rw [(e₁ z).1, (e₂ z).1]; nlinarith)
          (by rw [(e₂ z).1]; linarith)
          (by rw [(e₁ z).1]; linarith)
        refine ⟨u, hA _ _ u hzo hzi hb, hu, ?_⟩
        rw [(e₁ z).1, (e₁ z).2, (e₂ z).1, (e₂ z).2] at hsq
        refine mul_right_cancel₀ (b := L⁻¹ * z.re - L * z.re) (by nlinarith) ?_
        rw [hsq, hN]
        field_simp
        ring
      · obtain ⟨hlo, hhi⟩ := hin z.re hpos.le
        obtain ⟨u, hu, hb, hsq⟩ := exists_between
          (z := dil Real.pi ^ (-(m + 1 : ℕ) : ℤ) • z)
          (w := dil Real.pi ^ ((m + 1 : ℕ) : ℤ) • z) (x := 2 * z.re / (L + L⁻¹))
          (by rw [(e₁ z).1, (e₂ z).1]; nlinarith)
          (by rw [(e₁ z).1]; exact hlo) (by rw [(e₂ z).1]; exact hhi)
        refine ⟨u, hA _ _ u hzi hzo hb, hu, ?_⟩
        rw [(e₁ z).1, (e₁ z).2, (e₂ z).1, (e₂ z).2] at hsq
        refine mul_right_cancel₀ (b := L * z.re - L⁻¹ * z.re) (by nlinarith) ?_
        rw [hsq, hN]
        field_simp
        ring
    choose u huA hure hun using hex
    refine ⟨⟨⟨0, √N⟩, Real.sqrt_pos.2 hNpos⟩, hcl.mem_of_tendsto ?_
      (Filter.Eventually.of_forall (f := Filter.atTop) huA), rfl⟩
    rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
    have hlim : Filter.Tendsto (fun m => (u m).re) Filter.atTop (𝓝 0) := by
      simp only [hure]
      refine Filter.Tendsto.div_atTop tendsto_const_nhds (Filter.tendsto_atTop_add_right_of_le' _ 0
        ?_ (Filter.Eventually.of_forall fun m => by positivity))
      refine Real.tendsto_exp_atTop.comp ?_
      exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        |>.atTop_mul_const Real.pi_pos).const_mul_atTop two_pos
    have hlim' : Filter.Tendsto (fun m => (u m).im) Filter.atTop (𝓝 √N) := by
      have h₁ := (Real.continuous_sqrt.tendsto N).comp
        (show Filter.Tendsto (fun m => N - (u m).re ^ 2) Filter.atTop (𝓝 N) by
          simpa using (hlim.pow 2).const_sub N)
      refine h₁.congr fun m => ?_
      change √(N - (u m).re ^ 2) = (u m).im
      rw [← hun m, add_sub_cancel_left, Real.sqrt_sq (u m).im_pos.le]
    have h₃ := (Complex.equivRealProdCLM.symm.continuous.tendsto (0, √N)).comp
      (hlim.prodMk_nhds hlim')
    convert h₃ using 1
    · funext m; apply Complex.ext <;> simp
    · congr 1
  -- its translates bound segments covering the axis
  intro u hu
  obtain ⟨n, hn⟩ := exists_nat_ge ((|Real.log u.im - Real.log v.im|) / (2 * Real.pi))
  rw [div_le_iff₀ (by positivity)] at hn
  have hb := abs_le.1 hn
  refine hA _ _ u (hinv (-(n : ℤ)) v hv) (hinv (n : ℤ) v hv)
    (dist_add_dist_of_re_eq ?_ ?_ ?_ ?_)
  · rw [hre, hv0, mul_zero]; exact hu
  · rw [hre, hv0, mul_zero]; exact hu
  · rw [him, ← Real.exp_log u.im_pos, ← Real.exp_log v.im_pos, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith
  · rw [him, ← Real.exp_log u.im_pos, ← Real.exp_log v.im_pos, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith

/-- The upper half-plane as the product of the logarithm of the absolute value and the slope. -/
def logPolar : ℍ ≃ₜ ℝ × ℝ where
  toFun z := (Real.log ‖(z : ℂ)‖, z.re / z.im)
  invFun q := ⟨⟨Real.exp q.1 / √(1 + q.2 ^ 2) * q.2, Real.exp q.1 / √(1 + q.2 ^ 2)⟩,
    div_pos (Real.exp_pos _) (by positivity)⟩
  left_inv z := by
    have hi := z.im_pos
    have hnorm : ‖(z : ℂ)‖ = √(1 + (z.re / z.im) ^ 2) * z.im := by
      rw [Complex.norm_def, Complex.normSq_apply, coe_re, coe_im,
        show z.re * z.re + z.im * z.im = (1 + (z.re / z.im) ^ 2) * z.im ^ 2 by field_simp; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hi.le]
    refine UpperHalfPlane.ext_re_im ?_ ?_
    · change Real.exp (Real.log ‖(z : ℂ)‖) / √(1 + (z.re / z.im) ^ 2) * (z.re / z.im) = z.re
      rw [Real.exp_log (norm_pos_iff.2 z.ne_zero), hnorm]
      field_simp
    · change Real.exp (Real.log ‖(z : ℂ)‖) / √(1 + (z.re / z.im) ^ 2) = z.im
      rw [Real.exp_log (norm_pos_iff.2 z.ne_zero), hnorm]
      field_simp
  right_inv q := by
    have hs : 0 < √(1 + q.2 ^ 2) := by positivity
    refine Prod.ext ?_ ?_
    · change Real.log ‖Complex.mk (Real.exp q.1 / √(1 + q.2 ^ 2) * q.2)
        (Real.exp q.1 / √(1 + q.2 ^ 2))‖ = q.1
      rw [Complex.norm_def, Complex.normSq_apply]
      rw [show Real.exp q.1 / √(1 + q.2 ^ 2) * q.2 * (Real.exp q.1 / √(1 + q.2 ^ 2) * q.2) +
          Real.exp q.1 / √(1 + q.2 ^ 2) * (Real.exp q.1 / √(1 + q.2 ^ 2)) = Real.exp q.1 ^ 2 by
        field_simp
        rw [Real.sq_sqrt (by positivity)]
        ring, Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp]
    · change Real.exp q.1 / √(1 + q.2 ^ 2) * q.2 / (Real.exp q.1 / √(1 + q.2 ^ 2)) = q.2
      field_simp
  continuous_toFun :=
    (continuous_coe.norm.log fun z => norm_ne_zero_iff.2 z.ne_zero).prodMk
      (continuous_re.div₀ continuous_im fun z => z.im_ne_zero)
  continuous_invFun := by
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
    have h : Continuous fun q : ℝ × ℝ => Real.exp q.1 / √(1 + q.2 ^ 2) :=
      (Real.continuous_exp.comp continuous_fst).div₀ (by fun_prop) fun q => by positivity
    exact Complex.equivRealProdCLM.symm.continuous.comp ((h.mul continuous_snd).prodMk h)

/-- The projection of the upper half-plane onto the annulus, which reads the logarithm of the
absolute value modulo `2 π` and the slope. -/
def annulusProj (z : ℍ) : Circle × ℝ :=
  (Circle.exp (Real.log ‖(z : ℂ)‖), z.re / z.im)

/-- The projection onto the annulus presents it as the quotient by `z ↦ exp (2 π) z`. -/
theorem isUniformization_annulusProj :
    Teichmuller.IsUniformization (Subgroup.zpowers (dil Real.pi)) annulusProj := by
  have hlh : IsLocalHomeomorph annulusProj :=
    (show IsLocalHomeomorph fun q : ℝ × ℝ => (Circle.exp q.1, q.2) from fun q => by
      obtain ⟨e, he, heq⟩ := isLocalHomeomorph_circleExp q.1
      exact ⟨e.prod (OpenPartialHomeomorph.refl ℝ), ⟨he, trivial⟩, funext fun x =>
        Prod.ext (congrFun heq x.1) rfl⟩).comp logPolar.isLocalHomeomorph
  have hsurj : Function.Surjective annulusProj := fun q => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective q.1
    refine ⟨logPolar.symm (t, q.2), ?_⟩
    have e := logPolar.apply_symm_apply (t, q.2)
    change (Circle.exp (logPolar (logPolar.symm (t, q.2))).1,
      (logPolar (logPolar.symm (t, q.2))).2) = q
    rw [e, ht]
  refine ⟨discreteTopology_of_wandering _ (dil_wandering Real.pi Real.pi_ne_zero),
    hlh.isOpenMap.isQuotientMap hlh.continuous hsurj, hlh, fun z w => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₁.symm
    refine ⟨dil Real.pi ^ k, Subgroup.zpow_mem_zpowers _ k, logPolar.injective ?_⟩
    change (Real.log ‖((dil Real.pi ^ k • z : ℍ) : ℂ)‖, _) = (Real.log ‖(w : ℂ)‖, w.re / w.im)
    rw [zpow_dil_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 z.ne_zero), Real.log_exp]
    refine Prod.ext (by linarith) ?_
    change (dil Real.pi ^ k • z).re / (dil Real.pi ^ k • z).im = w.re / w.im
    rw [← coe_re, ← coe_im, zpow_dil_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
    exact h₂
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) ?_
    · rw [zpow_dil_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 z.ne_zero), Real.log_exp]
      push_cast
      ring
    · change z.re / z.im = (dil Real.pi ^ k • z).re / (dil Real.pi ^ k • z).im
      rw [← coe_re (dil Real.pi ^ k • z), ← coe_im (dil Real.pi ^ k • z), zpow_dil_smul,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
      rfl

/-- The point of the annulus under a point lies on the core circle exactly when the point lies on
the imaginary axis. -/
theorem annulusProj_snd_eq_zero {z : ℍ} : (annulusProj z).2 = 0 ↔ z.re = 0 := by
  simp [annulusProj, z.im_ne_zero]

/-- An isometric line in the imaginary axis is `t ↦ i exp (ε t + a)` with `ε = ±1`. -/
theorem exists_axis_parameter {c : ℝ → ℍ} (hc : Isometry c) (h0 : ∀ t, (c t).re = 0) :
    ∃ ε a : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t, Real.log ‖(c t : ℂ)‖ = ε * t + a := by
  set f : ℝ → ℝ := fun t => Real.log (c t).im with hf
  have hnorm : ∀ t, Real.log ‖(c t : ℂ)‖ = f t := fun t => by
    rw [Complex.norm_def, Complex.normSq_apply, coe_re, coe_im, h0, mul_zero, zero_add,
      Real.sqrt_mul_self (c t).im_pos.le]
  have hd : ∀ s t, |f s - f t| = |s - t| := fun s t => by
    rw [← Real.dist_eq, ← Real.dist_eq, hf, ← dist_of_re_eq ((h0 s).trans (h0 t).symm),
      hc.dist_eq]
  have hsq : ∀ s t, (f s - f t) ^ 2 = (s - t) ^ 2 := fun s t => by
    rw [← sq_abs, hd, sq_abs]
  have hlin : ∀ t, (f t - f 0) * (f 1 - f 0) = t := fun t => by
    linear_combination (1 / 2 : ℝ) * hsq t 0 + (1 / 2 : ℝ) * hsq 1 0 - (1 / 2 : ℝ) * hsq t 1
  have he : (f 1 - f 0) * (f 1 - f 0) = 1 := hlin 1
  refine ⟨f 1 - f 0, f 0, mul_self_eq_one_iff.1 he, fun t => ?_⟩
  rw [hnorm]
  linear_combination (-(f t - f 0)) * he + (f 1 - f 0) * hlin t

/-- The only closed, non-empty subset of the sphere with three punctures over which segments of
the half-plane with both ends over it lie is the whole sphere. -/
theorem sInter_convex_sphereProj :
    ⋂₀ {C : Set (Surface.IdealRealization sphereSide) | IsClosed C ∧ C.Nonempty ∧
      ∀ z w u : ℍ, sphereProj z ∈ C → sphereProj w ∈ C → dist z u + dist u w = dist z w →
        sphereProj u ∈ C} = Set.univ := by
  refine Set.sInter_eq_univ.2 fun C hC => Set.eq_univ_of_forall fun x => ?_
  have hsurj := isQuotientCoveringMap_sphereProjFun.toIsQuotientMap.surjective
  have hA : (sphereProj : ℍ → Surface.IdealRealization sphereSide) ⁻¹' C = Set.univ :=
    eq_univ_of_gammaTwo hC.2.2 (hC.2.1.preimage hsurj) fun γ hγ z hz => by
      have e : sphereProj (γ • z) = sphereProj z := sphereProj_eq_iff.2 ⟨⟨γ, hγ⟩, rfl⟩
      rwa [Set.mem_preimage, e]
  obtain ⟨z, rfl⟩ := hsurj x
  exact Set.eq_univ_iff_forall.1 hA z

/-- The parametrisation of the core circle in the positive direction, from the angle `a`. -/
def coreUp (a : ℝ) : ℝ → Circle × ℝ := fun t => (Circle.exp (t + a), 0)

/-- The parametrisation of the core circle in the negative direction, from the angle `a`. -/
def coreDown (a : ℝ) : ℝ → Circle × ℝ := fun t => (Circle.exp (-t + a), 0)

/-- The intersection of the closed, non-empty subsets of the annulus over which segments of the
half-plane with both ends over them lie is the core circle. -/
theorem sInter_convex_annulusProj :
    ⋂₀ {C : Set (Circle × ℝ) | IsClosed C ∧ C.Nonempty ∧ ∀ z w u : ℍ, annulusProj z ∈ C →
      annulusProj w ∈ C → dist z u + dist u w = dist z w → annulusProj u ∈ C} = {q | q.2 = 0} := by
  refine Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨isClosed_eq continuous_snd
    continuous_const, ⟨(1, 0), rfl⟩, fun z w u hz hw h => ?_⟩) fun q hq C hC => ?_
  · exact annulusProj_snd_eq_zero.2 (re_eq_zero_of_dist_add_dist
      (annulusProj_snd_eq_zero.1 hz) (annulusProj_snd_eq_zero.1 hw) h)
  obtain ⟨Δ, hq', hl, hf⟩ := isUniformization_annulusProj
  obtain ⟨z, rfl⟩ := hq'.surjective q
  exact axis_subset_of_dilation (hC.1.preimage hl.continuous) hC.2.2
    (hC.2.1.preimage hq'.surjective)
    (fun n w hw => by
      rwa [Set.mem_preimage, ← (hf w _).2 ⟨_, Subgroup.zpow_mem_zpowers _ n, rfl⟩])
    (annulusProj_snd_eq_zero.1 hq)

/-- The isometric lines of the half-plane over the frontier of the core circle give its
parametrisations in the two directions. -/
theorem lines_over_core_circle :
    {γ : ℝ → Circle × ℝ | ∃ c : ℝ → ℍ, Isometry c ∧ γ = annulusProj ∘ c ∧
      Set.range γ ⊆ frontier {q : Circle × ℝ | q.2 = 0}} =
      Set.range coreUp ∪ Set.range coreDown := by
  have hfr : frontier {q : Circle × ℝ | q.2 = 0} = {q | q.2 = 0} := by
    have e : {q : Circle × ℝ | q.2 = 0} = Set.univ ×ˢ {0} := by ext; simp
    rw [e, frontier_univ_prod_eq, frontier, closure_singleton, interior_singleton, Set.sdiff_empty]
  have hax : ∀ t : ℝ, annulusProj ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩ = (Circle.exp t, 0) :=
    fun t => Prod.ext (congrArg Circle.exp (by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [Real.sqrt_mul_self (Real.exp_pos t).le])) (zero_div _)
  ext γ
  simp only [Set.mem_ofPred_eq, hfr]
  constructor
  · rintro ⟨c, hc, rfl, hr⟩
    have h0 : ∀ t, (c t).re = 0 := fun t => annulusProj_snd_eq_zero.1 (hr (Set.mem_range_self t))
    obtain ⟨ε, a, hε, hεa⟩ := exists_axis_parameter hc h0
    have e : annulusProj ∘ c = fun t => (Circle.exp (ε * t + a), 0) :=
      funext fun t => Prod.ext (congrArg Circle.exp (hεa t)) (hr (Set.mem_range_self t))
    rcases hε with rfl | rfl
    · exact Or.inl ⟨a, e ▸ funext fun t => by simp only [coreUp, one_mul]⟩
    · exact Or.inr ⟨a, e ▸ funext fun t => by simp only [coreDown, neg_one_mul]⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · refine ⟨fun t => ⟨⟨0, Real.exp (t + a)⟩, Real.exp_pos _⟩,
        (isometry_vertical_line 0).comp (Isometry.of_dist_eq fun s t => dist_add_right s t a),
        funext fun t => (hax _).symm, ?_⟩
      rintro _ ⟨t, rfl⟩; rfl
    · refine ⟨fun t => ⟨⟨0, Real.exp (-t + a)⟩, Real.exp_pos _⟩,
        (isometry_vertical_line 0).comp (Isometry.of_dist_eq fun s t =>
          (dist_add_right _ _ a).trans (dist_neg_neg s t)),
        funext fun t => (hax _).symm, ?_⟩
      rintro _ ⟨t, rfl⟩; rfl

/-- The two directions of the core circle differ. -/
theorem coreUp_ne_coreDown (a b : ℝ) : coreUp a ≠ coreDown b := by
  intro h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (congrFun h 0))
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (congrFun h 1))
  have h2 : (2 : ℝ) = (n - m : ℤ) * (2 * Real.pi) := by push_cast; linarith
  rcases le_or_gt (n - m) 0 with hle | hgt
  · have : ((n - m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by exact_mod_cast hgt
    nlinarith [Real.two_le_pi]

/-- No self-map of the annulus homotopic to the identity reverses the core circle. -/
theorem false_of_isotopy_reversing (H : C(unitInterval × (Circle × ℝ), Circle × ℝ)) (a : ℝ)
    (h₀ : ∀ t : ℝ, (H (0, (Circle.exp t, 0))).1 = Circle.exp (-t + a))
    (h₁ : ∀ q, H (1, q) = q) : False := by
  set G : C(unitInterval × ℝ, Circle) :=
    ⟨fun q => (H (q.1, (Circle.exp q.2, 0))).1, by fun_prop⟩ with hG
  set f : C(ℝ, ℝ) := ⟨fun t => -t + a, by fun_prop⟩ with hf
  have hG0 : ∀ t, G (0, t) = Circle.exp (f t) := h₀
  set L := Circle.isCoveringMap_exp.liftHomotopy G f hG0
  have hL : ∀ q, Circle.exp (L q) = G q := fun q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G f hG0) q
  have hconst : ∀ {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (F : X → ℝ),
      Continuous F → (∀ x, ∃ k : ℤ, F x = k * (2 * Real.pi)) → ∀ x y, F x = F y := by
    intro X _ _ F hF hk x y
    choose k hk using hk
    have hkc : Continuous k := by
      refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
      have : Continuous fun x => F x / (2 * Real.pi) := hF.div_const _
      refine this.congr fun x => ?_
      rw [hk x, mul_div_cancel_right₀ _ (by positivity)]
      rfl
    rw [hk x, hk y, PreconnectedSpace.constant ‹_› hkc (x := x) (y := y)]
  have hshift := hconst (fun s : unitInterval => L (s, 2 * Real.pi) - L (s, 0))
    (by fun_prop) (fun s => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (L (s, 2 * Real.pi)) =
        Circle.exp (L (s, 0)) by rw [hL, hL]; simp [hG, Circle.exp_two_pi])
      exact ⟨m, by rw [hm]; ring⟩) 0 1
  have hend := hconst (fun t : ℝ => L (1, t) - t) (by fun_prop) (fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (L (1, t)) = Circle.exp t by
      rw [hL]; simp [hG, h₁])
    exact ⟨m, by rw [hm]; ring⟩) (2 * Real.pi) 0
  have hL0 : ∀ t, L (0, t) = -t + a := Circle.isCoveringMap_exp.liftHomotopy_zero G f hG0
  simp only [hL0] at hshift
  simp only [sub_zero] at hend
  linarith [Real.pi_pos]

end PlaneConvexity

end Hyperbolic

end
