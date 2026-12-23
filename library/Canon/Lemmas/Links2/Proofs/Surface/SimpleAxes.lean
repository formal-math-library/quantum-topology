/-
Crossing axes, simple axes and avoided arcs: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Surface.Axis
import Canon.Lemmas.Surface.CurveGraph.ArcsAvoid
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Hyperbolic
import Canon.Published2.SimpleGeodesic
import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Crossing and simple axes

The proofs on the curve graphs of punctured surfaces treat the closed geodesics of a quotient of the
upper half-plane by integral quadratic forms: the form of a matrix in `SL(2, ℤ)` vanishes at the
ends of its axis, and its signs at the cusps say on which sides of the axis they lie.  The official
notions speak about the axes themselves.

## Main results

* `Published2.Links.Axis.axisForm_eq`: the form is the homogenised fixed-point polynomial.
* `Published2.Links.Axis.axesCross_iff`: the axes of two hyperbolic matrices cross in both senses.
* `Published2.Links.Axis.isSimpleHyperbolic_iff`: the simple hyperbolic matrices are the same.
* `Published2.Links.Axis.arcAvoids_iff`: an arc between cusps avoids a closed geodesic in both
  senses.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular Matrix.SpecialLinearGroup UpperHalfPlane
open Published2.HyperbolicAxis Published2.SimpleGeodesic

namespace Published2.Links.Axis

variable {Γ : Subgroup SL(2, ℤ)} {γ δ : SL(2, ℤ)} {x y : Cusp} {z : ℍ}

/-- **The form of a matrix is its homogenised fixed-point polynomial**, for every matrix in
`SL(2, ℤ)` and every integral vector. -/
theorem axisForm_eq (γ : SL(2, ℤ)) (v : ℤ × ℤ) :
    Surface.axisForm γ v = MvPolynomial.eval ![v.1, v.2]
      ((Matrix.GeneralLinearGroup.fixpointPolynomial (γ : GL (Fin 2) ℤ)).homogenize 2) := by
  rw [Surface.axisForm_eq, Matrix.GeneralLinearGroup.fixpointPolynomial, Polynomial.homogenize_sub,
    Polynomial.homogenize_add, Polynomial.homogenize_C_mul, Polynomial.homogenize_C_mul,
    Polynomial.homogenize_X_pow le_rfl, Polynomial.homogenize_X two_ne_zero,
    Polynomial.homogenize_C]
  simp [sub_eq_add_neg]

/-! ### Geodesics that meet -/

section Meet

variable {p q r p' q' r' : ℝ}

variable (p q r p' q' r') in
/-- The resultant of the quadratic forms with the coefficients `p`, `q`, `r` and `p'`, `q'`,
`r'`. -/
def resultant : ℝ :=
  (p * r' - p' * r) ^ 2 - (p * q' - p' * q) * (q * r' - q' * r)

/-- Two geodesics meet if the resultant of their equations is negative. -/
theorem exists_of_resultant_neg (h : resultant p q r p' q' r' < 0) : ∃ z : ℍ,
    p * Complex.normSq z + q * z.re + r = 0 ∧ p' * Complex.normSq z + q' * z.re + r' = 0 := by
  rw [resultant, sub_neg] at h
  have hD : p * q' - p' * q ≠ 0 := by
    intro hD
    rw [hD, zero_mul] at h
    exact (sq_nonneg _).not_gt h
  obtain ⟨x, hx⟩ : ∃ x, (p * q' - p' * q) * x = p' * r - p * r' := ⟨_, mul_div_cancel₀ _ hD⟩
  obtain ⟨n, hn⟩ : ∃ n, (p * q' - p' * q) * n = q * r' - q' * r := ⟨_, mul_div_cancel₀ _ hD⟩
  have hxn : 0 < n - x ^ 2 := by
    refine pos_of_mul_pos_right ?_ (sq_nonneg (p * q' - p' * q))
    linear_combination h - (p * q' - p' * q) * hn + ((p * q' - p' * q) * x + p' * r - p * r') * hx
  refine ⟨⟨⟨x, √(n - x ^ 2)⟩, Real.sqrt_pos.2 hxn⟩, ?_⟩
  have hz : Complex.normSq ⟨x, √(n - x ^ 2)⟩ = n := by
    rw [Complex.normSq_mk, Real.mul_self_sqrt hxn.le]
    ring
  constructor <;> refine (mul_eq_zero_iff_left hD).1 ?_ <;> rw [hz] <;>
    change _ * (_ + _ * x + _) = 0
  · linear_combination p * hn + q * hx
  · linear_combination p' * hn + q' * hx

/-- The real part of a common point of two geodesics, and the resultant of their equations. -/
theorem resultant_eq (h : p * Complex.normSq z + q * z.re + r = 0)
    (h' : p' * Complex.normSq z + q' * z.re + r' = 0) :
    (p * q' - p' * q) * z.re = p' * r - p * r' ∧
      resultant p q r p' q' r' = -((p * q' - p' * q) * z.im) ^ 2 := by
  have h1 : (p * q' - p' * q) * z.re = p' * r - p * r' := by linear_combination p * h' - p' * h
  refine ⟨h1, ?_⟩
  have h2 : (p * q' - p' * q) * (z.re * z.re + z.im * z.im) = q * r' - q' * r := by
    change (_ : ℝ) * (z.1.re * z.1.re + z.1.im * z.1.im) = _
    rw [← Complex.normSq_apply]
    linear_combination q' * h - q * h'
  rw [resultant, ← h2]
  linear_combination (p * r' - p' * r - (p * q' - p' * q) * z.re) * h1

/-- A geodesic that is a half-circle has two points with different real parts. -/
theorem exists_re_ne (hp : p ≠ 0) (hz : p * Complex.normSq z + q * z.re + r = 0) :
    ∃ w w' : ℍ, p * Complex.normSq w + q * w.re + r = 0 ∧
      p * Complex.normSq w' + q * w'.re + r = 0 ∧ w.re ≠ w'.re := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * p * m = -q := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hp)⟩
  have hpos : 0 < (z.re - m) ^ 2 + z.im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos z.im_pos 2)
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ, 0 < ρ ∧ ρ ^ 2 = (z.re - m) ^ 2 + z.im ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  rw [Complex.normSq_apply] at hz
  change _ * (z.re * z.re + z.im * z.im) + _ + _ = 0 at hz
  refine ⟨⟨⟨m, ρ⟩, hρ⟩, ⟨⟨m + 3 / 5 * ρ, 4 / 5 * ρ⟩, by positivity⟩, ?_, ?_, ?_⟩
  · change p * Complex.normSq ⟨_, _⟩ + q * m + r = 0
    rw [Complex.normSq_mk]
    linear_combination hz + p * hρ2 + (m - z.re) * hm
  · change p * Complex.normSq ⟨_, _⟩ + q * (m + 3 / 5 * ρ) + r = 0
    rw [Complex.normSq_mk]
    linear_combination hz + p * hρ2 + (m - z.re + 3 / 5 * ρ) * hm
  · change m ≠ m + 3 / 5 * ρ
    linarith

end Meet

/-! ### Axes -/

/-- The equation of the axis. -/
theorem mem_axis_iff : z ∈ axis (mapGL ℝ γ) ↔
    γ 1 0 * Complex.normSq z + (γ 1 1 - γ 0 0) * z.re + -(γ 0 1 : ℝ) = 0 := by
  rw [← axisSet_eq, ← sub_eq_add_neg]
  rfl

/-- Commuting hyperbolic matrices have one axis. -/
theorem axis_eq_of_commute (hγ : 2 < |γ 0 0 + γ 1 1|) (hδ : 2 < |δ 0 0 + δ 1 1|)
    (h : Commute γ δ) : axis (mapGL ℝ γ) = axis (mapGL ℝ δ) := by
  obtain ⟨h1, h2⟩ := Surface.entries_of_commute h
  have h1 : (γ 0 1 * δ 1 0 : ℝ) = δ 0 1 * γ 1 0 := by exact_mod_cast h1
  have h2 : (γ 1 0 * (δ 0 0 - δ 1 1) : ℝ) = δ 1 0 * (γ 0 0 - γ 1 1) := by exact_mod_cast h2
  have hγ : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Surface.offDiag_ne_zero hγ).1
  have hδ : (δ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Surface.offDiag_ne_zero hδ).1
  ext z
  rw [mem_axis_iff, mem_axis_iff, ← mul_eq_zero_iff_left hδ, ← mul_eq_zero_iff_left hγ (b := _ + _)]
  refine Eq.congr ?_ rfl
  linear_combination z.re * h2 - h1

/-- **Crossing axes agree** for all hyperbolic matrices in `SL(2, ℤ)`: the ends of the axes separate
each other exactly when the axes are different geodesics with a common point. -/
theorem axesCross_iff (hγ : 2 < |γ 0 0 + γ 1 1|) (hδ : 2 < |δ 0 0 + δ 1 1|) :
    Surface.AxesCross γ δ ↔ AxesCross (mapGL ℝ γ) (mapGL ℝ δ) := by
  constructor
  · intro h
    have h : resultant (γ 1 0) (γ 1 1 - γ 0 0) (-γ 0 1) (δ 1 0) (δ 1 1 - δ 0 0) (-δ 0 1) < 0 := by
      have h : ((Surface.axisResultant γ δ : ℤ) : ℝ) < 0 := Int.cast_lt_zero.2 h
      simpa [Surface.axisResultant, resultant] using h
    obtain ⟨z, hz, hz'⟩ := exists_of_resultant_neg h
    refine ⟨fun he ↦ ?_, z, mem_axis_iff.2 hz, mem_axis_iff.2 hz'⟩
    obtain ⟨w, w', hw, hw', hne⟩ :=
      exists_re_ne (Int.cast_ne_zero.2 (Surface.offDiag_ne_zero hγ).1) hz
    have h1 := (resultant_eq hw (mem_axis_iff.1 (he ▸ mem_axis_iff.2 hw))).1
    have h2 := (resultant_eq hw' (mem_axis_iff.1 (he ▸ mem_axis_iff.2 hw'))).1
    have hD : (γ 1 0 * (δ 1 1 - δ 0 0) - δ 1 0 * (γ 1 1 - γ 0 0) : ℝ) = 0 :=
      (mul_eq_zero.1 (by linear_combination h1 - h2)).resolve_right (sub_ne_zero.2 hne)
    rw [resultant, hD, zero_mul, sub_zero] at h
    exact (sq_nonneg _).not_gt h
  · rintro ⟨hne, z, hz, hz'⟩
    rw [← axisSet_eq] at hz hz'
    exact (Surface.commute_or_axesCross_of_mem_axisSet (Surface.offDiag_ne_zero hγ).1 hz
      hz').resolve_left fun h ↦ hne (axis_eq_of_commute hγ hδ h)

/-- A matrix is hyperbolic exactly when its trace is greater than `2` in absolute value. -/
theorem isHyperbolic_iff : (mapGL ℝ γ).IsHyperbolic ↔ 2 < |γ 0 0 + γ 1 1| := by
  have hd : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast Surface.det_entries γ
  have h : (mapGL ℝ γ).val.discr = ((γ 0 0 : ℝ) + γ 1 1) ^ 2 - 4 := by
    rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simpa using hd
  change 0 < (mapGL ℝ γ).val.discr ↔ _
  rw [h, sub_pos, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two]
  exact_mod_cast Iff.rfl

private theorem forall_mem_map {p : GL (Fin 2) ℝ → Prop} :
    (∀ g ∈ Γ.map (mapGL ℝ), p g) ↔ ∀ k ∈ Γ, p (mapGL ℝ k) :=
  Set.forall_mem_image

/-- **Simple hyperbolic matrices agree** for every group of matrices in `SL(2, ℤ)`. -/
theorem isSimpleHyperbolic_iff :
    Surface.IsSimpleHyperbolic Γ γ ↔ IsSimple (Γ.map (mapGL ℝ)) (mapGL ℝ γ) := by
  refine and_congr (Subgroup.mem_map_iff_mem mapGL_injective).symm ?_
  rw [isHyperbolic_iff, forall_mem_map]
  refine and_congr_right fun hγ ↦ forall₂_congr fun k _ ↦ not_congr ?_
  rw [axesCross_iff hγ (Surface.trace_conj k γ ▸ hγ), map_mul, map_mul, map_inv]

/-! ### Arcs between cusps -/

/-- The point of a cusp on the boundary of the upper half-plane. -/
def boundaryPoint : Cusp → OnePoint ℝ :=
  WithTop.recTopCoe OnePoint.infty fun r : ℚ ↦ OnePoint.some (r : ℝ)

/-- The equation of the geodesic between two cusps. -/
theorem mem_line_iff : z ∈ line (boundaryPoint x) (boundaryPoint y) ↔
    (vec x).2 * (vec y).2 * Complex.normSq z +
      -((vec x).1 * (vec y).2 + (vec x).2 * (vec y).1 : ℝ) * z.re + (vec x).1 * (vec y).1 = 0 := by
  have hd (r : ℚ) : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  have hr (r : ℚ) : (r.num : ℝ) = r.den * r := by
    rw [mul_comm]
    exact_mod_cast (Rat.mul_den_eq_num r).symm
  have key (r : ℚ) : z.re = r ↔ -(r.den : ℝ) * z.re + r.num = 0 := by
    rw [hr, ← sub_eq_zero, ← mul_eq_zero_iff_left (neg_ne_zero.2 (hd r))]
    refine Eq.congr ?_ rfl
    ring
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => simp [vec_infty, show boundaryPoint infty = OnePoint.infty from rfl, line]
    | hv s =>
      refine (key s).trans ?_
      simp [vec_infty, vec_ofRat]
  | hv r =>
    induction y using cusp_cases with
    | hp =>
      refine (key r).trans ?_
      simp [vec_infty, vec_ofRat]
    | hv s =>
      change Complex.normSq z - (r + s) * z.re + r * s = 0 ↔ _
      rw [← mul_eq_zero_iff_left (mul_ne_zero (hd r) (hd s)), vec_ofRat, vec_ofRat, hr, hr]
      refine Eq.congr ?_ rfl
      push_cast
      ring

/-- Two cusps lie on the same side of an axis exactly when the geodesic between them does not meet
the axis. -/
theorem sameSide_iff (hγ : 2 < |γ 0 0 + γ 1 1|) : Surface.SameSide γ x y ↔
    Disjoint (axis (mapGL ℝ γ)) (line (boundaryPoint x) (boundaryPoint y)) := by
  have hres : ((Surface.axisForm γ (vec x) * Surface.axisForm γ (vec y) : ℤ) : ℝ) =
      resultant (γ 1 0) (γ 1 1 - γ 0 0) (-γ 0 1) ((vec x).2 * (vec y).2)
        (-((vec x).1 * (vec y).2 + (vec x).2 * (vec y).1)) ((vec x).1 * (vec y).1) := by
    rw [Surface.axisForm_eq, Surface.axisForm_eq, resultant]
    push_cast
    ring
  constructor
  · intro h
    refine Set.disjoint_left.2 fun z hz hz' ↦ (Int.cast_pos (R := ℝ).2 h).not_ge ?_
    rw [hres, (resultant_eq (mem_axis_iff.1 hz) (mem_line_iff.1 hz')).2]
    exact neg_nonpos.2 (sq_nonneg _)
  · intro h
    by_contra hxy
    obtain ⟨z, hz, hz'⟩ := exists_of_resultant_neg
      (hres ▸ Int.cast_lt_zero.2 ((Surface.not_sameSide_iff hγ).1 hxy))
    exact Set.disjoint_left.1 h (mem_axis_iff.2 hz) (mem_line_iff.2 hz')

/-- **Arcs that avoid a closed geodesic agree** for every group of matrices in `SL(2, ℤ)`: the arc
`q` avoids the class `c` of axes in the sense of the proofs exactly when, for any lift `s` of the
arc and any matrix `γ` of the class, the closed geodesic of `γ` avoids in the official sense the arc
below the geodesic with the ends of `s`. -/
theorem arcAvoids_iff {c : Surface.AxisClass Γ} (hγ : Surface.IsAxisOf γ c)
    {q : ArcOrbit Cusp (Surface.deckGroup Γ)} {s : Cusp × Cusp} (hs : IsLift s q) :
    Surface.ArcAvoids q c ↔
      AvoidsArc (Γ.map (mapGL ℝ)) (mapGL ℝ γ) (boundaryPoint s.1) (boundaryPoint s.2) := by
  have h1 : Surface.ArcAvoids q c ↔ ∀ δ, Surface.IsAxisOf δ c → Surface.SameSide δ s.1 s.2 := by
    simpa [Surface.Unseparated] using Surface.arcAvoids_iff_unseparated (S := {c}) hs
  have h2 {k : SL(2, ℤ)} (hk : k ∈ Γ) : Surface.SameSide (k * γ * k⁻¹) s.1 s.2 ↔
      Disjoint (axis (mapGL ℝ k * mapGL ℝ γ * (mapGL ℝ k)⁻¹))
        (line (boundaryPoint s.1) (boundaryPoint s.2)) := by
    rw [sameSide_iff (hγ.conj hk).hyperbolic, map_mul, map_mul, map_inv]
  rw [h1, AvoidsArc, forall_mem_map]
  refine ⟨fun h k hk ↦ (h2 hk).1 (h _ (hγ.conj hk)), fun h δ hδ ↦ ?_⟩
  obtain ⟨-, k, hk, hc⟩ := (Surface.isAxisOf_iff hγ).1 hδ
  exact (Surface.sameSide_congr (hγ.conj hk).hyperbolic hδ.hyperbolic hc _ _).1
    ((h2 hk).2 (h k hk))

end Published2.Links.Axis
