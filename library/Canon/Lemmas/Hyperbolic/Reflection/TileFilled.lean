/-
The ideal vertices inside the domain of a class of forgotten planes.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileDomain

/-!
# Filling the ideal vertices of forgotten classes

Four planes orthogonal in cyclic order, opposite ones not orthogonal, are tangent in pairs at one
ideal point. Their open caps cover a punctured neighbourhood of it. If the four planes are
forgotten, this point is missing from the union of the caps; the filled domain of a class contains
these corners, is open, and lies between the domain and its closure.

## Main results

* `Hyperbolic.Wall.exists_idealValue_eq_zero_of_square`: the ideal vertex of a square.
* `Hyperbolic.Wall.eventually_mem_cap_of_square`: the four caps around it.
* `Hyperbolic.RightAngledWalls.filledDomain`: the filled domain, with
  `IsForgottenClass.mem_tileStab_of_filled` and `IsForgottenClass.isPreconnected_filledDomain`.
-/

open Filter Topology Set Complex ComplexConjugate
open scoped OnePoint

noncomputable section

namespace Hyperbolic

namespace Wall

/-- The sum of two planes of product at most `-1` positive at a point: its leading and constant
coefficients are nonnegative and dominate the middle one. -/
private theorem add_coeff {u v : Wall} (h : u.inner v ≤ -1) {o : UpperHalfSpace}
    (hu : 0 < u.value o) (hv : 0 < v.value o) :
    normSq (u.b + v.b) = (u.a + v.a) * (u.d + v.d) + 2 * (1 + u.inner v) ∧
      0 ≤ u.a + v.a ∧ 0 ≤ u.d + v.d ∧ 0 < (u.a + v.a) + (u.d + v.d) := by
  have hu' := u.normal
  have hv' := v.normal
  have e : normSq (u.b + v.b) = (u.a + v.a) * (u.d + v.d) + 2 * (1 + u.inner v) := by
    simp only [inner, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im] at hu' hv' ⊢
    linear_combination hu' + hv'
  have hpos := mul_pos o.t_pos (add_pos hu hv)
  rw [mul_add, mul_value, mul_value] at hpos
  set A := u.a + v.a with hA
  set D := u.d + v.d with hD
  have hB : normSq (u.b + v.b) ≤ A * D := by linarith
  have key : A * (u.boundaryValue o.z + u.a * o.t ^ 2 + (v.boundaryValue o.z + v.a * o.t ^ 2)) =
      normSq ((A : ℂ) * o.z + (u.b + v.b)) + (A * o.t) ^ 2 + (A * D - normSq (u.b + v.b)) := by
    simp only [hA, hD, boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re,
      conj_im, ofReal_re, ofReal_im, ofReal_add]
    ring
  refine ⟨e, ?_⟩
  rcases lt_trichotomy A 0 with hA' | hA' | hA'
  · nlinarith [mul_neg_of_neg_of_pos hA' hpos, normSq_nonneg ((A : ℂ) * o.z + (u.b + v.b)),
      sq_nonneg (A * o.t)]
  · have hB0 : u.b + v.b = 0 :=
      normSq_eq_zero.1 (le_antisymm (by simpa [hA'] using hB) (normSq_nonneg _))
    have hre : u.b.re + v.b.re = 0 := by simpa using congrArg Complex.re hB0
    have him : u.b.im + v.b.im = 0 := by simpa using congrArg Complex.im hB0
    have hDe : u.boundaryValue o.z + u.a * o.t ^ 2 + (v.boundaryValue o.z + v.a * o.t ^ 2) = D := by
      simp only [boundaryValue, normSq_apply, mul_re, conj_re, conj_im]
      linear_combination (o.z.re * o.z.re + o.z.im * o.z.im + o.t ^ 2) * hA' +
        2 * o.z.re * hre + 2 * o.z.im * him
    rw [hDe] at hpos
    exact ⟨hA'.ge, hpos.le, by linarith⟩
  · have hD' : 0 ≤ D := nonneg_of_mul_nonneg_right ((normSq_nonneg _).trans hB) hA'
    exact ⟨hA'.le, hD', add_pos_of_pos_of_nonneg hA' hD'⟩

/-- **The ideal vertex of a square.** Four planes positive at a point, orthogonal in cyclic order
and with opposite products at most `-1`, have opposite products `-1` and a common ideal point. -/
theorem exists_idealValue_eq_zero_of_square {u v u' v' : Wall} (huv : u.inner v = 0)
    (hvu' : v.inner u' = 0) (hu'v' : u'.inner v' = 0) (hv'u : v'.inner u = 0)
    (hu : u.inner u' ≤ -1) (hv : v.inner v' ≤ -1) {o : UpperHalfSpace} (h₁ : 0 < u.value o)
    (h₂ : 0 < v.value o) (h₃ : 0 < u'.value o) (h₄ : 0 < v'.value o) :
    u.inner u' = -1 ∧ v.inner v' = -1 ∧ ∃ w, u.idealValue w = 0 ∧ v.idealValue w = 0 ∧
      u'.idealValue w = 0 ∧ v'.idealValue w = 0 := by
  obtain ⟨e, hA, hD, hAD⟩ := add_coeff hu h₁ h₃
  obtain ⟨e', hA', hD', hAD'⟩ := add_coeff hv h₂ h₄
  set A := u.a + u'.a with hAdef
  set D := u.d + u'.d with hDdef
  set A' := v.a + v'.a with hA'def
  set D' := v.d + v'.d with hD'def
  set B := u.b + u'.b with hBdef
  set B' := v.b + v'.b with hB'def
  have horth : 2 * (conj B * B').re = A * D' + A' * D := by
    simp only [inner, hAdef, hDdef, hA'def, hD'def, hBdef, hB'def, mul_re, add_re, add_im,
      conj_re, conj_im] at huv hvu' hu'v' hv'u ⊢
    linear_combination 2 * huv + 2 * hvu' + 2 * hu'v' + 2 * hv'u
  have hex : ∀ {A D A' D' : ℝ} {B B' : ℂ} {c c' : ℝ}, normSq B = A * D + 2 * (1 + c) →
      normSq B' = A' * D' + 2 * (1 + c') → 0 ≤ A → 0 ≤ D → 0 < A + D → 0 ≤ A' → 0 ≤ D' →
      0 < A' + D' → c ≤ -1 → c' ≤ -1 → 2 * (conj B * B').re = A * D' + A' * D →
      normSq B = A * D := by
    intro A D A' D' B B' c c' e e' hA hD hAD hA' hD' hAD' hc hc' horth
    rcases hA.eq_or_lt with rfl | hA0
    · have h := normSq_nonneg B
      linarith
    refine le_antisymm (by linarith) (not_lt.1 fun hlt => ?_)
    rcases hA'.eq_or_lt with rfl | hA'0
    · have hB' : B' = 0 := normSq_eq_zero.1 (le_antisymm (by linarith) (normSq_nonneg _))
      rw [hB', mul_zero, zero_re, mul_zero, zero_mul, add_zero] at horth
      rcases mul_eq_zero.1 horth.symm with h | h <;> linarith
    have h := normSq_nonneg ((A' : ℂ) * B - (A : ℂ) * B')
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re,
      ofReal_im] at h e e' horth hlt
    have h1 : A ^ 2 * (B'.re * B'.re + B'.im * B'.im - A' * D') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) (by linarith)
    have h2 : A' ^ 2 * (B.re * B.re + B.im * B.im - A * D) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hA'0 2) (by linarith)
    nlinarith [h, h1, h2, congrArg (A * A' * ·) horth]
  have hB : normSq B = A * D := hex e e' hA hD hAD hA' hD' hAD' hu hv horth
  have hB' : normSq B' = A' * D' := by
    refine hex e' e hA' hD' hAD' hA hD hAD hv hu ?_
    simp only [mul_re, conj_re, conj_im] at horth ⊢
    linear_combination horth
  have hc : u.inner u' = -1 := by linarith
  refine ⟨hc, by linarith, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, ∀ x : Wall, x.inner u + x.inner u' = 0 → x.idealValue w = 0 := by
    rcases hA.eq_or_lt with hA0 | hA0
    · refine ⟨∞, fun x hx => ?_⟩
      have hB0 : B = 0 := normSq_eq_zero.1 (by rw [hB, ← hA0, zero_mul])
      have hre : u.b.re + u'.b.re = 0 := by simpa [hBdef] using congrArg Complex.re hB0
      have him : u.b.im + u'.b.im = 0 := by simpa [hBdef] using congrArg Complex.im hB0
      have h : x.a * D = 0 := by
        simp only [inner, mul_re, conj_re, conj_im] at hx
        rw [hDdef]
        linear_combination -2 * hx + 2 * x.b.re * hre + 2 * x.b.im * him + x.d * hA0 + x.d * hAdef
      exact (mul_eq_zero.1 h).resolve_right (by linarith)
    · refine ⟨((-B / A : ℂ) : OnePoint ℂ), fun x hx => ?_⟩
      have h : x.a * normSq B - 2 * A * (conj x.b * B).re + x.d * A ^ 2 = 0 := by
        simp only [inner, mul_re, conj_re, conj_im] at hx ⊢
        rw [hB]
        simp only [hBdef, hAdef, hDdef, add_re, add_im]
        linear_combination -2 * (u.a + u'.a) * hx
      rw [idealValue_coe, boundaryValue]
      simp only [normSq_apply, neg_re, neg_im, mul_re, conj_re, conj_im, div_ofReal_re,
        div_ofReal_im] at h ⊢
      field_simp
      linear_combination h
  refine ⟨w, hw u ?_, hw v ?_, hw u' ?_, hw v' ?_⟩
  · rw [inner_self, hc, add_neg_cancel]
  · rw [hvu', inner_comm, huv, add_zero]
  · rw [inner_self, inner_comm u' u, hc, neg_add_cancel]
  · rw [hv'u, inner_comm, hu'v', add_zero]

/-- Of two orthogonal unit directions and their opposites, one makes an obtuse angle of cosine at
most `-1/2` with a given vector. -/
private theorem exists_direction {g k : ℂ} (hg : normSq g = 1) (hk : normSq k = 1)
    (hgk : (conj g * k).re = 0) (h : ℂ) :
    ‖h‖ ≤ 2 * |(conj g * h).re| ∨ ‖h‖ ≤ 2 * |(conj k * h).re| := by
  have e : (conj g * h).re ^ 2 + (conj k * h).re ^ 2 = ‖h‖ ^ 2 := by
    rw [← normSq_eq_norm_sq]
    simp only [normSq_apply, mul_re, conj_re, conj_im] at hg hk hgk ⊢
    set l := g.re * k.im - g.im * k.re with hl
    have h2 : l ^ 2 = 1 := by
      linear_combination (k.re * k.re + k.im * k.im) * hg + hk -
        (g.re * k.re + g.im * k.im) * hgk
    have hre : k.re = -l * g.im := by
      linear_combination -k.re * hg + g.re * hgk
    have him : k.im = l * g.re := by
      linear_combination -k.im * hg + g.im * hgk
    rw [hre, him]
    linear_combination (-h.re * g.im + h.im * g.re) ^ 2 * h2 +
      (h.re * h.re + h.im * h.im) * hg
  by_contra hc
  push Not at hc
  nlinarith [sq_abs (conj g * h).re, sq_abs (conj k * h).re, abs_nonneg (conj g * h).re,
    abs_nonneg (conj k * h).re, norm_nonneg h]

/-- **The caps around an ideal vertex.** Two pairs of tangent planes, orthogonal to each other,
through one ideal point: their open caps cover a punctured neighbourhood of it. -/
theorem eventually_mem_cap_of_square {u v u' v' : Wall} {w : OnePoint ℂ} (huv : u.inner v = 0)
    (hu : u.inner u' = -1) (hv : v.inner v' = -1) (h₁ : u.idealValue w = 0)
    (h₂ : v.idealValue w = 0) (h₃ : u'.idealValue w = 0) (h₄ : v'.idealValue w = 0) :
    ∀ᶠ x in 𝓝[≠] w, x ∈ u.cap ∨ x ∈ v.cap ∨ x ∈ u'.cap ∨ x ∈ v'.cap := by
  induction w using OnePoint.rec with
  | infty =>
    simp only [idealValue_infty] at h₁ h₂ h₃ h₄
    have hn : ∀ x : Wall, x.a = 0 → normSq x.b = 1 := fun x hx => by
      have := x.normal
      rwa [hx, zero_mul, sub_zero] at this
    have hopp : ∀ x y : Wall, x.a = 0 → y.a = 0 → x.inner y = -1 → y.b = -x.b := by
      intro x y hx hy hxy
      rw [eq_neg_iff_add_eq_zero, ← normSq_eq_zero]
      have := hn x hx
      have := hn y hy
      simp only [inner, hx, hy, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im] at *
      linarith
    have horth : (conj u.b * v.b).re = 0 := by simpa [inner, h₁, h₂] using huv
    have hbu := hopp u u' h₁ h₃ hu
    have hbv := hopp v v' h₂ h₄ hv
    set M := |u.d| + |v.d| + |u'.d| + |v'.d|
    have hval : ∀ x : Wall, x.a = 0 → ∀ z : ℂ, |x.d| ≤ M → 2 * (conj x.b * z).re + M < 0 →
        ((z : ℂ) : OnePoint ℂ) ∈ x.cap := fun x hx z hxd h => by
      show x.boundaryValue z < 0
      rw [boundaryValue, hx, zero_mul, zero_add]
      linarith [le_abs_self x.d]
    rw [OnePoint.nhdsNE_infty_eq, eventually_map, coclosedCompact_eq_cocompact]
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop M] with x hx
    have hle : |u.d| ≤ M ∧ |v.d| ≤ M ∧ |u'.d| ≤ M ∧ |v'.d| ≤ M := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [M] <;>
        linarith [abs_nonneg u.d, abs_nonneg v.d, abs_nonneg u'.d, abs_nonneg v'.d]
    have hru : (conj u'.b * x).re = -(conj u.b * x).re := by rw [hbu, map_neg, neg_mul, neg_re]
    have hrv : (conj v'.b * x).re = -(conj v.b * x).re := by rw [hbv, map_neg, neg_mul, neg_re]
    rcases exists_direction (hn u h₁) (hn v h₂) horth x with h | h
    · rcases abs_cases (conj u.b * x).re with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
      · exact .inr (.inr (.inl (hval u' h₃ x hle.2.2.1 (by linarith))))
      · exact .inl (hval u h₁ x hle.1 (by linarith))
    · rcases abs_cases (conj v.b * x).re with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
      · exact .inr (.inr (.inr (hval v' h₄ x hle.2.2.2 (by linarith))))
      · exact .inr (.inl (hval v h₂ x hle.2.1 (by linarith)))
  | coe z =>
    simp only [idealValue_coe] at h₁ h₂ h₃ h₄
    set g : Wall → ℂ := fun x => x.b + x.a * z with hg
    have hinner : ∀ x y : Wall, x.boundaryValue z = 0 → y.boundaryValue z = 0 →
        (conj (g x) * g y).re = x.inner y := by
      intro x y hx hy
      simp only [hg, inner, boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re,
        conj_im, ofReal_re, ofReal_im] at hx hy ⊢
      linear_combination (y.a / 2) * hx + (x.a / 2) * hy
    have hn : ∀ x : Wall, x.boundaryValue z = 0 → normSq (g x) = 1 := fun x hx => by
      rw [← inner_self x, ← hinner x x hx hx, normSq_apply, mul_re, conj_re, conj_im]
      ring
    have hopp : ∀ x y : Wall, x.boundaryValue z = 0 → y.boundaryValue z = 0 →
        x.inner y = -1 → g y = -g x := by
      intro x y hx hy hxy
      rw [eq_neg_iff_add_eq_zero, ← normSq_eq_zero]
      rw [← hinner x y hx hy] at hxy
      have := hn x hx
      have := hn y hy
      simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im] at *
      linarith
    set M := |u.a| + |v.a| + |u'.a| + |v'.a|
    have hle : |u.a| ≤ M ∧ |v.a| ≤ M ∧ |u'.a| ≤ M ∧ |v'.a| ≤ M := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [M] <;>
        linarith [abs_nonneg u.a, abs_nonneg v.a, abs_nonneg u'.a, abs_nonneg v'.a]
    have hball : ∀ᶠ x in 𝓝[≠] z, x ≠ z ∧ M * ‖x - z‖ < 1 := by
      refine eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds ?_)
      exact (Continuous.tendsto' (by fun_prop) z 0 (by simp)).eventually_lt_const one_pos
    rw [OnePoint.nhdsWithin_coe, eventually_map,
      show ((↑) : ℂ → OnePoint ℂ) ⁻¹' {(z : OnePoint ℂ)}ᶜ = {z}ᶜ by ext; simp]
    filter_upwards [hball] with x hx
    have hval : ∀ y : Wall, y.boundaryValue z = 0 → |y.a| ≤ M →
        2 * (conj (g y) * (x - z)).re + ‖x - z‖ ≤ 0 → ((x : ℂ) : OnePoint ℂ) ∈ y.cap := by
      intro y hy hya h
      show y.boundaryValue x < 0
      have e : y.boundaryValue x =
          2 * (conj (g y) * (x - z)).re + y.a * ‖x - z‖ ^ 2 := by
        rw [← normSq_eq_norm_sq]
        simp only [hg, boundaryValue, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re,
          mul_im, conj_re, conj_im, ofReal_re, ofReal_im] at hy ⊢
        linear_combination hy
      have hpos : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.1)
      have h' : y.a * ‖x - z‖ < 1 :=
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hya) hpos.le).trans_lt hx.2
      nlinarith
    have hru : (conj (g u') * (x - z)).re = -(conj (g u) * (x - z)).re := by
      rw [hopp u u' h₁ h₃ hu, map_neg, neg_mul, neg_re]
    have hrv : (conj (g v') * (x - z)).re = -(conj (g v) * (x - z)).re := by
      rw [hopp v v' h₂ h₄ hv, map_neg, neg_mul, neg_re]
    rcases exists_direction (hn u h₁) (hn v h₂) ((hinner u v h₁ h₂).trans huv) (x - z) with h | h
    · rcases abs_cases (conj (g u) * (x - z)).re with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
      · exact .inr (.inr (.inl (hval u' h₃ hle.2.2.1 (by linarith))))
      · exact .inl (hval u h₁ hle.1 (by linarith))
    · rcases abs_cases (conj (g v) * (x - z)).re with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
      · exact .inr (.inr (.inr (hval v' h₄ hle.2.2.2 (by linarith))))
      · exact .inr (.inl (hval v h₂ hle.2.1 (by linarith)))

end Wall

namespace RightAngledWalls

variable {ι : Type*} (P : RightAngledWalls ι)

/-- The ideal vertices of the squares of a set of planes: planes orthogonal in cyclic order with
opposite ones not orthogonal. -/
def corners (A : Set ι) : Set (OnePoint ℂ) :=
  {w | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
    ((P.wall a).inner (P.wall b) = 0 ∧ (P.wall b).inner (P.wall c) = 0 ∧
      (P.wall c).inner (P.wall d) = 0 ∧ (P.wall d).inner (P.wall a) = 0 ∧
      (P.wall a).inner (P.wall c) ≤ -1 ∧ (P.wall b).inner (P.wall d) ≤ -1) ∧
    (P.wall a).idealValue w = 0 ∧ (P.wall b).idealValue w = 0 ∧
      (P.wall c).idealValue w = 0 ∧ (P.wall d).idealValue w = 0}

/-- The filled domain of a class: the translates of its caps and corners under its group. -/
def filledDomain (K A : Set ι) (πA : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    Set (OnePoint ℂ) :=
  ⋃ g ∈ P.tileStab K A πA, sphereMap g '' (P.caps A ∪ P.corners A)

variable {P} {K A B : Set ι} {πA πB : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Every square of a set has a corner. -/
theorem exists_mem_corners {a b c d : ι} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : (P.wall a).inner (P.wall b) = 0) (hbc : (P.wall b).inner (P.wall c) = 0)
    (hcd : (P.wall c).inner (P.wall d) = 0) (hda : (P.wall d).inner (P.wall a) = 0)
    (hac : (P.wall a).inner (P.wall c) ≤ -1) (hbd : (P.wall b).inner (P.wall d) ≤ -1) :
    ∃ w ∈ P.corners A, (P.wall a).idealValue w = 0 ∧ (P.wall b).idealValue w = 0 ∧
      (P.wall c).idealValue w = 0 ∧ (P.wall d).idealValue w = 0 := by
  obtain ⟨-, -, w, hw⟩ := Wall.exists_idealValue_eq_zero_of_square hab hbc hcd hda hac hbd
    (P.value_base_pos a) (P.value_base_pos b) (P.value_base_pos c) (P.value_base_pos d)
  exact ⟨w, ⟨a, ha, b, hb, c, hc, d, hd, ⟨hab, hbc, hcd, hda, hac, hbd⟩, hw⟩, hw⟩

/-- Near a corner the caps cover everything else. -/
theorem eventually_mem_caps_of_mem_corners {w : OnePoint ℂ} (hw : w ∈ P.corners A) :
    ∀ᶠ x in 𝓝[≠] w, x ∈ P.caps A := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, ⟨hab, hbc, hcd, hda, hac, hbd⟩, h₁, h₂, h₃, h₄⟩ := hw
  obtain ⟨hac', hbd', -⟩ := Wall.exists_idealValue_eq_zero_of_square hab hbc hcd hda hac hbd
    (P.value_base_pos a) (P.value_base_pos b) (P.value_base_pos c) (P.value_base_pos d)
  filter_upwards [Wall.eventually_mem_cap_of_square hab hac' hbd' h₁ h₂ h₃ h₄] with x hx
  rcases hx with h | h | h | h
  exacts [mem_iUnion₂.2 ⟨a, ha, h⟩, mem_iUnion₂.2 ⟨b, hb, h⟩, mem_iUnion₂.2 ⟨c, hc, h⟩,
    mem_iUnion₂.2 ⟨d, hd, h⟩]

/-- The caps together with the corners form an open set. -/
theorem isOpen_caps_union_corners : IsOpen (P.caps A ∪ P.corners A) := by
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  rcases hw with hw | hw
  · exact mem_of_superset ((isOpen_biUnion fun i _ => (P.wall i).isOpen_cap).mem_nhds hw)
      subset_union_left
  · rw [← nhdsNE_sup_pure, mem_sup]
    exact ⟨(eventually_mem_caps_of_mem_corners hw).mono fun _ => .inl, .inr hw⟩

/-- The filled domain is open. -/
theorem isOpen_filledDomain : IsOpen (P.filledDomain K A πA) := by
  refine isOpen_biUnion fun g _ => ?_
  rw [sphereMap_image_eq_preimage]
  exact isOpen_caps_union_corners.preimage (continuous_sphereMap _)

/-- The filled domain contains the domain. -/
theorem tileDomain_subset_filledDomain : P.tileDomain K A πA ⊆ P.filledDomain K A πA :=
  iUnion₂_mono fun _ _ => image_mono subset_union_left

/-- The filled domain lies in the closure of the domain. -/
theorem filledDomain_subset_closure : P.filledDomain K A πA ⊆ closure (P.tileDomain K A πA) := by
  refine iUnion₂_subset fun g hg => ?_
  refine (image_mono (union_subset subset_closure fun w hw => ?_)).trans
    ((image_closure_subset_closure_image (continuous_sphereMap g)).trans
      (closure_mono (subset_biUnion_of_mem (u := fun h => sphereMap h '' P.caps A) hg)))
  exact mem_closure_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (eventually_mem_caps_of_mem_corners hw)

/-- The group of a class maps its filled domain onto itself. -/
theorem sphereMap_image_filledDomain {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ P.tileStab K A πA) :
    sphereMap g '' P.filledDomain K A πA = P.filledDomain K A πA := by
  have key : ∀ g ∈ P.tileStab K A πA,
      sphereMap g '' P.filledDomain K A πA ⊆ P.filledDomain K A πA := by
    rintro g hg _ ⟨x, hx, rfl⟩
    obtain ⟨h, hh, c, hc, rfl⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨g * h, mul_mem hg hh, c, hc, sphereMap_mul g h c⟩
  refine (key g hg).antisymm fun x hx => ?_
  exact ⟨_, key g⁻¹ (inv_mem hg) (mem_image_of_mem _ hx), sphereMap_apply_inv g x⟩

/-- Open sets moved to meet each other still do when restricted to dense parts. -/
theorem nonempty_inter_tileDomain_of_filled {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : (sphereMap g '' P.filledDomain K A πA ∩ P.filledDomain K B πB).Nonempty) :
    (sphereMap g '' P.tileDomain K A πA ∩ P.tileDomain K B πB).Nonempty := by
  have hopen : ∀ {S : Set (OnePoint ℂ)}, IsOpen S → IsOpen (sphereMap g '' S) := fun hS => by
    rw [sphereMap_image_eq_preimage]
    exact hS.preimage (continuous_sphereMap _)
  obtain ⟨x, hx, hxB⟩ := h
  obtain ⟨y, hy, hyB⟩ := mem_closure_iff.1 (image_closure_subset_closure_image
    (continuous_sphereMap g) (image_mono filledDomain_subset_closure hx)) _ isOpen_filledDomain hxB
  obtain ⟨z, hz, hzA⟩ := mem_closure_iff.1 (filledDomain_subset_closure hy) _
    (hopen isOpen_tileDomain) hyB
  exact ⟨z, hz, hzA⟩

namespace IsForgottenClass

variable {π : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hA : P.IsForgottenClass π K A πA)
include hA

/-- The elements moving one filled domain to meet another. -/
theorem exists_eq_mul_of_filled (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π) (hB : P.IsForgottenClass π K B πB)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ π ⊔ (P.restrict K).group)
    (hne : (sphereMap g '' P.filledDomain K A πA ∩ P.filledDomain K B πB).Nonempty) :
    ∃ a ∈ π, ∃ i ∈ A, ∃ j ∈ B, (∀ p, (P.wall j).value (a p) = (P.wall i).value p) ∧
      ∃ h ∈ P.tileStab K A πA, ∃ h' ∈ P.tileStab K B πB, g = h' * a * h :=
  hA.exists_eq_mul hP hπ hK hB hg (nonempty_inter_tileDomain_of_filled hne)

/-- **Precise invariance of the filled domain.** -/
theorem mem_tileStab_of_filled (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ π ⊔ (P.restrict K).group)
    (hne : (sphereMap g '' P.filledDomain K A πA ∩ P.filledDomain K A πA).Nonempty) :
    g ∈ P.tileStab K A πA :=
  hA.mem_tileStab hP hπ hK hg (nonempty_inter_tileDomain_of_filled hne)

/-- The filled domain of a linked class is connected. -/
theorem isPreconnected_filledDomain (hπ : P.IsPermutedBy π)
    (hlink : ∀ i ∈ A, ∀ j ∈ A,
      Relation.ReflTransGen (fun a b => (P.wall a).inner (P.wall b) = 0 ∧ a ∈ A) i j) :
    IsPreconnected (P.filledDomain K A πA) :=
  (hA.isPreconnected_tileDomain hπ hlink).subset_closure tileDomain_subset_filledDomain
    filledDomain_subset_closure

end IsForgottenClass

end RightAngledWalls

end Hyperbolic
