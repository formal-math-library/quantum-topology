import Canon.Lemmas.Manifold3.Brieskorn.WeightedNormalize
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SeifertBlocks.CuspModel
import Canon.Manifold3.Brieskorn

/-!
# A monomial section over the plane without two points

The circle acts on the surface `z₀^p₀ + z₁^p₁ + z₂^p₂ = 0` with the weights `W i`, the products of
the two other exponents. If `∑ u i W i = 1`, the three monomials `ζ^(n 1 j) (1 - ζ)^(n 2 j)`, `n i j
= (δ i j - u i W i) / p j`, times roots of `-1` and `1`, are a section over `ζ ∈ ℂ ∖ {0, 1}`. At the
cusp `i`, in the coordinate `conj w ^ p i e^(i W i t)`, the section becomes, after a scaling, the
map `FurtherProofs.DInvariant.Manifold3.coreMap`, which extends to `w = 0`.

## Main definitions

* `FurtherProofs.DInvariant.Manifold3.brieskornWeight`,
  `FurtherProofs.DInvariant.Manifold3.endExponent`,
  `FurtherProofs.DInvariant.Manifold3.coreTwist`
* `FurtherProofs.DInvariant.Manifold3.brieskornSection`,
  `FurtherProofs.DInvariant.Manifold3.endFactor`, `FurtherProofs.DInvariant.Manifold3.coreMap`
  -/

open Complex Set Metric

open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

/-- The weight of the `i`-th coordinate: the product of the two other exponents. -/
def brieskornWeight (p : Fin 3 → ℕ) (i : Fin 3) : ℕ := p (i + 1) * p (i + 2)

variable {p : Fin 3 → ℕ} {u : Fin 3 → ℤ}

/-- Each weight times its exponent is the product of the exponents. -/
theorem brieskornWeight_mul (p : Fin 3 → ℕ) (i : Fin 3) :
    brieskornWeight p i * p i = ∏ j, p j := by
  fin_cases i <;> simp [brieskornWeight, Fin.prod_univ_three] <;> ring

/-- The weights are positive. -/
theorem brieskornWeight_pos (hp : ∀ i, 0 < p i) (i : Fin 3) : 0 < brieskornWeight p i :=
  Nat.mul_pos (hp _) (hp _)

/-- The weights of pairwise coprime exponents have no common factor. -/
theorem exists_sum_mul_brieskornWeight (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j)) :
    ∃ u : Fin 3 → ℤ, ∑ i, u i * brieskornWeight p i = 1 := by
  obtain ⟨x, v, hxv⟩ := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.mul_right
    (hcop (show (2 : Fin 3) ≠ 0 by decide)) (hcop (show (2 : Fin 3) ≠ 1 by decide)))
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 (hcop (show (1 : Fin 3) ≠ 0 by decide))
  push_cast at hxv
  refine ⟨![x * s, x * t, v], ?_⟩
  simp [Fin.sum_univ_three, brieskornWeight]
  linear_combination hxv + x * (p 2 : ℤ) * hst

/-- The exponent of the `j`-th monomial at the cusp `i`. -/
def endExponent (p : Fin 3 → ℕ) (u : Fin 3 → ℤ) (i j : Fin 3) : ℤ :=
  ((if i = j then 1 else 0) - u i * brieskornWeight p i) / p j

/-- The winding of the `j`-th coordinate along the exceptional orbit `i`. -/
def coreTwist (p : Fin 3 → ℕ) (u : Fin 3 → ℤ) (i j : Fin 3) : ℤ :=
  brieskornWeight p j * endExponent p u i i - endExponent p u i j * brieskornWeight p i

variable (hu : ∑ i, u i * brieskornWeight p i = 1)

include hu in
/-- The exponents are integers. -/
theorem endExponent_mul (i j : Fin 3) :
    endExponent p u i j * p j = (if i = j then 1 else 0) - u i * brieskornWeight p i := by
  refine Int.ediv_mul_cancel ?_
  simp only [Fin.sum_univ_three, brieskornWeight] at hu
  fin_cases i <;> fin_cases j <;> simp [brieskornWeight]
  · exact ⟨u 1 * p 2 + u 2 * p 1, by simp at hu; linear_combination -hu⟩
  · exact ⟨u 0 * p 2, by ring⟩
  · exact ⟨u 0 * p 1, by ring⟩
  · exact ⟨u 1 * p 2, by ring⟩
  · exact ⟨u 0 * p 2 + u 2 * p 0, by simp at hu; linear_combination -hu⟩
  · exact ⟨u 1 * p 0, by ring⟩
  · exact ⟨u 2 * p 1, by ring⟩
  · exact ⟨u 2 * p 0, by ring⟩
  · exact ⟨u 0 * p 1 + u 1 * p 0, by simp at hu; linear_combination -hu⟩

variable (hp : ∀ i, 0 < p i)

include hu hp in
/-- The exponents at the three cusps of one monomial add up to zero. -/
theorem sum_endExponent (j : Fin 3) : ∑ i, endExponent p u i j = 0 := by
  refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (hp j).ne' : (p j : ℤ) ≠ 0) ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => endExponent_mul hu i j,
    Finset.sum_sub_distrib, hu, zero_mul]
  simp

include hu hp in
/-- The exponent at the cusp `i` times the multiplicity of the cusp. -/
theorem endExponent_mul_multiplicity (i j : Fin 3) :
    endExponent p u i j * p i = (if i = j then 1 else 0) - u i * brieskornWeight p j := by
  have hP : (brieskornWeight p i * p i : ℤ) = brieskornWeight p j * p j := by
    exact_mod_cast (brieskornWeight_mul p i).trans (brieskornWeight_mul p j).symm
  refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (hp j).ne' : (p j : ℤ) ≠ 0) ?_
  rw [mul_right_comm, endExponent_mul hu]
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl]
  · simp only [if_neg h]
    linear_combination -u i * hP

include hu in
/-- The twist times the exponent. -/
theorem coreTwist_mul (i j : Fin 3) :
    coreTwist p u i j * p j = if i = j then 0 else (brieskornWeight p i : ℤ) := by
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl, coreTwist]
    ring
  · rw [if_neg h, coreTwist, sub_mul, mul_right_comm _ _ (p j : ℤ), mul_right_comm _ _ (p j : ℤ),
      endExponent_mul hu, if_neg h]
    have hP : (brieskornWeight p i * p i : ℤ) = brieskornWeight p j * p j := by
      exact_mod_cast (brieskornWeight_mul p i).trans (brieskornWeight_mul p j).symm
    have := endExponent_mul hu i i
    rw [if_pos rfl] at this
    linear_combination (-endExponent p u i i) * hP + (brieskornWeight p i : ℤ) * this

include hu hp in
/-- The twists along the orbit `i` are the two other exponents. -/
theorem coreTwist_succ (i : Fin 3) :
    coreTwist p u i (i + 1) = p (i + 2) ∧ coreTwist p u i (i + 2) = p (i + 1) := by
  constructor
  · refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (hp (i + 1)).ne' : (p (i + 1) : ℤ) ≠ 0) ?_
    rw [coreTwist_mul hu, if_neg (by revert i; decide), brieskornWeight]
    push_cast
    ring
  · refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (hp (i + 2)).ne' : (p (i + 2) : ℤ) ≠ 0) ?_
    rw [coreTwist_mul hu, if_neg (by revert i; decide), brieskornWeight]
    push_cast
    ring

/-- The root that the `j`-th monomial carries: its `p j`-th power is `-1` for `j = 0`, else `1`. -/
def sectionRoot (p : Fin 3 → ℕ) : Fin 3 → ℂ :=
  ![cexp (Real.pi * I / p 0), 1, 1]

/-- **The section** over the plane without `0` and `1`. -/
def brieskornSection (p : Fin 3 → ℕ) (u : Fin 3 → ℤ) (ζ : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j =>
    sectionRoot p j * ζ ^ endExponent p u 1 j * (1 - ζ) ^ endExponent p u 2 j

/-- At the cusp `i`, `cusp i ξ` is a power of `ξ` times this factor. -/
def endFirst (i : Fin 3) (ξ : ℂ) : ℂ := ![4, 1 / 4, 1 + ξ / 4] i

/-- At the cusp `i`, `1 - cusp i ξ` is a power of `ξ` times this factor. -/
def endSecond (i : Fin 3) (ξ : ℂ) : ℂ := ![ξ - 4, 1 - ξ / 4, -1 / 4] i

/-- The regular factor of the `j`-th monomial at the cusp `i`. -/
def endFactor (p : Fin 3 → ℕ) (u : Fin 3 → ℤ) (i j : Fin 3) (ξ : ℂ) : ℂ :=
  sectionRoot p j * endFirst i ξ ^ endExponent p u 1 j * endSecond i ξ ^ endExponent p u 2 j

/-- The coordinate of the cusp `i` on the solid torus around the orbit. -/
def coreCoord (p : Fin 3 → ℕ) (i : Fin 3) (x : ℝ × ℂ) : ℂ :=
  conj x.2 ^ p i * cexp ((brieskornWeight p i : ℂ) * x.1 * I)

/-- The scaled section on the solid torus around the exceptional orbit `i`. -/
def coreMap (p : Fin 3 → ℕ) (u : Fin 3 → ℤ) (i : Fin 3) (x : ℝ × ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j => cexp (-(coreTwist p u i j : ℂ) * x.1 * I) *
    (if i = j then conj x.2 else 1) * endFactor p u i j (coreCoord p i x)

/-- The coordinates of the section: the root times the two end factors of `ζ` and `1 - ζ`. -/
@[simp] theorem brieskornSection_apply (ζ : ℂ) (j : Fin 3) :
    brieskornSection p u ζ j =
      sectionRoot p j * ζ ^ endExponent p u 1 j * (1 - ζ) ^ endExponent p u 2 j := rfl

/-- The coordinates of the map around the `i`-th core. -/
@[simp] theorem coreMap_apply (i j : Fin 3) (x : ℝ × ℂ) :
    coreMap p u i x j = cexp (-(coreTwist p u i j : ℂ) * x.1 * I) *
      (if i = j then conj x.2 else 1) * endFactor p u i j (coreCoord p i x) := rfl

/-- The roots are nonzero. -/
theorem sectionRoot_ne_zero (p : Fin 3 → ℕ) (j : Fin 3) : sectionRoot p j ≠ 0 := by
  fin_cases j <;> simp [sectionRoot, Complex.exp_ne_zero]

include hp in
/-- The powers of the roots. -/
theorem sectionRoot_pow (j : Fin 3) : sectionRoot p j ^ p j = ![-1, 1, 1] j := by
  fin_cases j <;> simp [sectionRoot]
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (hp 0).ne'),
    Complex.exp_pi_mul_I]

/-- The monomials are nonzero off `0` and `1`. -/
theorem brieskornSection_ne_zero {ζ : ℂ} (hζ : ζ ∈ ({0, 1}ᶜ : Set ℂ)) (j : Fin 3) :
    brieskornSection p u ζ j ≠ 0 := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hζ
  rw [brieskornSection_apply]
  exact mul_ne_zero (mul_ne_zero (sectionRoot_ne_zero p j) (zpow_ne_zero _ hζ.1))
    (zpow_ne_zero _ (sub_ne_zero.2 (Ne.symm hζ.2)))

include hu hp in
/-- The powers of the monomials are proportional to `-1`, `ζ`, `1 - ζ`. -/
theorem brieskornSection_pow {ζ : ℂ} (hζ : ζ ∈ ({0, 1}ᶜ : Set ℂ)) (j : Fin 3) :
    brieskornSection p u ζ j ^ p j =
      ζ ^ (-(u 1 * brieskornWeight p 1)) * (1 - ζ) ^ (-(u 2 * brieskornWeight p 2)) *
        ![-1, ζ, 1 - ζ] j := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hζ
  rw [brieskornSection_apply, mul_pow, mul_pow, sectionRoot_pow hp, ← zpow_natCast (ζ ^ _),
    ← zpow_natCast ((1 - ζ) ^ _), ← zpow_mul, ← zpow_mul, endExponent_mul hu,
    endExponent_mul hu, sub_eq_neg_add, sub_eq_neg_add _ (u 2 * _),
    zpow_add₀ hζ.1, zpow_add₀ (sub_ne_zero.2 (Ne.symm hζ.2))]
  fin_cases j <;> simp <;> ring

include hu hp in
/-- The section lies on the surface. -/
theorem sum_brieskornSection_pow {ζ : ℂ} (hζ : ζ ∈ ({0, 1}ᶜ : Set ℂ)) :
    ∑ j, brieskornSection p u ζ j ^ p j = 0 := by
  simp only [brieskornSection_pow hu hp hζ, ← Finset.mul_sum]
  simp [Fin.sum_univ_three]

/-- The factors are nonzero in the disc of radius `4`. -/
theorem endFirst_ne_zero (i : Fin 3) {ξ : ℂ} (hξ : ‖ξ‖ < 4) :
    endFirst i ξ ≠ 0 ∧ endSecond i ξ ≠ 0 := by
  have h : ∀ c : ℂ, ‖c‖ = 4 → ξ ≠ c := fun c hc he => by rw [he, hc] at hξ; exact hξ.false
  fin_cases i <;> simp [endFirst, endSecond]
  · exact fun h' => h 4 (by simp) (sub_eq_zero.1 h')
  · exact fun h' => h 4 (by simp) (by linear_combination -4 * h')
  · exact fun h' => h (-4) (by simp) (by linear_combination 4 * h')

/-- The regular factors are nonzero. -/
theorem endFactor_ne_zero (i j : Fin 3) {ξ : ℂ} (hξ : ‖ξ‖ < 4) : endFactor p u i j ξ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sectionRoot_ne_zero p j) (zpow_ne_zero _ (endFirst_ne_zero i hξ).1))
    (zpow_ne_zero _ (endFirst_ne_zero i hξ).2)

/-- The regular factors are holomorphic. -/
theorem contDiffAt_endFactor (i j : Fin 3) {ξ : ℂ} (hξ : ‖ξ‖ < 4) :
    ContDiffAt ℂ ∞ (endFactor p u i j) ξ := by
  have hz : ∀ (n : ℤ) {z : ℂ}, z ≠ 0 → ContDiffAt ℂ ∞ (fun y : ℂ => y ^ n) z := fun n z hz =>
    (analyticAt_id.zpow hz).contDiffAt
  have h1 : ContDiff ℂ ∞ (endFirst i) := by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const.add (contDiff_id.div_const 4)
  have h2 : ContDiff ℂ ∞ (endSecond i) := by
    fin_cases i
    · exact contDiff_id.sub contDiff_const
    · exact contDiff_const.sub (contDiff_id.div_const 4)
    · exact contDiff_const
  exact (contDiffAt_const.mul ((hz _ (endFirst_ne_zero i hξ).1).comp ξ h1.contDiffAt)).mul
    ((hz _ (endFirst_ne_zero i hξ).2).comp ξ h2.contDiffAt)

include hu hp in
/-- **The section at a cusp.** -/
theorem brieskornSection_cusp (i j : Fin 3) {ξ : ℂ} (h0 : ξ ≠ 0) :
    brieskornSection p u (SeifertBlocks.cusp i ξ) j =
      ξ ^ endExponent p u i j * endFactor p u i j ξ := by
  have hs := sum_endExponent hu hp j
  rw [Fin.sum_univ_three] at hs
  rw [brieskornSection_apply, endFactor]
  fin_cases i <;>
    simp [SeifertBlocks.cusp, endFirst, endSecond]
  · rw [one_sub_div h0, div_zpow, div_zpow,
      show endExponent p u 0 j = -endExponent p u 1 j + -endExponent p u 2 j by linarith,
      zpow_add₀ h0, zpow_neg, zpow_neg]
    ring
  · rw [div_zpow]
    ring
  · rw [show -(ξ / 4) = ξ * (-1 / 4 : ℂ) by ring, mul_zpow]
    ring

include hu hp in
/-- The scaled section on a solid torus lies on the surface. -/
theorem sum_coreMap_pow (i : Fin 3) {x : ℝ × ℂ} (hx : ‖coreCoord p i x‖ < 4) :
    ∑ j, coreMap p u i x j ^ p j = 0 := by
  obtain ⟨t, w⟩ := x
  set ξ := coreCoord p i (t, w) with hξ
  obtain ⟨h1, h2⟩ := endFirst_ne_zero i hx
  have hterm : ∀ j, coreMap p u i (t, w) j ^ p j =
      cexp (-(brieskornWeight p i : ℂ) * t * I) * (endFirst i ξ ^ (-(u 1 * brieskornWeight p 1)) *
        endSecond i ξ ^ (-(u 2 * brieskornWeight p 2))) *
        ((if i = j then ξ else 1) * ![-1, endFirst i ξ, endSecond i ξ] j) := by
    intro j
    have he : cexp (-(coreTwist p u i j : ℂ) * t * I) ^ p j =
        if i = j then 1 else cexp (-(brieskornWeight p i : ℂ) * t * I) := by
      rw [← Complex.exp_nat_mul]
      have := congrArg (Int.cast : ℤ → ℂ) (coreTwist_mul hu i j)
      push_cast at this
      split_ifs with hij
      · rw [if_pos hij] at this
        rw [show (p j : ℂ) * (-(coreTwist p u i j : ℂ) * t * I) = 0 by
          linear_combination (-(t : ℂ) * I) * this, Complex.exp_zero]
      · rw [if_neg hij] at this
        congr 1
        linear_combination (-(t : ℂ) * I) * this
    rw [coreMap_apply, ← hξ, mul_pow, mul_pow, he, endFactor, mul_pow, mul_pow,
      sectionRoot_pow hp, ← zpow_natCast (endFirst i ξ ^ _), ← zpow_natCast (endSecond i ξ ^ _),
      ← zpow_mul, ← zpow_mul, endExponent_mul hu, endExponent_mul hu, sub_eq_neg_add,
      sub_eq_neg_add _ (u 2 * _), zpow_add₀ h1, zpow_add₀ h2]
    rcases eq_or_ne i j with rfl | hij
    · have hw : conj w ^ p i = cexp (-(brieskornWeight p i : ℂ) * t * I) * ξ := by
        rw [hξ, coreCoord, mul_left_comm, ← Complex.exp_add]
        simp
      simp only [if_pos, hw, one_mul]
      fin_cases i <;> simp <;> ring
    · simp only [if_neg hij, one_pow, one_mul]
      fin_cases j <;> simp <;> ring
  simp only [hterm, ← Finset.mul_sum, Fin.sum_univ_three]
  fin_cases i <;> simp [endFirst, endSecond] <;> ring_nf <;> simp

/-- On the solid torus the coordinates other than the `i`-th do not vanish. -/
theorem coreMap_ne_zero (i : Fin 3) {x : ℝ × ℂ} (hx : ‖coreCoord p i x‖ < 4) {j : Fin 3}
    (hij : i ≠ j) : coreMap p u i x j ≠ 0 := by
  rw [coreMap_apply, if_neg hij, mul_one]
  exact mul_ne_zero (Complex.exp_ne_zero _) (endFactor_ne_zero i j hx)

include hu hp in
/-- **The section on a punctured solid torus** is a real scaling of
`FurtherProofs.DInvariant.Manifold3.coreMap`. -/
theorem weightScale_brieskornSection_cusp (i : Fin 3) (t r θ : ℝ) :
    weightScale (brieskornWeight p)
        ((((-u i : ℤ) : ℝ) * θ + ((-endExponent p u i i : ℤ) : ℝ) * t : ℝ) * I)
        (brieskornSection p u (SeifertBlocks.cusp i (cexp (((p i * r : ℝ) : ℂ) -
          (((p i : ℝ) * θ + ((-(brieskornWeight p i : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * I)))) =
      weightScale (brieskornWeight p) ((-(u i : ℝ) * r : ℝ) : ℂ)
        (coreMap p u i (t, cexp ((r : ℂ) + (θ : ℂ) * I))) := by
  set ξ := cexp (((p i * r : ℝ) : ℂ) -
    (((p i : ℝ) * θ + ((-(brieskornWeight p i : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * I) with hξ
  have hconj : conj (cexp ((r : ℂ) + (θ : ℂ) * I)) = cexp ((r : ℂ) - (θ : ℂ) * I) := by
    rw [← Complex.exp_conj]
    simp [sub_eq_add_neg]
  have hc : coreCoord p i (t, cexp ((r : ℂ) + (θ : ℂ) * I)) = ξ := by
    rw [coreCoord, hconj, ← Complex.exp_nat_mul, ← Complex.exp_add, hξ]
    congr 1
    push_cast
    ring
  ext j
  rw [weightScale_apply, weightScale_apply, brieskornSection_cusp hu hp i j (Complex.exp_ne_zero _),
    coreMap_apply, hc, hconj]
  have hδ : (if i = j then cexp ((r : ℂ) - (θ : ℂ) * I) else 1) =
      cexp ((((if i = j then 1 else 0 : ℤ)) : ℂ) * ((r : ℂ) - (θ : ℂ) * I)) := by
    split_ifs <;> simp
  have hn := congrArg (Int.cast : ℤ → ℂ) (endExponent_mul_multiplicity hu hp i j)
  rw [hδ, hξ, ← Complex.exp_int_mul]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [coreTwist]
  push_cast at hn ⊢
  linear_combination ((r : ℂ) - (θ : ℂ) * I) * hn

include hp in
/-- The outward vector is a multiple of the generator of the scalings. -/
theorem brieskornOutward_eq_weightMul (z : EuclideanSpace ℂ (Fin 3)) :
    brieskornOutward p z = ((∏ j, p j : ℕ) : ℝ)⁻¹ • weightMul (brieskornWeight p) z := by
  ext i
  have h := brieskornWeight_mul p i
  have : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp i).ne'
  have : (brieskornWeight p i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (brieskornWeight_pos hp i).ne'
  simp only [brieskornOutward, ← h]
  simp
  field_simp

/-- The scalings preserve the surface. -/
theorem sum_pow_weightScale (L : ℂ) (z : EuclideanSpace ℂ (Fin 3)) :
    ∑ j, weightScale (brieskornWeight p) L z j ^ p j =
      cexp ((∏ j, p j : ℕ) * L) * ∑ j, z j ^ p j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weightScale_apply, mul_pow, ← Complex.exp_nat_mul, ← brieskornWeight_mul p j]
  congr 2
  push_cast
  ring

end FurtherProofs.DInvariant.Manifold3
