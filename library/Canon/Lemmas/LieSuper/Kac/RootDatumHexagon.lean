/-
Root data with a hexagon of even roots: the roots are those of G(3).
-/
import Canon.Lemmas.LieSuper.Kac.ExceptionalBase
import Canon.Lemmas.LieSuper.Kac.RootDatumBasic

/-!
# Root data with a hexagon of even roots: `G(3)`

Let `D` be the root datum of a Lie superalgebra with non-degenerate Killing form.  Suppose that
the twelve vectors `±x`, `±y`, `±(x - y)`, `±(x + y)`, `±(2x - y)`, `±(2y - x)` of a root system
`G₂` with short roots `x`, `y` are even roots, that every even root that is not orthogonal to both
`x` and `y` is one of them, and that `δ` is an odd root orthogonal to `x` and `y` with
`(δ, δ) = -(x, x)` such that `ε + δ` is an odd root for one short root `ε`.  Then the roots of `D`
are those of `G(3)`.

## Main results

* `LieSuperalgebraB.SuperRootDatum.isTypeG_of_hexagon`: the statement above.
-/

namespace LieSuperalgebraB

namespace ExceptionalRoots

/-- Twice the pairing of two combinations of `δ`, `x`, `y`, in units of `(x, x)`, for
`(δ, δ) = -(x, x)`, `(y, y) = (x, x)`, `2 (x, y) = (x, x)` and `δ` orthogonal to `x`, `y`. -/
def gThreeForm (c c' : ℤ × ℤ × ℤ) : ℤ :=
  -2 * (c.1 * c'.1) + 2 * (c.2.1 * c'.2.1) + 2 * (c.2.2 * c'.2.2) + c.2.1 * c'.2.2 +
    c.2.2 * c'.2.1

/-- The pairing of a vector with a combination of three vectors. -/
theorem form_triple {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (F : LinearMap.BilinForm K V) (b d x y : V) (c : ℤ × ℤ × ℤ) :
    F b (triple d x y c) = c.1 * F b d + c.2.1 * F b x + c.2.2 * F b y := by
  simp only [triple_apply, map_add, map_zsmul, zsmul_eq_mul]

/-- The pairing of two combinations of `d`, `x`, `y` for a symmetric form with the pairings of
the root set of `G(3)`. -/
theorem two_mul_form_triple_triple {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] (F : LinearMap.BilinForm K V) (hF : ∀ u v, F u v = F v u) {d x y : V} {a : K}
    (hxx : F x x = a) (hyy : F y y = a) (hxy : 2 * F x y = a) (hdd : F d d = -a)
    (hdx : F d x = 0) (hdy : F d y = 0) (c c' : ℤ × ℤ × ℤ) :
    2 * F (triple d x y c) (triple d x y c') = a * (gThreeForm c c' : ℤ) := by
  have hyx : F y x = F x y := hF y x
  have hxd : F x d = 0 := by rw [hF, hdx]
  have hyd : F y d = 0 := by rw [hF, hdy]
  simp only [triple_apply, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    zsmul_eq_mul, gThreeForm]
  rw [hyx, hxd, hyd, hdx, hdy, hxx, hyy, hdd]
  push_cast
  linear_combination ((c.2.1 : K) * c'.2.2 + c.2.2 * c'.2.1) * hxy

/-- The twelve vectors `±x`, `±y`, `±(x - y)`, `±(x + y)`, `±(2x - y)`, `±(2y - x)` are the
combinations `triple d x y c` for the members `c` of `gThreeEven` whose first coefficient, that
of `d`, is `0`. -/
theorem hexagon_iff {V : Type*} [AddCommGroup V] (d x y v : V) :
    (v = x ∨ v = -x ∨ v = y ∨ v = -y ∨ v = x - y ∨ v = -(x - y) ∨ v = x + y ∨ v = -(x + y) ∨
      v = 2 • x - y ∨ v = -(2 • x - y) ∨ v = 2 • y - x ∨ v = -(2 • y - x)) ↔
      ∃ c ∈ gThreeEven, c.1 = 0 ∧ v = triple d x y c := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(0, 1, 0), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, -1, 0), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, 0, 1), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, 0, -1), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, 1, -1), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, -1, 1), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, 1, 1), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, -1, -1), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, 2, -1), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, -2, 1), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, -1, 2), by decide, rfl, by simp only [triple_apply]; module⟩
    · exact ⟨(0, 1, -2), by decide, rfl, by simp only [triple_apply]; module⟩
  · rintro ⟨c, hc, hc1, rfl⟩
    simp only [gThreeEven, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact absurd hc1 (by decide)
    · exact Or.inl (by simp only [triple_apply]; module)
    · exact Or.inr (Or.inr (Or.inl (by simp only [triple_apply]; module)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [triple_apply]; module)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [triple_apply]; module)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [triple_apply]; module)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [triple_apply]; module)))))))))))
    · exact absurd hc1 (by decide)
    · exact Or.inr (Or.inl (by simp only [triple_apply]; module))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp only [triple_apply]; module))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [triple_apply]; module))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [triple_apply]; module))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [triple_apply]; module))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by simp only [triple_apply]; module)))))))))))

/-- The reflection in a short root `g` of the hexagon, on coefficients. -/
def gThreeReflect (g c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  c - gThreeForm c g • g

/-- A list of coefficients together with the opposites of its members and their reflections in
the short roots `x`, `y` and `x - y`. -/
def gThreeStep (L : List (ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
  L ++ L.map (fun c => -c) ++ L.map (gThreeReflect (0, 1, 0)) ++
    L.map (gThreeReflect (0, 0, 1)) ++ L.map (gThreeReflect (0, 1, -1))

end ExceptionalRoots

namespace SuperRootDatum

open ExceptionalRoots

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
  {D : SuperRootDatum K V} {δ x y : V} {a : K}

/-- A **hexagon frame** of a root datum: vectors `δ`, `x`, `y` with the pairings of the root
set of `G(3)` such that the combinations of `δ`, `x`, `y` with the coefficients `gThreeEven`
are even roots, those with the coefficients `gThreeOdd` are odd roots, and every even root that
is not orthogonal to both `x` and `y` is a combination of `x` and `y` whose coefficients, with
`0` for `δ`, are in `gThreeEven`. -/
structure IsHexagonFrame (D : SuperRootDatum K V) (δ x y : V) (a : K) : Prop where
  ne_zero : a ≠ 0
  form_x_x : D.form x x = a
  form_y_y : D.form y y = a
  form_x_y : 2 * D.form x y = a
  form_d_d : D.form δ δ = -a
  form_d_x : D.form δ x = 0
  form_d_y : D.form δ y = 0
  mem_even : ∀ c ∈ gThreeEven, triple δ x y c ∈ D.even
  mem_odd : ∀ c ∈ gThreeOdd, triple δ x y c ∈ D.odd
  eq_triple : ∀ v ∈ D.even, D.form v x ≠ 0 ∨ D.form v y ≠ 0 →
    ∃ c ∈ gThreeEven, c.1 = 0 ∧ v = triple δ x y c

namespace IsHexagonFrame

omit [CharZero K] in
/-- The pairing of two combinations of `δ`, `x`, `y` in a hexagon frame. -/
theorem two_mul_form_triple (h : D.IsHexagonFrame δ x y a) (c c' : ℤ × ℤ × ℤ) :
    2 * D.form (triple δ x y c) (triple δ x y c') = a * (gThreeForm c c' : ℤ) :=
  two_mul_form_triple_triple D.form D.form_symm h.form_x_x h.form_y_y h.form_x_y h.form_d_d
    h.form_d_x h.form_d_y c c'

omit [CharZero K] in
/-- A combination of `x` and `y` is orthogonal to a vector orthogonal to `x` and `y`. -/
theorem form_triple_eq_zero {b : V} {c : ℤ × ℤ × ℤ} (hc : c.1 = 0)
    (hbx : D.form b x = 0) (hby : D.form b y = 0) : D.form b (triple δ x y c) = 0 := by
  rw [form_triple, hc, hbx, hby]
  simp

omit [CharZero K] in
/-- The pairing of two combinations of a vector `b` and of `δ`, `x`, `y` in a hexagon frame. -/
theorem form_eq (h : D.IsHexagonFrame δ x y a) (b u v : V) (p q r s p' q' r' s' : K)
    (hu : u = p • b + q • δ + r • x + s • y) (hv : v = p' • b + q' • δ + r' • x + s' • y) :
    D.form u v = p * p' * D.form b b + (p * q' + q * p') * D.form b δ +
      (p * r' + r * p') * D.form b x + (p * s' + s * p') * D.form b y +
      (r * r' + s * s' - q * q') * a + (r * s' + s * r') * D.form x y := by
  subst hu hv
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [D.form_symm δ b, D.form_symm x b, D.form_symm y b, D.form_symm x δ, D.form_symm y δ,
    D.form_symm y x, h.form_d_x, h.form_d_y, h.form_x_x, h.form_y_y, h.form_d_d]
  ring

omit [CharZero K] in
/-- In a hexagon frame `δ + x`, `δ - x` and `δ + y` are odd roots and `2δ`, `-2δ`, `x` are even
roots. -/
theorem mem_aux (h : D.IsHexagonFrame δ x y a) :
    δ + (1 : K) • x ∈ D.odd ∧ δ + (-1 : K) • x ∈ D.odd ∧ δ + y ∈ D.odd ∧
      (2 : K) • δ ∈ D.even ∧ (-2 : K) • δ ∈ D.even ∧ x ∈ D.even := by
  have h1 := h.mem_odd (1, 1, 0) (by decide)
  have h2 := h.mem_odd (1, -1, 0) (by decide)
  have h3 := h.mem_odd (1, 0, 1) (by decide)
  have h4 := h.mem_even (2, 0, 0) (by decide)
  have h5 := h.mem_even (-2, 0, 0) (by decide)
  have h6 := h.mem_even (0, 1, 0) (by decide)
  rw [show triple δ x y (1, 1, 0) = δ + (1 : K) • x by simp only [triple_apply]; module] at h1
  rw [show triple δ x y (1, -1, 0) = δ + (-1 : K) • x by simp only [triple_apply]; module] at h2
  rw [show triple δ x y (1, 0, 1) = δ + y by simp only [triple_apply]; module] at h3
  rw [show triple δ x y (2, 0, 0) = (2 : K) • δ by simp only [triple_apply]; module] at h4
  rw [show triple δ x y (-2, 0, 0) = (-2 : K) • δ by simp only [triple_apply]; module] at h5
  rw [show triple δ x y (0, 1, 0) = x by simp only [triple_apply]; module] at h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- In a hexagon frame let `b` be an even root orthogonal to `x` and not to `δ`.  Then
for a sign `σ` the vector `b + σ (δ + x)` is an odd root of length zero and `2b + 2σδ` is an
even root. -/
theorem exists_sign_of_even (h : D.IsHexagonFrame δ x y a) {b : V} (hb : b ∈ D.even)
    (hbx : D.form b x = 0) (hbd : D.form b δ ≠ 0) :
    ∃ σ : K, (σ = 1 ∨ σ = -1) ∧ D.form b b + 2 * σ * D.form b δ = 0 ∧
      b + σ • (δ + x) ∈ D.odd ∧ (2 : K) • b + (2 * σ) • δ ∈ D.even := by
  obtain ⟨hp, hm, -, -, -, hx⟩ := h.mem_aux
  have ha := h.ne_zero
  -- an odd root `b + σ (δ + ε x)` has length zero
  have key : ∀ ε σ : K, (ε = 1 ∨ ε = -1) → (σ = 1 ∨ σ = -1) →
      b + σ • (δ + ε • x) ∈ D.odd → D.form b b + 2 * σ * D.form b δ = 0 := by
    intro ε σ hε hσ hβ
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have e1 := h.form_eq b (b + σ • (δ + ε • x)) (b + σ • (δ + ε • x)) 1 σ (σ * ε) 0 1 σ
      (σ * ε) 0 (by module) (by module)
    by_contra hne
    have hββ : D.form (b + σ • (δ + ε • x)) (b + σ • (δ + ε • x)) ≠ 0 := by
      intro h0
      apply hne
      linear_combination h0 - e1 - 2 * σ * ε * hbx - σ * σ * a * hεε
    have h2 := D.two_smul_mem_even _ hβ hββ
    have e2 := h.form_eq b ((2 : K) • (b + σ • (δ + ε • x))) x 2 (2 * σ) (2 * σ * ε) 0 0 0 1 0
      (by module) (by module)
    have hx2 : D.form ((2 : K) • (b + σ • (δ + ε • x))) x = 2 * σ * ε * a := by
      linear_combination e2 + 2 * hbx
    have hσε : σ * ε ≠ 0 := by
      intro h0
      have : (σ * ε) * (σ * ε) = 1 := by linear_combination ε * ε * hσσ + hεε
      rw [h0] at this
      norm_num at this
    obtain ⟨c, hc, hc1, hc2⟩ := h.eq_triple _ h2 (Or.inl (by
      rw [hx2]
      exact mul_ne_zero (by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hσε) ha))
    have e3 := h.two_mul_form_triple c (0, 1, 0)
    rw [← hc2, show triple δ x y (0, 1, 0) = x by simp only [triple_apply]; module, hx2] at e3
    have hdec : ∀ c ∈ gThreeEven, c.1 = 0 → gThreeForm c (0, 1, 0) ≠ 4 ∧
        gThreeForm c (0, 1, 0) ≠ -4 := by
      decide
    have e4 : ((gThreeForm c (0, 1, 0) : ℤ) : K) = 4 * (σ * ε) :=
      mul_left_cancel₀ ha (by linear_combination -e3)
    have hcases : σ * ε = 1 ∨ σ * ε = -1 := by
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
    rcases hcases with h5 | h5
    · rw [h5] at e4
      exact (hdec c hc hc1).1 (by exact_mod_cast e4)
    · rw [h5] at e4
      exact (hdec c hc hc1).2 (by exact_mod_cast (by linear_combination e4 :
        ((gThreeForm c (0, 1, 0) : ℤ) : K) = ((-4 : ℤ) : K)))
  -- for each sign `ε` some `b + σ (δ + ε x)` is an odd root
  have ex : ∀ ε : K, (ε = 1 ∨ ε = -1) → δ + ε • x ∈ D.odd →
      ∃ σ : K, (σ = 1 ∨ σ = -1) ∧ b + σ • (δ + ε • x) ∈ D.odd := by
    intro ε hε hα
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have e1 := h.form_eq b (δ + ε • x) (δ + ε • x) 0 1 ε 0 0 1 ε 0 (by module) (by module)
    have e2 := h.form_eq b (δ + ε • x) b 0 1 ε 0 1 0 0 0 (by module) (by module)
    have hαα : D.form (δ + ε • x) (δ + ε • x) = 0 := by
      linear_combination e1 + a * hεε
    have hαb : D.form (δ + ε • x) b ≠ 0 := by
      rw [show D.form (δ + ε • x) b = D.form b δ by linear_combination e2 + ε * hbx]
      exact hbd
    rcases D.isotropic_even _ hα hαα b hb hαb with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨1, Or.inl rfl, by rwa [one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rwa [neg_one_smul, ← sub_eq_add_neg]⟩
  obtain ⟨σ, hσ, hβp⟩ := ex 1 (Or.inl rfl) hp
  obtain ⟨σ', hσ', hβm⟩ := ex (-1) (Or.inr rfl) hm
  have k1 := key 1 σ (Or.inl rfl) hσ hβp
  have k2 := key (-1) σ' (Or.inr rfl) hσ' hβm
  have hσσ' : σ' = σ := by
    have : (σ' - σ) * D.form b δ = 0 := by linear_combination (k2 - k1) / 2
    rcases mul_eq_zero.1 this with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact absurd h0 hbd
  subst hσσ'
  have hσσ : σ' * σ' = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨σ', hσ, k1, by rwa [one_smul] at hβp, ?_⟩
  have e1 := h.form_eq b (b + σ' • (δ + (-1 : K) • x)) (b + σ' • (δ + (-1 : K) • x)) 1 σ' (-σ') 0
    1 σ' (-σ') 0 (by module) (by module)
  have e2 := h.form_eq b (b + σ' • (δ + (-1 : K) • x)) (b + σ' • (δ + (1 : K) • x)) 1 σ' (-σ') 0
    1 σ' σ' 0 (by module) (by module)
  have hiso : D.form (b + σ' • (δ + (-1 : K) • x)) (b + σ' • (δ + (-1 : K) • x)) = 0 := by
    linear_combination e1 + k1 - 2 * σ' * hbx
  have hne : D.form (b + σ' • (δ + (-1 : K) • x)) (b + σ' • (δ + (1 : K) • x)) ≠ 0 := by
    rw [show D.form (b + σ' • (δ + (-1 : K) • x)) (b + σ' • (δ + (1 : K) • x)) = -2 * a by
      linear_combination e2 + k1 - 2 * a * hσσ]
    exact mul_ne_zero (by norm_num) ha
  rcases D.isotropic_odd _ hβm hiso _ hβp hne with ⟨h1, -⟩ | ⟨h1, -⟩
  · rwa [show b + σ' • (δ + (1 : K) • x) + (b + σ' • (δ + (-1 : K) • x)) =
      (2 : K) • b + (2 * σ') • δ by module] at h1
  · rw [show b + σ' • (δ + (1 : K) • x) - (b + σ' • (δ + (-1 : K) • x)) =
      (2 * σ') • x by module] at h1
    rcases D.smul_mem_even x hx _ h1 with h2 | h2 <;> rcases hσ with rfl | rfl <;>
      norm_num at h2

/-- In a hexagon frame an even root orthogonal to `x` and `y` and not to `δ` is `2δ` or
`-2δ`. -/
theorem eq_two_smul_of_even (h : D.IsHexagonFrame δ x y a) {b : V} (hb : b ∈ D.even)
    (hbx : D.form b x = 0) (hby : D.form b y = 0) (hbd : D.form b δ ≠ 0) :
    b = (2 : K) • δ ∨ b = (-2 : K) • δ := by
  obtain ⟨-, -, hy, h2d, h2d', -⟩ := h.mem_aux
  have ha := h.ne_zero
  obtain ⟨σ, hσ, k1, hβ, he'⟩ := h.exists_sign_of_even hb hbx hbd
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨e', he'def⟩ : ∃ e' : V, e' = (2 : K) • b + (2 * σ) • δ := ⟨_, rfl⟩
  rw [← he'def] at he'
  have hdef : e' = (2 : K) • b + (2 * σ) • δ + (0 : K) • x + (0 : K) • y := by
    rw [he'def]
    module
  have e1 := h.form_eq b e' x 2 (2 * σ) 0 0 0 0 1 0 hdef (by module)
  have e2 := h.form_eq b e' δ 2 (2 * σ) 0 0 0 1 0 0 hdef (by module)
  have e3 := h.form_eq b e' e' 2 (2 * σ) 0 0 2 (2 * σ) 0 0 hdef hdef
  have hex : D.form e' x = 0 := by linear_combination e1 + 2 * hbx
  have hed : D.form e' δ = 2 * D.form b δ - 2 * σ * a := by linear_combination e2
  have hee : D.form e' e' = -4 * a := by linear_combination e3 + 4 * k1 - 4 * a * hσσ
  by_cases hd : D.form e' δ = 0
  · exfalso
    have hr : D.form b δ = σ * a := by linear_combination (hd - hed) / 2
    have f1 := h.form_eq b (b + σ • (δ + x)) (b + σ • (δ + x)) 1 σ σ 0 1 σ σ 0 (by module)
      (by module)
    have f2 := h.form_eq b (b + σ • (δ + x)) (δ + y) 1 σ σ 0 0 1 0 1 (by module) (by module)
    have hββ : D.form (b + σ • (δ + x)) (b + σ • (δ + x)) = 0 := by
      linear_combination f1 + k1 + 2 * σ * hbx
    have hβy : D.form (b + σ • (δ + x)) (δ + y) ≠ 0 := by
      rw [show D.form (b + σ • (δ + x)) (δ + y) = σ * a / 2 by
        linear_combination f2 + hr + hby + σ / 2 * h.form_x_y]
      exact div_ne_zero (mul_ne_zero hσ0 ha) two_ne_zero
    rcases D.isotropic_odd _ hβ hββ _ hy hβy with ⟨hv, -⟩ | ⟨hv, -⟩
    · have g1 := h.form_eq b (δ + y + (b + σ • (δ + x))) x 1 (1 + σ) σ 1 0 0 1 0 (by module)
        (by module)
      have g2 := h.form_eq b δ (δ + y + (b + σ • (δ + x))) 0 1 0 0 1 (1 + σ) σ 1 (by module)
        (by module)
      have hvx : D.form (δ + y + (b + σ • (δ + x))) x ≠ 0 := by
        rw [show D.form (δ + y + (b + σ • (δ + x))) x = (σ + 1 / 2) * a by
          linear_combination g1 + hbx + 1 / 2 * h.form_x_y]
        refine mul_ne_zero ?_ ha
        rcases hσ with rfl | rfl <;> norm_num
      obtain ⟨c, hc, hc1, hc2⟩ := h.eq_triple _ hv (Or.inl hvx)
      have g3 : D.form δ (δ + y + (b + σ • (δ + x))) = 0 := by
        rw [hc2]
        exact form_triple_eq_zero hc1 h.form_d_x h.form_d_y
      exact ha (by linear_combination g2 - g3 + hr)
    · have g1 := h.form_eq b (δ + y - (b + σ • (δ + x))) x (-1) (1 - σ) (-σ) 1 0 0 1 0
        (by module) (by module)
      have g2 := h.form_eq b δ (δ + y - (b + σ • (δ + x))) 0 1 0 0 (-1) (1 - σ) (-σ) 1
        (by module) (by module)
      have hvx : D.form (δ + y - (b + σ • (δ + x))) x ≠ 0 := by
        rw [show D.form (δ + y - (b + σ • (δ + x))) x = (1 / 2 - σ) * a by
          linear_combination g1 - hbx + 1 / 2 * h.form_x_y]
        refine mul_ne_zero ?_ ha
        rcases hσ with rfl | rfl <;> norm_num
      obtain ⟨c, hc, hc1, hc2⟩ := h.eq_triple _ hv (Or.inl hvx)
      have g3 : D.form δ (δ + y - (b + σ • (δ + x))) = 0 := by
        rw [hc2]
        exact form_triple_eq_zero hc1 h.form_d_x h.form_d_y
      exact ha (by linear_combination g2 - g3 - hr)
  · obtain ⟨σ₁, hσ₁, k1', -, -⟩ := h.exists_sign_of_even he' hex hd
    have hσ₁σ₁ : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
    have hed' : D.form e' δ = 2 * σ₁ * a := by
      linear_combination σ₁ / 2 * k1' - σ₁ / 2 * hee - D.form e' δ * hσ₁σ₁
    have he₀ : (-(2 * σ₁)) • δ ∈ D.even := by
      rcases hσ₁ with rfl | rfl
      · rwa [show (-(2 * (1 : K))) = -2 by norm_num]
      · rwa [show (-(2 * (-1 : K))) = 2 by norm_num]
    have m1 : D.form e' ((-(2 * σ₁)) • δ) = -(2 * σ₁) * D.form e' δ := by
      rw [map_smul, smul_eq_mul]
    have m2 : D.form ((-(2 * σ₁)) • δ) ((-(2 * σ₁)) • δ) = -4 * a := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [h.form_d_d]
      linear_combination -4 * a * hσ₁σ₁
    have hn : 2 * D.form e' ((-(2 * σ₁)) • δ) = ((2 : ℤ) : K) * D.form ((-(2 * σ₁)) • δ)
        ((-(2 * σ₁)) • δ) := by
      rw [m1, m2, hed']
      push_cast
      linear_combination -8 * a * hσ₁σ₁
    by_cases hne : e' = (-(2 * σ₁)) • δ
    · have hb' : b = (-(σ + σ₁)) • δ := by
        rw [he'def] at hne
        linear_combination (norm := module) (2 : K)⁻¹ • hne
      rcases hσ with rfl | rfl <;> rcases hσ₁ with rfl | rfl
      · right
        rw [hb']
        norm_num
      · exact absurd (by rw [hb']; simp) (D.ne_zero_of_mem_even hb)
      · exact absurd (by rw [hb']; simp) (D.ne_zero_of_mem_even hb)
      · left
        rw [hb']
        norm_num
    · exfalso
      have hsub := D.sub_mem_even_of_pos he₀ he' hne hn (by norm_num)
      refine D.form_self_ne_zero _ hsub ?_
      simp only [map_sub, LinearMap.sub_apply]
      rw [D.form_symm ((-(2 * σ₁)) • δ) e', m1, m2, hee, hed']
      linear_combination 8 * a * hσ₁σ₁

/-- In a hexagon frame an odd root of non-zero length that is not orthogonal to all of `δ`,
`x`, `y` is `δ` or `-δ`. -/
theorem eq_or_eq_neg_of_odd (h : D.IsHexagonFrame δ x y a) {b : V} (hb : b ∈ D.odd)
    (hbb : D.form b b ≠ 0) (hne : D.form b x ≠ 0 ∨ D.form b y ≠ 0 ∨ D.form b δ ≠ 0) :
    b = δ ∨ b = -δ := by
  have ha := h.ne_zero
  have h2 := D.two_smul_mem_even b hb hbb
  have e2 : ∀ u : V, D.form ((2 : K) • b) u = 2 * D.form b u := fun u => by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hxy : D.form b x ≠ 0 ∨ D.form b y ≠ 0
  · exfalso
    obtain ⟨c, hc, hc1, hc2⟩ := h.eq_triple _ h2 (by
      rw [e2, e2]
      exact hxy.imp (mul_ne_zero two_ne_zero) (mul_ne_zero two_ne_zero))
    have hdec : ∀ c ∈ gThreeEven, c.1 = 0 →
        ∃ g ∈ gThreeEven, ¬gThreeForm g g ∣ gThreeForm c g := by
      decide
    obtain ⟨g, hg, hdvd⟩ := hdec c hc hc1
    obtain ⟨n, hn, -⟩ := D.exists_int_odd (h.mem_even g hg) hb
    have e1 := h.two_mul_form_triple c g
    have e3 := h.two_mul_form_triple g g
    rw [← hc2, e2] at e1
    apply hdvd
    refine ⟨n, ?_⟩
    have e4 : ((gThreeForm c g : ℤ) : K) = ((gThreeForm g g * n : ℤ) : K) := by
      push_cast
      apply mul_left_cancel₀ ha
      linear_combination -e1 + 2 * hn + n * e3
    exact_mod_cast e4
  · simp only [not_or, ne_eq, not_not] at hxy
    have hbd : D.form b δ ≠ 0 := by
      rcases hne with h' | h' | h'
      · exact absurd hxy.1 h'
      · exact absurd hxy.2 h'
      · exact h'
    rcases h.eq_two_smul_of_even h2 (by rw [e2, hxy.1, mul_zero]) (by rw [e2, hxy.2, mul_zero])
      (by rw [e2]; exact mul_ne_zero two_ne_zero hbd) with h3 | h3
    · exact Or.inl (smul_right_injective V (two_ne_zero (α := K)) h3)
    · refine Or.inr (smul_right_injective V (two_ne_zero (α := K)) ?_)
      change (2 : K) • b = (2 : K) • -δ
      rw [h3]
      module

/-- In a hexagon frame no even root `v` has `(δ, v) = -(x, x)`. -/
theorem form_ne_neg_of_even (h : D.IsHexagonFrame δ x y a) {v : V} (hv : v ∈ D.even) :
    D.form δ v ≠ -a := by
  have ha := h.ne_zero
  intro hdv
  by_cases hxy : D.form v x ≠ 0 ∨ D.form v y ≠ 0
  · obtain ⟨c, hc, hc1, rfl⟩ := h.eq_triple v hv hxy
    rw [form_triple_eq_zero hc1 h.form_d_x h.form_d_y] at hdv
    exact ha (by linear_combination hdv)
  · simp only [not_or, ne_eq, not_not] at hxy
    rcases h.eq_two_smul_of_even hv hxy.1 hxy.2 (by
      rw [D.form_symm, hdv]
      exact neg_ne_zero.2 ha) with rfl | rfl
    · rw [map_smul, smul_eq_mul, h.form_d_d] at hdv
      exact ha (by linear_combination -hdv)
    · rw [map_smul, smul_eq_mul, h.form_d_d] at hdv
      exact ha (by linear_combination hdv / 3)

/-- In a hexagon frame an odd root of length zero that is not orthogonal to all of `δ`, `x`,
`y` is a combination of `δ`, `x`, `y` with coefficients in `gThreeOdd`. -/
theorem exists_triple_of_isotropic (h : D.IsHexagonFrame δ x y a) {b : V} (hb : b ∈ D.odd)
    (hbb : D.form b b = 0) (hne : D.form b x ≠ 0 ∨ D.form b y ≠ 0 ∨ D.form b δ ≠ 0) :
    ∃ c ∈ gThreeOdd, b = triple δ x y c := by
  obtain ⟨hp, -, hy, -, -, -⟩ := h.mem_aux
  rw [one_smul] at hp
  have ha := h.ne_zero
  have hδ : δ ∈ D.odd := by
    have h1 := h.mem_odd (1, 0, 0) (by decide)
    rwa [show triple δ x y (1, 0, 0) = δ by simp only [triple_apply]; module] at h1
  by_cases hr : D.form b δ = 0
  · exfalso
    have hu : ∃ u : V, D.form u u = a ∧ D.form δ u = 0 ∧ δ + u ∈ D.odd ∧ D.form b u ≠ 0 := by
      rcases hne with h' | h' | h'
      · exact ⟨x, h.form_x_x, h.form_d_x, hp, h'⟩
      · exact ⟨y, h.form_y_y, h.form_d_y, hy, h'⟩
      · exact absurd hr h'
    obtain ⟨u, huu, hdu, hα, hbu⟩ := hu
    have hαα : D.form (δ + u) (δ + u) = 0 := by
      simp only [map_add, LinearMap.add_apply]
      rw [D.form_symm u δ, hdu, huu, h.form_d_d]
      ring
    have hbα : D.form b (δ + u) ≠ 0 := by
      rw [map_add, hr, zero_add]
      exact hbu
    have hdb : D.form δ b = 0 := by rw [D.form_symm, hr]
    rcases D.isotropic_odd b hb hbb _ hα hbα with ⟨hv, -⟩ | ⟨hv, -⟩
    · refine h.form_ne_neg_of_even hv ?_
      rw [map_add, map_add, hdu, hdb, h.form_d_d]
      ring
    · refine h.form_ne_neg_of_even hv ?_
      rw [map_sub, map_add, hdu, hdb, h.form_d_d]
      ring
  · -- `g = δ + σ b` is an even root for a sign `σ`
    have aux : ∀ σ : K, (σ = 1 ∨ σ = -1) → δ + σ • b ∈ D.even →
        ∃ c ∈ gThreeOdd, b = triple δ x y c := by
      intro σ hσ hg
      have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have hgdef : δ + σ • b = σ • b + (1 : K) • δ + (0 : K) • x + (0 : K) • y := by module
      have e1 := h.form_eq b (δ + σ • b) x σ 1 0 0 0 0 1 0 hgdef (by module)
      have e2 := h.form_eq b (δ + σ • b) y σ 1 0 0 0 0 0 1 hgdef (by module)
      have e3 := h.form_eq b δ (δ + σ • b) 0 1 0 0 σ 1 0 0 (by module) hgdef
      have e4 := h.form_eq b (δ + σ • b) (δ + σ • b) σ 1 0 0 σ 1 0 0 hgdef hgdef
      have hgx : D.form (δ + σ • b) x = σ * D.form b x := by linear_combination e1
      have hgy : D.form (δ + σ • b) y = σ * D.form b y := by linear_combination e2
      have hdg : D.form δ (δ + σ • b) = σ * D.form b δ - a := by linear_combination e3
      have hgg : D.form (δ + σ • b) (δ + σ • b) = 2 * σ * D.form b δ - a := by
        linear_combination e4 + σ * σ * hbb
      by_cases hxy : D.form (δ + σ • b) x ≠ 0 ∨ D.form (δ + σ • b) y ≠ 0
      · obtain ⟨c, hc, hc1, hc2⟩ := h.eq_triple _ hg hxy
        have hdg0 : D.form δ (δ + σ • b) = 0 := by
          rw [hc2]
          exact form_triple_eq_zero hc1 h.form_d_x h.form_d_y
        have e5 := h.two_mul_form_triple c c
        rw [← hc2, hgg] at e5
        have e6 : ((gThreeForm c c : ℤ) : K) = ((2 : ℤ) : K) := by
          push_cast
          apply mul_left_cancel₀ ha
          linear_combination -e5 + 4 * hdg0 - 4 * hdg
        have hdec : ∀ c ∈ gThreeEven, c.1 = 0 → gThreeForm c c = 2 →
            c - (1, 0, 0) ∈ gThreeOdd ∧ -(c - (1, 0, 0)) ∈ gThreeOdd := by
          decide
        have hmem := hdec c hc hc1 (by exact_mod_cast e6)
        have hd1 : triple δ x y (1, 0, 0) = δ := by
          simp only [triple_apply]
          module
        rcases hσ with rfl | rfl
        · refine ⟨_, hmem.1, ?_⟩
          rw [map_sub, ← hc2, hd1]
          module
        · refine ⟨_, hmem.2, ?_⟩
          rw [map_neg, map_sub, ← hc2, hd1]
          module
      · exfalso
        simp only [not_or, ne_eq, not_not] at hxy
        by_cases hgd : D.form (δ + σ • b) δ = 0
        · have hdg0 : D.form δ (δ + σ • b) = 0 := by rw [D.form_symm, hgd]
          -- the odd root `σ b = g - δ` of length zero against `δ + x`
          have hb' : σ • b ∈ D.odd := by
            rcases hσ with rfl | rfl
            · rwa [one_smul]
            · rw [neg_one_smul]
              exact D.neg_mem_odd b hb
          have hb'b' : D.form (σ • b) (σ • b) = 0 := by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            rw [hbb]
            ring
          have hαα : D.form (δ + x) (δ + x) = 0 := by
            simp only [map_add, LinearMap.add_apply]
            rw [D.form_symm x δ, h.form_d_x, h.form_x_x, h.form_d_d]
            ring
          have f1 := h.form_eq b (δ + x) (σ • b) 0 1 1 0 σ 0 0 0 (by module) (by module)
          have hαb : D.form (δ + x) (σ • b) ≠ 0 := by
            rw [show D.form (δ + x) (σ • b) = a by
              linear_combination f1 + hdg0 - hdg + hxy.1 - hgx]
            exact ha
          rcases D.isotropic_odd _ hp hαα _ hb' hαb with ⟨hv, -⟩ | ⟨hv, -⟩
          · have g1 := h.form_eq b (σ • b + (δ + x)) x σ 1 1 0 0 0 1 0 (by module) (by module)
            have g2 := h.form_eq b (δ + σ • b) (σ • b + (δ + x)) σ 1 0 0 σ 1 1 0 hgdef
              (by module)
            have hvx : D.form (σ • b + (δ + x)) x ≠ 0 := by
              rw [show D.form (σ • b + (δ + x)) x = a by linear_combination g1 + hxy.1 - hgx]
              exact ha
            obtain ⟨c, hc, hc1, hc2⟩ := h.eq_triple _ hv (Or.inl hvx)
            have g3 : D.form (δ + σ • b) (σ • b + (δ + x)) = 0 := by
              rw [hc2]
              exact form_triple_eq_zero hc1 hxy.1 hxy.2
            exact ha (by linear_combination g3 - g2 - σ * σ * hbb - 2 * (hdg0 - hdg)
              - (hxy.1 - hgx))
          · have g1 := h.form_eq b (σ • b - (δ + x)) x σ (-1) (-1) 0 0 0 1 0 (by module)
              (by module)
            have g2 := h.form_eq b δ (σ • b - (δ + x)) 0 1 0 0 σ (-1) (-1) 0 (by module)
              (by module)
            have hvx : D.form (σ • b - (δ + x)) x ≠ 0 := by
              rw [show D.form (σ • b - (δ + x)) x = -a by
                linear_combination g1 + hxy.1 - hgx]
              exact neg_ne_zero.2 ha
            obtain ⟨c, hc, hc1, hc2⟩ := h.eq_triple _ hv (Or.inl hvx)
            have g3 : D.form δ (σ • b - (δ + x)) = 0 := by
              rw [hc2]
              exact form_triple_eq_zero hc1 h.form_d_x h.form_d_y
            exact ha (by linear_combination (g3 - g2 - (hdg0 - hdg)) / 2)
        · have hb2 : D.form (σ • b) (σ • b) = 0 := by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            rw [hbb]
            ring
          rcases h.eq_two_smul_of_even hg hxy.1 hxy.2 hgd with h3 | h3
          · have h4 : σ • b = δ := by linear_combination (norm := module) h3
            rw [h4, h.form_d_d] at hb2
            exact ha (by linear_combination -hb2)
          · have h4 : σ • b = (-3 : K) • δ := by linear_combination (norm := module) h3
            rw [h4] at hb2
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hb2
            rw [h.form_d_d] at hb2
            exact ha (by linear_combination -hb2 / 9)
    rcases D.isotropic_odd b hb hbb δ hδ hr with ⟨hg, -⟩ | ⟨hg, -⟩
    · exact aux 1 (Or.inl rfl) (by rwa [one_smul])
    · exact aux (-1) (Or.inr rfl) (by rwa [neg_one_smul, ← sub_eq_add_neg])

/-- In a hexagon frame every root that is not orthogonal to all of `δ`, `x`, `y` is a
combination of `δ`, `x`, `y` with coefficients in `gThreeEven` or `gThreeOdd`. -/
theorem exists_triple (h : D.IsHexagonFrame δ x y a) {b : V} (hb : b ∈ D.even ∪ D.odd)
    (hne : D.form b x ≠ 0 ∨ D.form b y ≠ 0 ∨ D.form b δ ≠ 0) :
    ∃ c ∈ gThreeEven ++ gThreeOdd, b = triple δ x y c := by
  rcases hb with hb | hb
  · by_cases hxy : D.form b x ≠ 0 ∨ D.form b y ≠ 0
    · obtain ⟨c, hc, -, hc2⟩ := h.eq_triple b hb hxy
      exact ⟨c, List.mem_append_left _ hc, hc2⟩
    · simp only [not_or, ne_eq, not_not] at hxy
      have hbd : D.form b δ ≠ 0 := by
        rcases hne with h' | h' | h'
        · exact absurd hxy.1 h'
        · exact absurd hxy.2 h'
        · exact h'
      rcases h.eq_two_smul_of_even hb hxy.1 hxy.2 hbd with rfl | rfl
      · exact ⟨(2, 0, 0), by decide, by simp only [triple_apply]; module⟩
      · exact ⟨(-2, 0, 0), by decide, by simp only [triple_apply]; module⟩
  · by_cases hbb : D.form b b = 0
    · obtain ⟨c, hc, hc2⟩ := h.exists_triple_of_isotropic hb hbb hne
      exact ⟨c, List.mem_append_right _ hc, hc2⟩
    · rcases h.eq_or_eq_neg_of_odd hb hbb hne with rfl | rfl
      · exact ⟨(1, 0, 0), by decide, by simp only [triple_apply]; module⟩
      · exact ⟨(-1, 0, 0), by decide, by simp only [triple_apply]; module⟩

/-- **A root datum with a hexagon frame has the roots of `G(3)`.** -/
theorem isTypeG (h : D.IsHexagonFrame δ x y a) : D.IsTypeG δ x y a := by
  have hall : ∀ b ∈ D.even ∪ D.odd, ∃ c ∈ gThreeEven ++ gThreeOdd, b = triple δ x y c := by
    refine D.mem_of_orthogonal {v | ∃ c ∈ gThreeEven ++ gThreeOdd, v = triple δ x y c} ?_ x
      ⟨(0, 1, 0), by decide, by simp only [triple_apply]; module⟩
      (Or.inl h.mem_aux.2.2.2.2.2)
    rintro s ⟨c, -, rfl⟩ - b hbS hb
    by_contra hne
    apply hbS
    apply h.exists_triple hb
    by_contra h0
    simp only [not_or, ne_eq, not_not] at h0
    apply hne
    rw [D.form_symm, form_triple, h0.1, h0.2.1, h0.2.2]
    simp
  have h0 : ∀ v, v ∈ D.even ↔ ∃ c ∈ gThreeEven, v = triple δ x y c := by
    intro v
    constructor
    · intro hv
      obtain ⟨c, hc, rfl⟩ := hall v (Or.inl hv)
      rcases List.mem_append.1 hc with hc | hc
      · exact ⟨c, hc, rfl⟩
      · exact absurd (h.mem_odd c hc) (D.notMem_odd _ hv)
    · rintro ⟨c, hc, rfl⟩
      exact h.mem_even c hc
  have h1 : ∀ v, v ∈ D.odd ↔ ∃ c ∈ gThreeOdd, v = triple δ x y c := by
    intro v
    constructor
    · intro hv
      obtain ⟨c, hc, rfl⟩ := hall v (Or.inr hv)
      rcases List.mem_append.1 hc with hc | hc
      · exact absurd hv (D.notMem_odd _ (h.mem_even c hc))
      · exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact h.mem_odd c hc
  exact ⟨h.ne_zero, h.form_x_x, h.form_y_y, by linear_combination h.form_x_y / 2, h.form_d_d,
    h.form_d_x, h.form_d_y,
    fun v => (h0 v).trans (exists_isSign_iff_mem_gThreeEven δ x y v).symm,
    fun v => (h1 v).trans (exists_isSign_iff_mem_gThreeOdd δ x y v).symm⟩

end IsHexagonFrame

/-- **The hexagon gives `G(3)`.** Let `x`, `y` be vectors with `(x, x) = (y, y) = a ≠ 0` and
`2 (x, y) = a` such that the twelve vectors `±x`, `±y`, `±(x - y)`, `±(x + y)`, `±(2x - y)`,
`±(2y - x)` are even roots and every even root that is not orthogonal to both `x` and `y` is
one of them.  Let `δ` be an odd root orthogonal to `x` and `y` with `(δ, δ) = -a` such that
`ε + δ` is an odd root for one of the short vectors `ε = ±x, ±y, ±(x - y)`.  Then the roots are
those of `G(3)`. -/
theorem isTypeG_of_hexagon (D : SuperRootDatum K V) {x y δ ε : V} {a : K} (ha : a ≠ 0)
    (hxx : D.form x x = a) (hyy : D.form y y = a) (hxy : 2 * D.form x y = a)
    (hmem : ∀ v, (v = x ∨ v = -x ∨ v = y ∨ v = -y ∨ v = x - y ∨ v = -(x - y) ∨ v = x + y ∨
      v = -(x + y) ∨ v = 2 • x - y ∨ v = -(2 • x - y) ∨ v = 2 • y - x ∨ v = -(2 • y - x)) →
      v ∈ D.even)
    (hclosed : ∀ v ∈ D.even, D.form v x ≠ 0 ∨ D.form v y ≠ 0 →
      v = x ∨ v = -x ∨ v = y ∨ v = -y ∨ v = x - y ∨ v = -(x - y) ∨ v = x + y ∨ v = -(x + y) ∨
        v = 2 • x - y ∨ v = -(2 • x - y) ∨ v = 2 • y - x ∨ v = -(2 • y - x))
    (hε : ε = x ∨ ε = -x ∨ ε = y ∨ ε = -y ∨ ε = x - y ∨ ε = -(x - y))
    (hδ : δ ∈ D.odd) (hδδ : D.form δ δ = -a) (hδx : D.form δ x = 0) (hδy : D.form δ y = 0)
    (hεδ : ε + δ ∈ D.odd) : D.IsTypeG δ x y a := by
  have heven : ∀ c ∈ gThreeEven, triple δ x y c ∈ D.even := by
    intro c hc
    by_cases hc1 : c.1 = 0
    · exact hmem _ ((hexagon_iff δ x y _).2 ⟨c, hc, hc1, rfl⟩)
    · have hdec : ∀ c ∈ gThreeEven, c.1 ≠ 0 → c = (2, 0, 0) ∨ c = (-2, 0, 0) := by decide
      have h2 := D.two_smul_mem_even δ hδ (by rw [hδδ]; exact neg_ne_zero.2 ha)
      rcases hdec c hc hc1 with rfl | rfl
      · rwa [show triple δ x y (2, 0, 0) = (2 : K) • δ by simp only [triple_apply]; module]
      · rw [show triple δ x y (-2, 0, 0) = -((2 : K) • δ) by simp only [triple_apply]; module]
        exact D.neg_mem_even _ h2
  -- reflections in the short roots of the hexagon and opposites keep the odd roots
  have hstep : ∀ L : List (ℤ × ℤ × ℤ), (∀ c ∈ L, triple δ x y c ∈ D.odd) →
      ∀ c ∈ gThreeStep L, triple δ x y c ∈ D.odd := by
    have hrefl : ∀ g ∈ gThreeEven, gThreeForm g g = 2 → ∀ c, triple δ x y c ∈ D.odd →
        triple δ x y (gThreeReflect g c) ∈ D.odd := by
      intro g hg hgg c hc
      obtain ⟨n, hn, hmem⟩ := D.exists_int_odd (heven g hg) hc
      have e1 := two_mul_form_triple_triple D.form D.form_symm hxx hyy hxy hδδ hδx hδy c g
      have e2 := two_mul_form_triple_triple D.form D.form_symm hxx hyy hxy hδδ hδx hδy g g
      rw [hgg] at e2
      have e3 : ((gThreeForm c g : ℤ) : K) = ((n : ℤ) : K) := by
        apply mul_left_cancel₀ ha
        push_cast at e2
        linear_combination -e1 + hn + n / 2 * e2
      rw [gThreeReflect, Int.cast_injective e3, map_sub, map_zsmul]
      exact hmem
    intro L hL c hc
    simp only [gThreeStep, List.mem_append, List.mem_map] at hc
    rcases hc with (((hc | ⟨c', hc', rfl⟩) | ⟨c', hc', rfl⟩) | ⟨c', hc', rfl⟩) | ⟨c', hc', rfl⟩
    · exact hL c hc
    · rw [map_neg]
      exact D.neg_mem_odd _ (hL c' hc')
    · exact hrefl _ (by decide) (by decide) c' (hL c' hc')
    · exact hrefl _ (by decide) (by decide) c' (hL c' hc')
    · exact hrefl _ (by decide) (by decide) c' (hL c' hc')
  have hstart : ∃ c₀ ∈ [((1 : ℤ), (1 : ℤ), (0 : ℤ)), (1, -1, 0), (1, 0, 1), (1, 0, -1),
      (1, 1, -1), (1, -1, 1)], triple δ x y c₀ ∈ D.odd := by
    rcases hε with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(1, 1, 0), by decide, by
        rwa [show triple δ ε y (1, 1, 0) = ε + δ by simp only [triple_apply]; module]⟩
    · exact ⟨(1, -1, 0), by decide, by
        rwa [show triple δ x y (1, -1, 0) = -x + δ by simp only [triple_apply]; module]⟩
    · exact ⟨(1, 0, 1), by decide, by
        rwa [show triple δ x ε (1, 0, 1) = ε + δ by simp only [triple_apply]; module]⟩
    · exact ⟨(1, 0, -1), by decide, by
        rwa [show triple δ x y (1, 0, -1) = -y + δ by simp only [triple_apply]; module]⟩
    · exact ⟨(1, 1, -1), by decide, by
        rwa [show triple δ x y (1, 1, -1) = x - y + δ by simp only [triple_apply]; module]⟩
    · exact ⟨(1, -1, 1), by decide, by
        rwa [show triple δ x y (1, -1, 1) = -(x - y) + δ by simp only [triple_apply]; module]⟩
  obtain ⟨c₀, hc₀, hc₀odd⟩ := hstart
  have hdec : ∀ c₀ ∈ [((1 : ℤ), (1 : ℤ), (0 : ℤ)), (1, -1, 0), (1, 0, 1), (1, 0, -1),
      (1, 1, -1), (1, -1, 1)], ∀ c ∈ gThreeOdd, c = (1, 0, 0) ∨ c = (-1, 0, 0) ∨
        c ∈ gThreeStep (gThreeStep (gThreeStep [c₀])) := by
    decide +kernel
  have hodd : ∀ c ∈ gThreeOdd, triple δ x y c ∈ D.odd := by
    intro c hc
    rcases hdec c₀ hc₀ c hc with rfl | rfl | hc'
    · rwa [show triple δ x y (1, 0, 0) = δ by simp only [triple_apply]; module]
    · rw [show triple δ x y (-1, 0, 0) = -δ by simp only [triple_apply]; module]
      exact D.neg_mem_odd _ hδ
    · refine hstep _ (hstep _ (hstep _ ?_)) c hc'
      intro c' hc'
      rw [List.mem_singleton.1 hc']
      exact hc₀odd
  exact IsHexagonFrame.isTypeG ⟨ha, hxx, hyy, hxy, hδδ, hδx, hδy, heven, hodd,
    fun v hv hne => (hexagon_iff δ x y v).1 (hclosed v hv hne)⟩

end SuperRootDatum

end LieSuperalgebraB
