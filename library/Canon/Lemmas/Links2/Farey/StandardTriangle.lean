/-
The standard triangle of the Farey tessellation and its images under the modular group.
-/
import Canon.Lemmas.Teichmuller.KleinFace
import Canon.Teichmuller.IdealTriangle
import Mathlib.NumberTheory.Modular

/-!
# The standard triangle of the Farey tessellation

The modular group permutes the triangles of the Farey tessellation of the upper half plane. One of
them is the standard triangle, with the vertices `0`, `∞` and `-1`. It is parametrised here by
barycentric coordinates, such that its rotations permute the coordinates. Two images of the triangle
under the modular group are equal, or they have a side in common, or they are disjoint, and the
images cover the upper half plane.

## Main definitions

* `Published2.Farey.Tessellation.face`: the parametrisation of the standard triangle.
* `Published2.Farey.Tessellation.shift`: the rotations of the barycentric coordinates.

## Main results

* `Published2.Farey.Tessellation.exists_smul_face_eq`: the images of the standard triangle cover the
  upper half plane.
* `Published2.Farey.Tessellation.smul_face_eq`: two points of the standard triangle in one orbit of
  the modular group differ by a rotation, or they lie on two sides that are glued.
* `Published2.Farey.Tessellation.isOpen_of_forall_isOpen`: a set of points of the upper half plane
  is open when it is open in every triangle.
-/

open UpperHalfPlane ModularGroup Teichmuller Topology
open scoped MatrixGroups

namespace Published2.Farey.Tessellation

/-- The real part and the squared modulus of the image of a point of the upper half plane under an
element of the modular group. -/
theorem exists_smul_eq (g : SL(2, ℤ)) (z : ℍ) : ∃ N : ℝ, 0 < N ∧
    N = g 1 0 ^ 2 * Complex.normSq z + 2 * g 1 0 * g 1 1 * z.re + g 1 1 ^ 2 ∧
    N * (g • z).re = g 0 0 * g 1 0 * Complex.normSq z +
      (g 0 0 * g 1 1 + g 0 1 * g 1 0) * z.re + g 0 1 * g 1 1 ∧
    N * Complex.normSq ↑(g • z) = g 0 0 ^ 2 * Complex.normSq z + 2 * g 0 0 * g 0 1 * z.re +
      g 0 1 ^ 2 := by
  have hg : g.map (Int.castRingHom ℝ) • z = g • z := UpperHalfPlane.ext <| by
    rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
    simp
  have h1 := sl2_smul_re_mul (g.map (Int.castRingHom ℝ)) z
  have h2 := sl2_smul_normSq_mul (g.map (Int.castRingHom ℝ)) z
  have h3 := sl2_denom_normSq (g.map (Int.castRingHom ℝ)) z
  have h4 := Complex.normSq_pos.2 (sl2_denom_ne_zero (g.map (Int.castRingHom ℝ)) z)
  rw [h3] at h4
  rw [hg] at h1 h2
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    eq_intCast] at h1 h2 h4
  exact ⟨_, h4, rfl, by rw [mul_comm]; exact h1, by rw [mul_comm]; exact h2⟩

/-- The determinant of an element of the modular group. -/
theorem det_eq_one (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [Matrix.det_fin_two] at h

/-- Two elements of the modular group with the same entries are equal. -/
theorem sl_ext {g h : SL(2, ℤ)} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1) (h10 : g 1 0 = h 1 0)
    (h11 : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- An element of the modular group that carries a point of the imaginary axis to another one is
the identity or the rotation of order two about the point `i`, up to its sign. -/
theorem eq_of_re_eq_zero {g : SL(2, ℤ)} {z : ℍ} (hz : z.re = 0) (hz' : (g • z).re = 0) :
    (g = 1 ∨ g = -1) ∨ g = S ∨ g = -S := by
  obtain ⟨N, -, -, h, -⟩ := exists_smul_eq g z
  have hn : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.2 z.ne_zero
  have hd := det_eq_one g
  rw [hz, hz', mul_zero, mul_zero, add_zero] at h
  have h0 : 0 ≤ (g 0 0 * g 1 0) * (g 0 1 * g 1 1) := by
    have e : (g 0 0 * g 1 0) * (g 0 1 * g 1 1) = (g 0 1 * g 1 0) * (g 0 1 * g 1 0 + 1) := by
      linear_combination g 0 1 * g 1 0 * hd
    rw [e]
    rcases le_or_gt 0 (g 0 1 * g 1 0) with h | h <;> nlinarith
  have h1 : g 0 0 * g 1 0 = 0 := by
    by_contra hne
    have h2 : (0 : ℝ) ≤ (g 0 0 * g 1 0) * (g 0 1 * g 1 1) := by exact_mod_cast h0
    have h3 : (0 : ℝ) < ((g 0 0 * g 1 0 : ℤ) : ℝ) ^ 2 := by positivity
    push_cast at h3
    have h4 : (g 0 0 * g 1 0 : ℝ) * (g 0 1 * g 1 1) =
        -((g 0 0 * g 1 0 : ℝ) ^ 2 * Complex.normSq (z : ℂ)) := by
      linear_combination -(g 0 0 * g 1 0 : ℝ) * h
    linarith [mul_pos h3 hn]
  have h2 : g 0 1 * g 1 1 = 0 := by
    have h1' : (g 0 0 * g 1 0 : ℝ) = 0 := by exact_mod_cast h1
    rw [h1', zero_mul, zero_add] at h
    exact_mod_cast h.symm
  rcases mul_eq_zero.1 h1 with ha | hc
  · have hb : g 0 1 ≠ 0 := fun hb => by simp [ha, hb] at hd
    have hd' : g 1 1 = 0 := (mul_eq_zero.1 h2).resolve_left hb
    right
    rw [ha, zero_mul, zero_sub, ← neg_mul] at hd
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨hb', hc'⟩ | ⟨hb', hc'⟩
    · exact Or.inl (sl_ext (by simp [ha, coe_S]) (by simp [coe_S]; omega) (by simp [coe_S, hc'])
        (by simp [coe_S, hd']))
    · refine Or.inr (sl_ext ?_ ?_ ?_ ?_) <;>
        rw [Matrix.SpecialLinearGroup.coe_neg, coe_S, Matrix.neg_apply] <;> simp <;> omega
  · have hd' : g 1 1 ≠ 0 := fun hb => by simp [hc, hb] at hd
    have hb : g 0 1 = 0 := (mul_eq_zero.1 h2).resolve_right hd'
    left
    rw [hb, zero_mul, sub_zero] at hd
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · exact Or.inl (sl_ext (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [hd]))
    · exact Or.inr (sl_ext (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [hd]))

/-- Three integers of the same sign are nonnegative when a positive combination of them is. -/
theorem nonneg_of_combination {A B C : ℤ} (hAB : 0 ≤ A * B) (hBC : 0 ≤ B * C) (hCA : 0 ≤ C * A)
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h : 0 ≤ A * p + B * q + C * r) :
    0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C := by
  have key : ∀ {A B C : ℤ}, 0 ≤ A * B → 0 ≤ C * A → ∀ {p q r : ℝ}, 0 < p → 0 < q → 0 < r →
      0 ≤ A * p + B * q + C * r → 0 ≤ A := by
    intro A B C hAB hCA p q r hp hq hr h
    by_contra hA
    push Not at hA
    have hB : B ≤ 0 := by nlinarith
    have hC : C ≤ 0 := by nlinarith
    have hA' : (A : ℝ) < 0 := by exact_mod_cast hA
    have hB' : (B : ℝ) ≤ 0 := by exact_mod_cast hB
    have hC' : (C : ℝ) ≤ 0 := by exact_mod_cast hC
    nlinarith [mul_neg_of_neg_of_pos hA' hp, mul_nonpos_of_nonpos_of_nonneg hB' hq.le,
      mul_nonpos_of_nonpos_of_nonneg hC' hr.le]
  exact ⟨key hAB hCA hp hq hr h, key hBC hAB hq hr hp (by linarith),
    key hCA hBC hr hp hq (by linarith)⟩

/-- The product of two consecutive integers is nonnegative. -/
theorem mul_nonneg_of_sub {m n : ℤ} (h : m - n = 1 ∨ n - m = 1) : 0 ≤ m * n := by
  rcases le_or_gt 0 m with hm | hm
  · rcases le_or_gt 0 n with hn | hn
    · exact mul_nonneg hm hn
    · have : m = 0 := by omega
      simp [this]
  · rcases le_or_gt n 0 with hn | hn
    · exact mul_nonneg_of_nonpos_of_nonpos hm.le hn
    · omega

/-- An integral vector at which three quadratic forms are nonnegative lies on one of the lines on
which two of them vanish. -/
theorem eq_zero_of_nonneg {x y : ℤ} (h1 : 0 ≤ y * (x + y)) (h2 : 0 ≤ x * (x + y))
    (h3 : 0 ≤ -(x * y)) : x = 0 ∨ y = 0 ∨ x + y = 0 := by
  by_contra! h
  obtain ⟨hx, hy, hxy⟩ := h
  have h4 : 0 ≤ (x * y) * (x + y) ^ 2 := by
    have := mul_nonneg h1 h2
    linarith
  have h5 : 0 < (x + y) ^ 2 := by positivity
  have h6 : 0 ≤ x * y := nonneg_of_mul_nonneg_left h4 h5
  exact mul_ne_zero hx hy (by omega)

/-- The product of two linear forms of determinant `1` or `-1` does not change its sign on the
vertices of a Farey triangle. -/
theorem nonneg_of_forms {a b c d : ℤ} (h : a * d - b * c = 1) {k l m n : ℤ}
    (hk : k * n - l * m = 1 ∨ k * n - l * m = -1) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 0 ≤ ((k * b + l * d) * (m * b + n * d) : ℤ) * p +
      ((k * a + l * c) * (m * a + n * c) : ℤ) * q +
      ((k * (b - a) + l * (d - c)) * (m * (b - a) + n * (d - c)) : ℤ) * r) :
    0 ≤ (k * b + l * d) * (m * b + n * d) ∧ 0 ≤ (k * a + l * c) * (m * a + n * c) ∧
      0 ≤ (k * (b - a) + l * (d - c)) * (m * (b - a) + n * (d - c)) := by
  have key : ∀ x y x' y' : ℤ, x * y' - y * x' = 1 ∨ x * y' - y * x' = -1 →
      0 ≤ ((k * x + l * y) * (m * x + n * y)) * ((k * x' + l * y') * (m * x' + n * y')) := by
    intro x y x' y' hx
    refine (mul_nonneg_of_sub (m := (k * x + l * y) * (m * x' + n * y'))
      (n := (m * x + n * y) * (k * x' + l * y')) ?_).trans_eq (by ring)
    have e : (k * x + l * y) * (m * x' + n * y') - (m * x + n * y) * (k * x' + l * y') =
        (k * n - l * m) * (x * y' - y * x') := by ring
    rw [← neg_sub ((k * x + l * y) * (m * x' + n * y')), e]
    rcases hk with hk | hk <;> rcases hx with hx | hx <;> simp [hk, hx]
  refine nonneg_of_combination (key _ _ _ _ (Or.inr ?_)) (key _ _ _ _ (Or.inl ?_))
    (key _ _ _ _ (Or.inr ?_)) hp hq hr hs
  · linear_combination -h
  · linear_combination h
  · linear_combination -h

/-- An element of the modular group that carries a point inside the standard triangle to a point of
the triangle is a rotation of the triangle. -/
theorem mem_zpowers_of_smul_mem {g : SL(2, ℤ)} {z : ℍ} (h0 : -1 < z.re) (h1 : z.re < 0)
    (h2 : 0 < Complex.normSq z + z.re) (hg : g • z ∈ standardTriangle) :
    g ∈ Subgroup.zpowers (S * T) := by
  obtain ⟨N, hN, e1, e2, e3⟩ := exists_smul_eq g z
  obtain ⟨hg0, hg1, hg2⟩ := hg
  have hdet := det_eq_one g
  have hp : 0 < z.re + 1 := by linarith
  have hr : 0 < -z.re := by linarith
  obtain ⟨a0, b0, c0⟩ := nonneg_of_forms hdet (k := 0) (l := 1) (m := 1) (n := 1) (by simp) hp h2 hr
    ((mul_nonneg hN.le (by linarith : 0 ≤ (g • z).re + 1)).trans_eq
      (by push_cast; linear_combination e1 + e2))
  obtain ⟨a1, b1, c1⟩ := nonneg_of_forms hdet (k := 1) (l := 0) (m := 1) (n := 1) (by simp) hp h2 hr
    ((mul_nonneg hN.le hg2).trans_eq (by push_cast; linear_combination e2 + e3))
  obtain ⟨a2, b2, c2⟩ := nonneg_of_forms hdet (k := -1) (l := 0) (m := 0) (n := 1) (by simp) hp h2
    hr ((mul_nonneg hN.le (by linarith : 0 ≤ -(g • z).re)).trans_eq
      (by push_cast; linear_combination -e2))
  have ha := eq_zero_of_nonneg (x := g 0 1) (y := g 1 1) (by linarith) (by linarith) (by linarith)
  have hb := eq_zero_of_nonneg (x := g 0 0) (y := g 1 0) (by linarith) (by linarith) (by linarith)
  have hc := eq_zero_of_nonneg (x := g 0 1 - g 0 0) (y := g 1 1 - g 1 0) (by linarith) (by linarith)
    (by linarith)
  have key (n : ℕ) {p q r s : ℤ} (h : ((S * T) ^ n).1 = !![p, q; r, s]) (h00 : g 0 0 = p)
      (h01 : g 0 1 = q) (h10 : g 1 0 = r) (h11 : g 1 1 = s) : g ∈ Subgroup.zpowers (S * T) := by
    rw [show g = (S * T) ^ n from Subtype.ext (by
      rw [h, Matrix.eta_fin_two g.1, h00, h01, h10, h11])]
    exact Subgroup.npow_mem_zpowers _ n
  rcases ha with h | h | h
  · have e : g 0 0 * g 1 1 = 1 := by rw [h] at hdet; linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 e with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact key 0 (p := 1) (q := 0) (r := 0) (s := 1) (by decide) e0 h (by omega) e1
    · exact key 3 (p := -1) (q := 0) (r := 0) (s := -1) (by decide) e0 h (by omega) e1
  · have e : g 0 1 * -g 1 0 = 1 := by rw [h] at hdet; linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 e with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact key 5 (p := 1) (q := 1) (r := -1) (s := 0) (by decide) (by omega) e0 (by omega) h
    · exact key 2 (p := -1) (q := -1) (r := 1) (s := 0) (by decide) (by omega) e0 (by omega) h
  · have e : g 1 1 * (g 0 0 + g 1 0) = 1 := by linear_combination hdet + g 1 0 * h
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 e with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact key 1 (p := 0) (q := -1) (r := 1) (s := 1) (by decide) (by omega) (by omega) (by omega)
        e0
    · exact key 4 (p := 0) (q := 1) (r := -1) (s := -1) (by decide) (by omega) (by omega) (by omega)
        e0

/-- The standard triangle of the upper half plane, with the vertices `0`, `∞` and `-1`,
parametrised by barycentric coordinates. -/
noncomputable def face : Surface.idealTriangle → ℍ :=
  stdFace (fun _ => 1) (fun _ => one_pos) 0

/-- The point of the standard triangle with given barycentric coordinates. -/
theorem eq_face_iff {z : ℍ} {y : Surface.idealTriangle} : z = face y ↔
    (y.1 0 + y.1 2) * z.re = -y.1 2 ∧ (y.1 0 + y.1 2) * Complex.normSq z = y.1 1 + y.1 2 := by
  obtain ⟨h0, -, h2, hs, -, h1, -⟩ := Surface.idealTriangle_facts y
  have h : (face y : ℂ) = kleinPoint (y.1 1 + y.1 2) (-y.1 2) (y.1 0 + y.1 2) := by
    rw [face, coe_stdFace, stdFacePoint, stdTri_eq]
    simp
  rw [UpperHalfPlane.ext_iff, h]
  exact eq_kleinPoint_iff (by linarith) z

/-- The barycentric coordinates in another order. -/
def shift (k : Fin 3) (y : Surface.idealTriangle) : Surface.idealTriangle :=
  ⟨fun i => y.1 (i + k), by
    rw [Surface.mem_idealTriangle_iff]
    refine ⟨fun i => Surface.idealTriangle_nonneg y.2 _, ?_, fun i => y.2.2 _⟩
    have h := Surface.idealTriangle_sum y.2 k
    rw [zero_add, add_comm 1, add_comm 2]
    exact h⟩

/-- A rotation of the standard triangle permutes the barycentric coordinates. -/
theorem smul_face (y : Surface.idealTriangle) : (S * T) • face y = face (shift 1 y) := by
  obtain ⟨N, hN, e1, e2, e3⟩ := exists_smul_eq (S * T) (face y)
  obtain ⟨h0, h1, h2, hs, -, l1, l2⟩ := Surface.idealTriangle_facts y
  obtain ⟨f1, f2⟩ := eq_face_iff.1 (rfl : face y = face y)
  have h00 : (S * T) 0 0 = 0 := by decide
  have h01 : (S * T) 0 1 = -1 := by decide
  have h10 : (S * T) 1 0 = 1 := by decide
  have h11 : (S * T) 1 1 = 1 := by decide
  simp only [h00, h01, h10, h11] at e1 e2 e3
  push_cast at e1 e2 e3
  have e4 : (y.1 0 + y.1 2) * N = y.1 1 + y.1 0 := by
    rw [e1]
    linear_combination f2 + 2 * f1
  have hc : y.1 0 + y.1 2 ≠ 0 := by linarith
  refine eq_face_iff.2 ⟨?_, ?_⟩
  · change (y.1 1 + y.1 0) * _ = -y.1 0
    rw [← e4]
    linear_combination (y.1 0 + y.1 2) * e2 - f1
  · change (y.1 1 + y.1 0) * _ = y.1 2 + y.1 0
    rw [← e4]
    linear_combination (y.1 0 + y.1 2) * e3

/-- Different barycentric coordinates give different points. -/
theorem face_injective : Function.Injective face :=
  stdFace_injective _ 0

/-- The points with barycentric coordinates are the points of the standard triangle. -/
theorem range_face : Set.range face = standardTriangle :=
  range_stdFace _ 0

/-- The rotations of the standard triangle permute the barycentric coordinates. -/
theorem pow_smul_face (k : Fin 3) (y : Surface.idealTriangle) :
    (S * T) ^ (k : ℕ) • face y = face (shift k y) := by
  fin_cases k
  · exact (one_smul _ _).trans (congrArg face (Subtype.ext (funext fun i => by simp [shift])))
  · exact (congrArg (· • face y) (pow_one (S * T))).trans (smul_face y)
  · refine (congrArg (· • face y) (pow_two (S * T))).trans ?_
    rw [mul_smul, smul_face, smul_face]
    refine congrArg face (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> rfl

/-- The side of the standard triangle on the imaginary axis. -/
theorem re_face_eq_zero_iff (y : Surface.idealTriangle) : (face y).re = 0 ↔ y.1 2 = 0 := by
  obtain ⟨h0, h1, h2, hs, -, l1, l2⟩ := Surface.idealTriangle_facts y
  obtain ⟨f1, f2⟩ := eq_face_iff.1 (rfl : face y = face y)
  constructor
  · intro h
    rw [h] at f1
    linarith
  · intro h
    rw [h, neg_zero] at f1
    exact (mul_eq_zero.1 f1).resolve_left (by linarith)

/-- The rotation about `i` exchanges the two ends of the side on the imaginary axis. -/
theorem S_smul_face_iff {y y' : Surface.idealTriangle} (h : y.1 2 = 0) :
    S • face y = face y' ↔ y'.1 2 = 0 ∧ y'.1 0 = y.1 1 ∧ y'.1 1 = y.1 0 := by
  have hy : (![y.1 1, y.1 0, 0] : Fin 3 → ℝ) ∈ Surface.idealTriangle := by
    obtain ⟨h0, h1, h2, hs, l0, l1, l2⟩ := Surface.idealTriangle_facts y
    rw [Surface.mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> simp [h0, h1]
    · simp only [Matrix.cons_val]
      linarith
    · fin_cases i <;> simp [l0.ne, l1.ne]
  have e : S • face y = face ⟨_, hy⟩ := by
    obtain ⟨N, hN, e1, e2, e3⟩ := exists_smul_eq S (face y)
    obtain ⟨f1, f2⟩ := eq_face_iff.1 (rfl : face y = face y)
    simp only [coe_S, Matrix.of_apply, Matrix.cons_val] at e1 e2 e3
    push_cast at e1 e2 e3
    rw [h, add_zero] at f1 f2
    have e4 : y.1 0 * N = y.1 1 := by
      rw [e1]
      linear_combination f2
    refine eq_face_iff.2 ⟨?_, ?_⟩
    · simp only [Matrix.cons_val]
      linear_combination y.1 0 * e2 - (S • face y).re * e4 - f1
    · simp only [Matrix.cons_val]
      linear_combination y.1 0 * e3 - Complex.normSq ↑(S • face y) * e4
  rw [e, face_injective.eq_iff]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h2, h0, h1⟩
    exact Surface.idealTriangle_ext h0.symm h1.symm h2.symm

/-- A point of the standard triangle that lies on none of its sides is an inner point. -/
theorem face_inner {y : Surface.idealTriangle} (h : ∀ i, y.1 i ≠ 0) :
    -1 < (face y).re ∧ (face y).re < 0 ∧ 0 < Complex.normSq (face y) + (face y).re := by
  obtain ⟨h0, h1, h2, hs, -, l1, l2⟩ := Surface.idealTriangle_facts y
  obtain ⟨f1, f2⟩ := eq_face_iff.1 (rfl : face y = face y)
  replace h0 := h0.lt_of_ne' (h 0)
  replace h1 := h1.lt_of_ne' (h 1)
  replace h2 := h2.lt_of_ne' (h 2)
  have hc : 0 < y.1 0 + y.1 2 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> refine lt_of_mul_lt_mul_left ?_ hc.le <;> linarith

/-- Two points of the standard triangle in the same orbit of the modular group are images of each
other under a rotation of the triangle, or they lie on two of its sides, and the element of the
modular group that carries one to the other exchanges the two triangles at the side. -/
theorem smul_face_eq {g : SL(2, ℤ)} {y y' : Surface.idealTriangle} (h : g • face y = face y') :
    g ∈ Subgroup.zpowers (S * T) ∨ ∃ k l : Fin 3, y.1 (k + 2) = 0 ∧ y'.1 (l + 2) = 0 ∧
      y'.1 l = y.1 (k + 1) ∧ y'.1 (l + 1) = y.1 k ∧
      ((S * T) ^ (l : ℕ) * g * ((S * T) ^ (k : ℕ))⁻¹ = S ∨
        (S * T) ^ (l : ℕ) * g * ((S * T) ^ (k : ℕ))⁻¹ = -S) := by
  by_cases hy : ∀ i, y.1 i ≠ 0
  · obtain ⟨h1, h2, h3⟩ := face_inner hy
    exact Or.inl (mem_zpowers_of_smul_mem h1 h2 h3 (by rw [h, ← range_face]; exact ⟨y', rfl⟩))
  by_cases hy' : ∀ i, y'.1 i ≠ 0
  · obtain ⟨h1, h2, h3⟩ := face_inner hy'
    refine Or.inl (inv_mem_iff.1 (mem_zpowers_of_smul_mem h1 h2 h3 ?_))
    rw [← h, inv_smul_smul, ← range_face]
    exact ⟨y, rfl⟩
  push Not at hy hy'
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := hy'
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i + 1, by fin_cases i <;> rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 2 := ⟨j + 1, by fin_cases j <;> rfl⟩
  have e : ((S * T) ^ (l : ℕ) * g * ((S * T) ^ (k : ℕ))⁻¹) • face (shift k y) =
      face (shift l y') := by
    rw [← pow_smul_face, ← pow_smul_face, ← h, mul_smul, mul_smul, inv_smul_smul]
  have h1 : (shift k y).1 2 = 0 := by rw [← hi, add_comm]; rfl
  have h2 : (shift l y').1 2 = 0 := by rw [← hj, add_comm]; rfl
  have hm := eq_of_re_eq_zero ((re_face_eq_zero_iff _).2 h1)
    (by rw [e]; exact (re_face_eq_zero_iff _).2 h2)
  generalize hR : (S * T) ^ (l : ℕ) * g * ((S * T) ^ (k : ℕ))⁻¹ = m at e hm ⊢
  rcases hm with hm | hm
  · left
    have hm' : m ∈ Subgroup.zpowers (S * T) := by
      rcases hm with rfl | rfl
      · exact one_mem _
      · rw [show (-1 : SL(2, ℤ)) = (S * T) ^ 3 by decide]
        exact Subgroup.npow_mem_zpowers _ 3
    rwa [← hR, Subgroup.mul_mem_cancel_right _ (inv_mem (Subgroup.npow_mem_zpowers _ _)),
      Subgroup.mul_mem_cancel_left _ (Subgroup.npow_mem_zpowers _ _)] at hm'
  · right
    have hS : S • face (shift k y) = face (shift l y') := by
      rcases hm with rfl | rfl
      · exact e
      · rwa [SL_neg_smul] at e
    obtain ⟨h3, h4, h5⟩ := (S_smul_face_iff h1).1 hS
    refine ⟨k, l, hi, hj, ?_, ?_, by rwa [hR]⟩
    · simpa [shift, add_comm] using h4
    · simpa [shift, add_comm] using h5

/-- The points of the standard triangle depend continuously on the barycentric coordinates. -/
theorem continuous_face : Continuous face := by
  refine isEmbedding_coe.continuous_iff.2 (continuous_iff_continuousAt.2 fun y => ?_)
  refine (continuousAt_stdFacePoint (fun _ => 1) 0 ?_).comp continuous_subtype_val.continuousAt
  obtain ⟨h0, h1, h2, hs, -, l1, l2⟩ := Surface.idealTriangle_facts y
  simp only [one_mul, zero_add]
  linarith

/-- The triangle of barycentric coordinates carries the topology of the standard triangle. -/
theorem isInducing_face : IsInducing face := by
  let κ : ℍ → Fin 3 → ℝ := fun z =>
    ![(z.re + 1) / (Complex.normSq z + z.re + 1),
      (Complex.normSq z + z.re) / (Complex.normSq z + z.re + 1),
      -z.re / (Complex.normSq z + z.re + 1)]
  have hpos (z : ℍ) : 0 < Complex.normSq z + z.re + 1 := by
    have h := z.im_pos
    have e : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply _
    nlinarith [sq_nonneg (z.re + 1 / 2)]
  have hre : Continuous UpperHalfPlane.re := continuous_re
  have hn : Continuous fun z : ℍ => Complex.normSq z :=
    Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe
  have hκ : Continuous κ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (hre.add continuous_const).div ((hn.add hre).add continuous_const) fun z => (hpos z).ne'
    · exact (hn.add hre).div ((hn.add hre).add continuous_const) fun z => (hpos z).ne'
    · exact hre.neg.div ((hn.add hre).add continuous_const) fun z => (hpos z).ne'
  refine IsInducing.of_comp continuous_face hκ ?_
  have e : κ ∘ face = Subtype.val := by
    funext y
    obtain ⟨f1, f2⟩ := eq_face_iff.1 (rfl : face y = face y)
    obtain ⟨h0, h1, h2, hs, -, l1, l2⟩ := Surface.idealTriangle_facts y
    have hc : y.1 0 + y.1 2 ≠ 0 := by linarith
    have h := hpos (face y)
    have e : (y.1 0 + y.1 2) * (Complex.normSq (face y) + (face y).re + 1) = 1 := by linarith
    funext i
    fin_cases i
    · change ((face y).re + 1) / _ = y.1 0
      rw [div_eq_iff h.ne']
      linear_combination -((face y).re + 1) * e + (Complex.normSq (face y) + (face y).re + 1) * f1
    · change (Complex.normSq (face y) + (face y).re) / _ = y.1 1
      rw [div_eq_iff h.ne']
      linear_combination -(Complex.normSq (face y) + (face y).re) * e +
        (Complex.normSq (face y) + (face y).re + 1) * (f1 + f2)
    · change -(face y).re / _ = y.1 2
      rw [div_eq_iff h.ne']
      linear_combination (face y).re * e - (Complex.normSq (face y) + (face y).re + 1) * f1
  rw [e]
  exact IsInducing.subtypeVal

/-- Every point of the upper half plane lies in a triangle of the Farey tessellation. -/
theorem exists_smul_face_eq (z : ℍ) : ∃ (g : SL(2, ℤ)) (y : Surface.idealTriangle),
    g • face y = z := by
  suffices h : ∃ g : SL(2, ℤ), g • z ∈ standardTriangle by
    obtain ⟨g, hg⟩ := h
    rw [← range_face] at hg
    obtain ⟨y, hy⟩ := hg
    exact ⟨g⁻¹, y, by rw [hy, inv_smul_smul]⟩
  obtain ⟨g, h1, h2⟩ := exists_smul_mem_fd z
  rw [abs_le] at h2
  rcases le_or_gt (g • z).re 0 with h | h
  · exact ⟨g, by linarith, h, by linarith⟩
  · refine ⟨T⁻¹ * g, ?_⟩
    rw [mul_smul]
    have e1 := re_T_inv_smul (z := g • z)
    have e2 := im_T_inv_smul (z := g • z)
    rw [Complex.normSq_apply, coe_re, coe_im] at h1
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Complex.normSq_apply, coe_re, coe_im, e1, e2]
    linarith

/-- Near a point of the imaginary axis the upper half plane is covered by the standard triangle and
its image on the other side of the axis. -/
theorem eventually_mem_or {z : ℍ} (hz : z.re = 0) :
    ∀ᶠ w in 𝓝 z, w ∈ standardTriangle ∨ S • w ∈ standardTriangle := by
  have hre : Continuous UpperHalfPlane.re := continuous_re
  have hn : Continuous fun z : ℍ => Complex.normSq z :=
    Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe
  have hP : 0 < Complex.normSq z := Complex.normSq_pos.2 z.ne_zero
  filter_upwards [hre.continuousAt.eventually_lt_const (show z.re < 1 by linarith),
    hre.continuousAt.eventually_const_lt (show -1 < z.re by linarith),
    (hn.add hre).continuousAt.eventually_const_lt (show 0 < Complex.normSq z + z.re by linarith),
    (hn.sub hre).continuousAt.eventually_const_lt (show 0 < Complex.normSq z - z.re by linarith)]
    with w h1 h2 h3 h4
  change 0 < Complex.normSq w + w.re at h3
  change 0 < Complex.normSq w - w.re at h4
  rcases le_or_gt w.re 0 with h | h
  · exact Or.inl ⟨h2.le, h, h3.le⟩
  · right
    obtain ⟨N, hN, e1, e2, e3⟩ := exists_smul_eq S w
    simp only [coe_S, Matrix.of_apply, Matrix.cons_val] at e1 e2 e3
    push_cast at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ hN <;> linarith

/-- The rotation about `i` preserves the imaginary axis. -/
theorem re_S_smul {z : ℍ} (h : z.re = 0) : (S • z).re = 0 := by
  obtain ⟨N, hN, -, e, -⟩ := exists_smul_eq S z
  simp only [coe_S, Matrix.of_apply, Matrix.cons_val, h] at e
  simpa [hN.ne'] using e

/-- The imaginary axis is a side of the standard triangle. -/
theorem mem_standardTriangle_of_re_eq_zero {z : ℍ} (h : z.re = 0) : z ∈ standardTriangle :=
  ⟨by linarith, h.le, by rw [h, add_zero]; exact Complex.normSq_nonneg _⟩

/-- The elements of the modular group act on the upper half plane by continuous maps. -/
theorem continuous_smul_modular (g : SL(2, ℤ)) : Continuous fun z : ℍ => g • z :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

/-- A set of points of a triangle of the tessellation that is open in the triangle contains the
points of the triangle near each of its points. -/
theorem exists_mem_nhds {U : Set ℍ} {g : SL(2, ℤ)} (hU : IsOpen {y | g • face y ∈ U})
    {y : Surface.idealTriangle} (hy : g • face y ∈ U) :
    ∀ᶠ w in 𝓝 (g • face y), g⁻¹ • w ∈ standardTriangle → w ∈ U := by
  have h := hU.mem_nhds hy
  rw [isInducing_face.nhds_eq_comap, Filter.mem_comap] at h
  obtain ⟨O, hO, hOU⟩ := h
  have hO' : O ∈ 𝓝 (g⁻¹ • g • face y) := by rwa [inv_smul_smul]
  filter_upwards [(continuous_smul_modular g⁻¹).continuousAt.preimage_mem_nhds hO'] with w hw hw'
  rw [← range_face] at hw'
  obtain ⟨y', hy'⟩ := hw'
  have h2 : y' ∈ face ⁻¹' O := by
    rw [Set.mem_preimage, hy']
    exact hw
  have h3 := hOU h2
  rwa [Set.mem_ofPred_eq, hy', smul_inv_smul] at h3

/-- The upper half plane carries the topology of the triangles of the Farey tessellation. -/
theorem isOpen_of_forall_isOpen {U : Set ℍ} (hU : ∀ g : SL(2, ℤ), IsOpen {y | g • face y ∈ U}) :
    IsOpen U := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  obtain ⟨g, y, rfl⟩ := exists_smul_face_eq z
  by_cases hy : ∀ i, y.1 i ≠ 0
  · obtain ⟨h1, h2, h3⟩ := face_inner hy
    have hre : Continuous UpperHalfPlane.re := continuous_re
    have hn : Continuous fun z : ℍ => Complex.normSq z :=
      Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe
    have hD : standardTriangle ∈ 𝓝 (g⁻¹ • g • face y) := by
      rw [inv_smul_smul]
      filter_upwards [hre.continuousAt.eventually_lt_const h2,
        hre.continuousAt.eventually_const_lt h1,
        (hn.add hre).continuousAt.eventually_const_lt h3] with w h1 h2 h3
      exact ⟨h2.le, h1.le, h3.le⟩
    filter_upwards [exists_mem_nhds (hU g) hz,
      (continuous_smul_modular g⁻¹).continuousAt.preimage_mem_nhds hD] with w hw hw'
    exact hw hw'
  · push Not at hy
    obtain ⟨i, hi⟩ := hy
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i + 1, by fin_cases i <;> rfl⟩
    have h0 : (face (shift k y)).re = 0 :=
      (re_face_eq_zero_iff _).2 (by rw [← hi, add_comm]; rfl)
    obtain ⟨h, hh⟩ : ∃ h : SL(2, ℤ), g • face y = h • face (shift k y) :=
      ⟨g * ((S * T) ^ (k : ℕ))⁻¹, by rw [← pow_smul_face, mul_smul, inv_smul_smul]⟩
    rw [hh] at hz ⊢
    obtain ⟨y', hy'⟩ : S • face (shift k y) ∈ Set.range face := by
      rw [range_face]
      exact mem_standardTriangle_of_re_eq_zero (re_S_smul h0)
    have e : h • face (shift k y) = (h * S⁻¹) • face y' := by
      rw [mul_smul, hy', inv_smul_smul]
    have h3 := exists_mem_nhds (hU h) hz
    have h4 := exists_mem_nhds (hU (h * S⁻¹)) (e ▸ hz)
    rw [← e] at h4
    have h5 := eventually_mem_or h0
    rw [← inv_smul_smul h (face (shift k y))] at h5
    filter_upwards [h3, h4, (continuous_smul_modular h⁻¹).continuousAt.eventually h5]
      with w h3 h4 h5
    rcases h5 with h5 | h5
    · exact h3 h5
    · exact h4 (by rwa [mul_inv_rev, inv_inv, mul_smul])

end Published2.Farey.Tessellation
