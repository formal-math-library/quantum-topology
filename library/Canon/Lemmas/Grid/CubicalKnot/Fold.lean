/-
Lemmas only: the lattice is folded by the exponential function so that every level lies on a line.
-/
import Canon.Lemmas.Grid.CubicalKnot.Layers
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Folding the lattice

Take the level as height and `(ε x - z) + π i z` as the point of the plane of a level.  The maps
`w ↦ R_k (exp (τ w) - 1) / τ`, with `R_k` the rotation by `-π τ (k / 2 + 1)` at the level `k`,
fold the planes.  Along the whole motion the straight edges stay disjoint: the differences along
two edges of one layer are never opposite, as is seen from absolute values and imaginary parts
alone.  At `τ = 1`, after a translation in every plane, the vertices of a level lie on one line,
in the straightening order.

The drawing of the vertex `(x, y, z)` starts at the point `(y, x, z)`: with the order of
`Grid.Cubical.Precedes`, the first two coordinates are exchanged.

## Main results

* `Grid.Cubical.isEdgeEmbedding_foldPoint`: the folded drawings are embeddings.
* `Grid.Cubical.foldKey`, `Grid.Cubical.foldKey_lt`: the position on the line follows the order.
* `Grid.Cubical.nearIso_latticePoint_iff_foldPoint`: a lattice loop and its folded image have the
  same class.
-/

open Set Complex

open scoped Manifold

namespace Grid.Cubical

/-- The drawing of a vertex: its first two coordinates exchanged. -/
def latticePoint (v : Vertex) : EuclideanSpace ℝ (Fin 3) := !₂[(v.y : ℝ), (v.x : ℝ), (v.z : ℝ)]

/-- A point of a plane and a height as a point of space. -/
def spacePoint : (ℂ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.re, p.1.im, p.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

/-- The passage to space is injective. -/
theorem spacePoint_injective : Function.Injective spacePoint := by
  intro p q h
  have e₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
  have e₁ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h
  have e₂ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) h
  simp only [spacePoint, LinearMap.coe_mk, AddHom.coe_mk] at e₀ e₁ e₂
  exact Prod.ext (Complex.ext (by simpa using e₀) (by simpa using e₁)) (by simpa using e₂)

/-- The point of a vertex in the plane of its level. -/
noncomputable def foldExponent (ε : ℝ) (v : Vertex) : ℂ :=
  ((ε * v.x - v.z : ℝ) : ℂ) + ((Real.pi * v.z : ℝ) : ℂ) * I

/-- The rotation of the plane of the level `k` at the time `τ`. -/
noncomputable def foldTurn (τ : ℝ) (k : ℤ) : ℂ :=
  exp (((-(Real.pi * τ * ((k : ℝ) / 2 + 1)) : ℝ) : ℂ) * I)

/-- The folded point of a vertex in the plane of its level at the time `τ`. -/
noncomputable def foldValue (ε τ : ℝ) (v : Vertex) : ℂ :=
  foldTurn τ v.level * (foldExponent ε v * dslope Complex.exp 0 ((τ : ℂ) * foldExponent ε v))

/-- The folded drawing, translated by `g k` in the plane of the level `k`. -/
noncomputable def foldPoint (ε τ : ℝ) (g : ℤ → ℂ) (v : Vertex) : ℂ × ℝ :=
  (foldValue ε τ v + g v.level, (v.level : ℝ))

/-- The parameter `ε` is small for the vertices of `S`. -/
def IsSmallFor (ε : ℝ) (S : Set Vertex) : Prop :=
  0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ a ∈ S, ∀ b ∈ S, |ε * ((a.x : ℝ) - b.x)| ≤ 1 / 4

/-- A small parameter exists for finitely many vertices. -/
theorem exists_isSmallFor (S : Finset Vertex) : ∃ ε, IsSmallFor ε S := by
  obtain ⟨M, hM, hMle⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ a ∈ S, |(a.x : ℝ)| ≤ M :=
    ⟨1 + ∑ a ∈ S, |(a.x : ℝ)|, by
      linarith [Finset.sum_nonneg fun a (_ : a ∈ S) => abs_nonneg (a.x : ℝ)],
      fun a ha => by
        linarith [Finset.single_le_sum (fun b (_ : b ∈ S) => abs_nonneg (b.x : ℝ)) ha]⟩
  refine ⟨1 / (8 * M), by positivity, ?_, fun a ha b hb => ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [abs_mul, abs_of_pos (show 0 < 1 / (8 * M) by positivity), div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity)]
    calc |(a.x : ℝ) - b.x| ≤ |(a.x : ℝ)| + |(b.x : ℝ)| := abs_sub _ _
      _ ≤ 1 / 4 * (8 * M) := by linarith [hMle a ha, hMle b hb]

/-- The exponential part of a folded point. -/
theorem foldExponent_mul_dslope (ε τ : ℝ) (v : Vertex) :
    (τ : ℂ) * (foldExponent ε v * dslope Complex.exp 0 ((τ : ℂ) * foldExponent ε v)) =
      exp ((τ : ℂ) * foldExponent ε v) - 1 := by
  rcases eq_or_ne ((τ : ℂ) * foldExponent ε v) 0 with h | h
  · rw [← mul_assoc, h]
    simp
  · rw [← mul_assoc, dslope_of_ne _ h, slope_def_field, Complex.exp_zero, sub_zero,
      mul_div_cancel₀ _ h]

/-- At time zero nothing is folded. -/
theorem foldValue_zero (ε : ℝ) (v : Vertex) : foldValue ε 0 v = foldExponent ε v := by
  simp [foldValue, foldTurn, dslope_same, Complex.deriv_exp]

/-- The position of a vertex on the line of its level. -/
noncomputable def foldKey (ε : ℝ) (v : Vertex) : ℝ :=
  (-1 : ℝ) ^ v.z * Real.exp (ε * v.x - v.z)

/-- The exponential of the point of a vertex is its position on the line. -/
theorem exp_foldExponent (ε : ℝ) (v : Vertex) :
    exp (foldExponent ε v) = (foldKey ε v : ℂ) := by
  rw [foldExponent, Complex.exp_add, ← Complex.ofReal_exp,
    show ((Real.pi * v.z : ℝ) : ℂ) * I = (v.z : ℂ) * (Real.pi * I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, foldKey]
  push_cast
  ring

/-- At time one a folded point is the turned position less the turn. -/
theorem foldValue_one (ε : ℝ) (v : Vertex) :
    foldValue ε 1 v = foldTurn 1 v.level * (foldKey ε v : ℂ) - foldTurn 1 v.level := by
  have h := foldExponent_mul_dslope ε 1 v
  rw [Complex.ofReal_one, one_mul, one_mul] at h
  rw [foldValue, Complex.ofReal_one, one_mul, h, exp_foldExponent]
  ring

/-- Odd heights lie on the negative side and even heights on the positive one. -/
theorem foldKey_sign (ε : ℝ) (v : Vertex) :
    (v.z % 2 = 1 → foldKey ε v = -Real.exp (ε * v.x - v.z)) ∧
      (v.z % 2 = 0 → foldKey ε v = Real.exp (ε * v.x - v.z)) := by
  constructor <;> intro h
  · rw [foldKey, Odd.neg_one_zpow (Int.odd_iff.2 h), neg_one_mul]
  · rw [foldKey, Even.neg_one_zpow (Int.even_iff.2 h), one_mul]

/-- Within a level the positions increase in the straightening order. -/
theorem foldKey_lt {ε : ℝ} {S : Set Vertex} (hε : IsSmallFor ε S) {v w : Vertex} (hv : v ∈ S)
    (hw : w ∈ S) (h : PrecedesInLevel v w) : foldKey ε v < foldKey ε w := by
  obtain ⟨hpos, -, hdiff⟩ := hε
  have hd := abs_le.1 (hdiff v hv w hw)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [(foldKey_sign ε v).1 h1, (foldKey_sign ε w).2 h2]
    linarith [Real.exp_pos (ε * v.x - v.z), Real.exp_pos (ε * w.x - w.z)]
  · rw [(foldKey_sign ε v).1 h1, (foldKey_sign ε w).1 h2, neg_lt_neg_iff, Real.exp_lt_exp]
    rcases h3 with h3 | ⟨h3, h4⟩
    · have : (v.z : ℝ) + 1 ≤ w.z := by exact_mod_cast h3
      linarith
    · have : (w.x : ℝ) < v.x := by exact_mod_cast h4
      rw [h3]
      nlinarith
  · rw [(foldKey_sign ε v).2 h1, (foldKey_sign ε w).2 h2, Real.exp_lt_exp]
    rcases h3 with h3 | ⟨h3, h4⟩
    · have : (w.z : ℝ) + 1 ≤ v.z := by exact_mod_cast h3
      linarith
    · have : (v.x : ℝ) < w.x := by exact_mod_cast h4
      rw [h3]
      nlinarith

/-! ### The differences along two edges are never opposite -/

/-- The point `(1 - t) + t exp p e^{i φ}` has larger absolute value for larger `p`, but not by
more than the factor of the exponentials. -/
theorem normSq_lt_of_lt {t φ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hC : 0 ≤ Real.cos φ) {p q : ℝ}
    (h : p < q) :
    (1 - t) ^ 2 + 2 * t * (1 - t) * Real.exp p * Real.cos φ + t ^ 2 * Real.exp p ^ 2 <
        (1 - t) ^ 2 + 2 * t * (1 - t) * Real.exp q * Real.cos φ + t ^ 2 * Real.exp q ^ 2 ∧
      Real.exp p ^ 2 *
          ((1 - t) ^ 2 + 2 * t * (1 - t) * Real.exp q * Real.cos φ + t ^ 2 * Real.exp q ^ 2) <
        Real.exp q ^ 2 *
          ((1 - t) ^ 2 + 2 * t * (1 - t) * Real.exp p * Real.cos φ + t ^ 2 * Real.exp p ^ 2) := by
  have ha := Real.exp_pos p
  have hb := Real.exp_pos q
  have hab := Real.exp_lt_exp.2 h
  obtain ⟨h0, h1⟩ := ht
  have hc : 0 ≤ 2 * t * (1 - t) * Real.cos φ :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hC
  have hsq : Real.exp p ^ 2 < Real.exp q ^ 2 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hab.le hc,
      mul_lt_mul_of_pos_left hsq (sq_pos_of_pos h0)]
  · nlinarith [mul_lt_mul_of_pos_left hsq (sq_pos_of_pos (sub_pos.2 h1)),
      mul_le_mul_of_nonneg_left hab.le (mul_nonneg hc (mul_nonneg ha.le hb.le))]

/-- The squared absolute value of `(1 - t) + t a e^{i φ}`. -/
theorem normSq_step (t a φ : ℝ) :
    normSq (((1 - t : ℝ) : ℂ) + ((t * a : ℝ) : ℂ) * exp ((φ : ℂ) * I)) =
      (1 - t) ^ 2 + 2 * t * (1 - t) * a * Real.cos φ + t ^ 2 * a ^ 2 := by
  rw [normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]
  linear_combination (t * a) ^ 2 * Real.sin_sq_add_cos_sq φ

/-- The point `(1 - t) + t exp (τ p) e^{i φ}` does not vanish. -/
theorem step_ne_zero {t a φ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) (hC : 0 ≤ Real.cos φ) :
    0 < (1 - t) ^ 2 + 2 * t * (1 - t) * a * Real.cos φ + t ^ 2 * a ^ 2 := by
  obtain ⟨h0, h1⟩ := ht
  have : 0 ≤ 2 * t * (1 - t) * a * Real.cos φ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha.le) hC
  nlinarith [sq_pos_of_pos (sub_pos.2 h1), sq_nonneg (t * a)]

/-- The absolute values of two steps: `e^{τD}` times the first is the second only if `D` lies
strictly between zero and the difference of the exponents, and is zero if they agree. -/
theorem eq_or_lt_of_normSq_eq {τ t φ p q D : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hC : 0 ≤ Real.cos φ)
    (h : Real.exp (τ * D) ^ 2 * ((1 - t) ^ 2 + 2 * t * (1 - t) * Real.exp (τ * p) * Real.cos φ +
        t ^ 2 * Real.exp (τ * p) ^ 2) =
      (1 - t) ^ 2 + 2 * t * (1 - t) * Real.exp (τ * q) * Real.cos φ +
        t ^ 2 * Real.exp (τ * q) ^ 2) :
    (p = q ∧ D = 0) ∨ (p < q ∧ 0 < D ∧ D < q - p) ∨ (q < p ∧ q - p < D ∧ D < 0) := by
  have hN := fun r : ℝ => step_ne_zero (a := Real.exp r) ht (Real.exp_pos r) hC
  have key : ∀ x y : ℝ, Real.exp x ^ 2 < Real.exp y ^ 2 → x < y := fun x y hxy =>
    Real.exp_lt_exp.1 (lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos y).le hxy)
  have hN' := hN (τ * p)
  rcases lt_trichotomy p q with hpq | hpq | hpq
  · obtain ⟨h₁, h₂⟩ := normSq_lt_of_lt ht hC (mul_lt_mul_of_pos_left hpq hτ)
    rw [← h] at h₁ h₂
    have k₁ : (0 : ℝ) < τ * D := key 0 _ (by rw [Real.exp_zero]; nlinarith)
    have k₂ : τ * p + τ * D < τ * q :=
      key _ _ (by rw [Real.exp_add, mul_pow]; nlinarith)
    exact Or.inr (Or.inl ⟨hpq, by nlinarith, by nlinarith⟩)
  · subst hpq
    refine Or.inl ⟨rfl, ?_⟩
    have : Real.exp (τ * D) ^ 2 = 1 :=
      mul_right_cancel₀ hN'.ne' (by linear_combination h)
    have h2 : Real.exp (τ * D) = 1 :=
      (pow_eq_one_iff_of_nonneg (Real.exp_pos _).le (by norm_num)).1 this
    exact (mul_eq_zero.1 ((Real.exp_eq_one_iff _).1 h2)).resolve_left hτ.ne'
  · obtain ⟨h₁, h₂⟩ := normSq_lt_of_lt ht hC (mul_lt_mul_of_pos_left hpq hτ)
    rw [← h] at h₁ h₂
    have k₁ : τ * D < 0 := key _ 0 (by rw [Real.exp_zero]; nlinarith)
    have k₂ : τ * q < τ * p + τ * D :=
      key _ _ (by rw [Real.exp_add, mul_pow]; nlinarith)
    exact Or.inr (Or.inr ⟨hpq, by nlinarith, by nlinarith⟩)

/-- A steep edge against a flat one: the folded differences are not opposite. -/
theorem steep_flat_ne {τ t p q X : ℝ} {Z : ℤ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p ≤ 1 / 4) (hX : |X| ≤ 1 / 4) (hq : q = -1) (hp0 : 0 ≤ p)
    (h : exp (((τ * (X - Z) : ℝ) : ℂ) + ((τ * Real.pi * Z : ℝ) : ℂ) * I) *
        (((1 - t : ℝ) : ℂ) +
          ((t * Real.exp (τ * p) : ℝ) : ℂ) * exp (((-(Real.pi * τ / 2) : ℝ) : ℂ) * I)) =
      ((1 - t : ℝ) : ℂ) +
        ((t * Real.exp (τ * q) : ℝ) : ℂ) * exp (((Real.pi * τ / 2 : ℝ) : ℂ) * I)) : False := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  have hπ := Real.pi_pos
  have hS : 0 < Real.sin (Real.pi * τ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hC : 0 ≤ Real.cos (Real.pi * τ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hnorm := congrArg normSq h
  rw [map_mul, normSq_step, normSq_step, Real.cos_neg, normSq_eq_norm_sq, norm_exp] at hnorm
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero,
    add_zero] at hnorm
  have hD : q - p < X - Z ∧ X - Z < 0 := by
    rcases eq_or_lt_of_normSq_eq hτ0 ht hC hnorm with ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨-, h₂⟩
    · linarith
    · linarith
    · exact h₂
  have hX' := abs_le.1 hX
  have hZ : Z = 0 ∨ Z = 1 := by
    have h1 : (Z : ℝ) < 2 := by linarith
    have h2 : (-1 : ℝ) < Z := by linarith
    have h1' : Z < 2 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < Z := by exact_mod_cast h2
    omega
  have hA : 0 < Real.exp (τ * (X - Z)) := Real.exp_pos _
  rw [Complex.exp_add, ← ofReal_exp] at h
  rcases hZ with rfl | rfl
  · -- the imaginary parts have opposite signs
    have := congrArg Complex.im h
    simp only [Int.cast_zero, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_im,
      add_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re, Real.sin_neg,
      add_zero, zero_add] at this
    have e₁ : 0 < t * Real.exp (τ * p) * Real.sin (Real.pi * τ / 2) :=
      mul_pos (mul_pos ht.1 (Real.exp_pos _)) hS
    have e₂ : 0 < t * Real.exp (τ * q) * Real.sin (Real.pi * τ / 2) :=
      mul_pos (mul_pos ht.1 (Real.exp_pos _)) hS
    nlinarith [mul_pos hA e₁]
  · -- after a turn by half the angle they have opposite signs
    have e : exp (((τ * Real.pi * ((1 : ℤ) : ℝ) : ℝ) : ℂ) * I) =
        exp (((Real.pi * τ / 2 : ℝ) : ℂ) * I) * exp (((Real.pi * τ / 2 : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e' : exp (((Real.pi * τ / 2 : ℝ) : ℂ) * I) *
        exp (((-(Real.pi * τ / 2) : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    rw [e] at h
    have h' : ((Real.exp (τ * (X - ((1 : ℤ) : ℝ))) : ℝ) : ℂ) *
        (((1 - t : ℝ) : ℂ) * exp (((Real.pi * τ / 2 : ℝ) : ℂ) * I) +
          ((t * Real.exp (τ * p) : ℝ) : ℂ)) =
        ((1 - t : ℝ) : ℂ) * exp (((-(Real.pi * τ / 2) : ℝ) : ℂ) * I) +
          ((t * Real.exp (τ * q) : ℝ) : ℂ) := by
      linear_combination exp (((-(Real.pi * τ / 2) : ℝ) : ℂ) * I) * h +
        (-(((Real.exp (τ * (X - ((1 : ℤ) : ℝ))) : ℝ) : ℂ) *
            (((1 - t : ℝ) : ℂ) * exp (((Real.pi * τ / 2 : ℝ) : ℂ) * I) +
              ((t * Real.exp (τ * p) : ℝ) : ℂ))) -
          ((Real.exp (τ * (X - ((1 : ℤ) : ℝ))) : ℝ) : ℂ) *
            ((t * Real.exp (τ * p) : ℝ) : ℂ) *
            (exp (((Real.pi * τ / 2 : ℝ) : ℂ) * I) *
              exp (((-(Real.pi * τ / 2) : ℝ) : ℂ) * I)) +
          ((t * Real.exp (τ * q) : ℝ) : ℂ)) * e'
    have := congrArg Complex.im h'
    simp only [mul_im, add_im, mul_re, add_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_im,
      exp_ofReal_mul_I_re, Real.sin_neg, zero_mul, add_zero] at this
    have e₁ : 0 < (1 - t) * Real.sin (Real.pi * τ / 2) := mul_pos (sub_pos.2 ht.2) hS
    nlinarith [mul_pos hA e₁]

/-- The exponential of the difference of two points. -/
theorem exp_mul_foldExponent_sub (ε τ : ℝ) (a c : Vertex) :
    exp ((τ : ℂ) * foldExponent ε a) = exp ((τ : ℂ) * foldExponent ε c) *
      exp (((τ * (ε * ((a.x : ℝ) - c.x) - ((a.z - c.z : ℤ) : ℝ)) : ℝ) : ℂ) +
        ((τ * Real.pi * ((a.z - c.z : ℤ) : ℝ) : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_add]
  congr 1
  simp only [foldExponent]
  push_cast
  ring

/-- An upward edge: flat, or one step up and steep. -/
theorem Adjacent.cases_up {a b : Vertex} (h : Adjacent a b) (hl : b.level = a.level + 1) :
    (b.z = a.z ∧ (b.x = a.x + 1 ∨ b.x = a.x)) ∨ (b.z = a.z + 1 ∧ b.x = a.x) := by
  unfold Adjacent Vertex.level at *
  omega

/-- The turned exponential along an upward edge. -/
theorem exp_mul_foldExponent_up (ε τ : ℝ) {a b : Vertex} (h : Adjacent a b)
    (hl : b.level = a.level + 1) :
    ∃ p φ : ℝ, exp (((-(Real.pi * τ / 2) : ℝ) : ℂ) * I) * exp ((τ : ℂ) * foldExponent ε b) =
        exp ((τ : ℂ) * foldExponent ε a) *
          (((Real.exp (τ * p) : ℝ) : ℂ) * exp ((φ : ℂ) * I)) ∧
      ((b.z = a.z ∧ φ = -(Real.pi * τ / 2) ∧ p = ε * ((b.x : ℝ) - a.x) ∧
          (b.x = a.x + 1 ∨ b.x = a.x)) ∨
        (b.z = a.z + 1 ∧ b.x = a.x ∧ φ = Real.pi * τ / 2 ∧ p = -1)) := by
  rcases h.cases_up hl with ⟨hz, hx⟩ | ⟨hz, hx⟩
  · refine ⟨_, _, ?_, Or.inl ⟨hz, rfl, rfl, hx⟩⟩
    rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [foldExponent, hz]
    push_cast
    ring
  · refine ⟨_, _, ?_, Or.inr ⟨hz, hx, rfl, rfl⟩⟩
    rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [foldExponent, hz, hx]
    push_cast
    ring

/-- Two vertices of a level with the same exponent are equal. -/
theorem eq_of_real_exponent {ε : ℝ} {S : Set Vertex} (hε : IsSmallFor ε S) {a c : Vertex}
    (ha : a ∈ S) (hc : c ∈ S) (hk : a.level = c.level)
    (h : ε * ((a.x : ℝ) - c.x) - ((a.z - c.z : ℤ) : ℝ) = 0) : a = c := by
  have hd := abs_le.1 (hε.2.2 a ha c hc)
  have h1 : ((a.z - c.z : ℤ) : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < ((a.z - c.z : ℤ) : ℝ) := by linarith
  have h1' : a.z - c.z < 1 := by exact_mod_cast h1
  have h2' : (-1 : ℤ) < a.z - c.z := by exact_mod_cast h2
  have hz : a.z = c.z := by omega
  rw [hz, sub_self, Int.cast_zero, sub_zero, mul_eq_zero, sub_eq_zero] at h
  have hx : a.x = c.x := by exact_mod_cast h.resolve_left hε.1.ne'
  unfold Vertex.level at hk
  ext <;> omega

/-- **The folded differences along two edges of one layer are never opposite.** -/
theorem foldValue_sub_ne {ε τ : ℝ} {S : Set Vertex} (hε : IsSmallFor ε S)
    (hτ : τ ∈ Icc (0 : ℝ) 1) {a b c d : Vertex} (ha : a ∈ S) (hc : c ∈ S)
    (hab : Adjacent a b) (hcd : Adjacent c d) (hl : b.level = a.level + 1)
    (hl' : d.level = c.level + 1) (hk : a.level = c.level) (hne : a ≠ c) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) • (foldValue ε τ a - foldValue ε τ c) + t • (foldValue ε τ b - foldValue ε τ d) ≠
      0 := by
  intro h
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · -- nothing is folded
    rw [foldValue_zero, foldValue_zero, foldValue_zero, foldValue_zero] at h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp only [foldExponent, add_im, add_re, sub_re, sub_im, ofReal_re, ofReal_im, mul_re,
      mul_im, I_re, I_im, real_smul, zero_im, zero_re, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add] at hi hr
    have hzd : -1 ≤ (b.z - a.z) - (d.z - c.z) ∧ (b.z - a.z) - (d.z - c.z) ≤ 1 := by
      rcases hab.cases_up hl with ⟨e, -⟩ | ⟨e, -⟩ <;>
        rcases hcd.cases_up hl' with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
    have hz₁ : ((a.z - c.z : ℤ) : ℝ) + t * (((b.z - a.z) - (d.z - c.z) : ℤ) : ℝ) = 0 := by
      have := mul_left_cancel₀ Real.pi_ne_zero
        (show Real.pi * (((a.z - c.z : ℤ) : ℝ) + t * (((b.z - a.z) - (d.z - c.z) : ℤ) : ℝ)) =
          Real.pi * 0 by push_cast; linear_combination hi)
      exact this
    have hb₁ : (-1 : ℝ) ≤ (((b.z - a.z) - (d.z - c.z) : ℤ) : ℝ) := by exact_mod_cast hzd.1
    have hb₂ : (((b.z - a.z) - (d.z - c.z) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hzd.2
    have h1 : ((a.z - c.z : ℤ) : ℝ) < 1 := by nlinarith [ht.1, ht.2]
    have h2 : (-1 : ℝ) < ((a.z - c.z : ℤ) : ℝ) := by nlinarith [ht.1, ht.2]
    have h1' : a.z - c.z < 1 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < a.z - c.z := by exact_mod_cast h2
    have hz : a.z = c.z := by omega
    have hz' : b.z - a.z = d.z - c.z := by
      have : (((b.z - a.z) - (d.z - c.z) : ℤ) : ℝ) = 0 := by
        have h₀ : ((a.z - c.z : ℤ) : ℝ) = 0 := by rw [hz, sub_self, Int.cast_zero]
        rw [h₀, zero_add] at hz₁
        exact (mul_eq_zero.1 hz₁).resolve_left ht.1.ne'
      have : (b.z - a.z) - (d.z - c.z) = 0 := by exact_mod_cast this
      omega
    have hxd : -1 ≤ (b.x - a.x) - (d.x - c.x) ∧ (b.x - a.x) - (d.x - c.x) ≤ 1 := by
      rcases hab.cases_up hl with ⟨-, e | e⟩ | ⟨-, e⟩ <;>
        rcases hcd.cases_up hl' with ⟨-, e' | e'⟩ | ⟨-, e'⟩ <;> omega
    have hzR : (a.z : ℝ) = c.z := by exact_mod_cast hz
    have hzR' : (b.z : ℝ) = d.z := by exact_mod_cast (show b.z = d.z by omega)
    have hx₁ : ((a.x - c.x : ℤ) : ℝ) + t * (((b.x - a.x) - (d.x - c.x) : ℤ) : ℝ) = 0 := by
      have := mul_left_cancel₀ hε.1.ne'
        (show ε * (((a.x - c.x : ℤ) : ℝ) + t * (((b.x - a.x) - (d.x - c.x) : ℤ) : ℝ)) = ε * 0 by
          push_cast; linear_combination hr + (1 - t) * hzR + t * hzR')
      exact this
    have hb₁ : (-1 : ℝ) ≤ (((b.x - a.x) - (d.x - c.x) : ℤ) : ℝ) := by exact_mod_cast hxd.1
    have hb₂ : (((b.x - a.x) - (d.x - c.x) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hxd.2
    have h1 : ((a.x - c.x : ℤ) : ℝ) < 1 := by nlinarith [ht.1, ht.2]
    have h2 : (-1 : ℝ) < ((a.x - c.x : ℤ) : ℝ) := by nlinarith [ht.1, ht.2]
    have h1' : a.x - c.x < 1 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < a.x - c.x := by exact_mod_cast h2
    apply hne
    unfold Vertex.level at hk
    ext <;> omega
  -- the exponential form
  have e : ∀ v, (τ : ℂ) * foldValue ε τ v =
      foldTurn τ v.level * (exp ((τ : ℂ) * foldExponent ε v) - 1) := fun v => by
    rw [← foldExponent_mul_dslope, foldValue]
    ring
  have ht' : foldTurn τ (a.level + 1) =
      foldTurn τ a.level * exp (((-(Real.pi * τ / 2) : ℝ) : ℂ) * I) := by
    rw [foldTurn, foldTurn, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨p, φ, ep, hp⟩ := exp_mul_foldExponent_up ε τ hab hl
  obtain ⟨q, ψ, eq', hq⟩ := exp_mul_foldExponent_up ε τ hcd hl'
  have h' : exp ((τ : ℂ) * foldExponent ε a) *
      (((1 - t : ℝ) : ℂ) + ((t * Real.exp (τ * p) : ℝ) : ℂ) * exp ((φ : ℂ) * I)) =
      exp ((τ : ℂ) * foldExponent ε c) *
        (((1 - t : ℝ) : ℂ) + ((t * Real.exp (τ * q) : ℝ) : ℂ) * exp ((ψ : ℂ) * I)) := by
    have h1 := congrArg ((τ : ℂ) * ·) h
    simp only [real_smul, mul_add, mul_sub, mul_left_comm (τ : ℂ), e, mul_zero] at h1
    rw [hl, hl', ← hk, ht'] at h1
    refine mul_left_cancel₀ (show foldTurn τ a.level ≠ 0 from Complex.exp_ne_zero _) ?_
    simp only [ofReal_sub, ofReal_mul, ofReal_one] at h1 ⊢
    linear_combination h1 - foldTurn τ a.level * (t : ℂ) * ep +
      foldTurn τ a.level * (t : ℂ) * eq'
  have hX := hε.2.2 a ha c hc
  have hS : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ0, hτ.2⟩
  have hC : 0 ≤ Real.cos (Real.pi * τ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hτ.2]⟩
  rw [exp_mul_foldExponent_sub ε τ a c, mul_assoc] at h'
  have h'' := mul_left_cancel₀ (Complex.exp_ne_zero _) h'
  rcases hp with ⟨hza, hφ, hp, hxa⟩ | ⟨hza, hxa, hφ, hp⟩ <;>
    rcases hq with ⟨hzc, hψ, hq, hxc⟩ | ⟨hzc, hxc, hψ, hq⟩ <;> rw [hφ, hψ] at h''
  · -- two flat edges
    have hnorm := congrArg normSq h''
    rw [map_mul, normSq_step, normSq_step, Real.cos_neg, normSq_eq_norm_sq, norm_exp] at hnorm
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero,
      add_zero] at hnorm
    have hD := eq_or_lt_of_normSq_eq hτ0 ht hC hnorm
    have hpq : |q - p| ≤ ε := by
      rw [hp, hq, abs_le]
      rcases hxa with hxa | hxa <;> rcases hxc with hxc | hxc <;> rw [hxa, hxc] <;>
        constructor <;> push_cast <;> linarith [hε.1]
    obtain ⟨hpq1, hpq2⟩ := abs_le.1 hpq
    have hD' : |ε * ((a.x : ℝ) - c.x) - ((a.z - c.z : ℤ) : ℝ)| < ε := by
      rw [abs_lt]
      rcases hD with ⟨-, h₀⟩ | ⟨-, h₀, h₁⟩ | ⟨-, h₀, h₁⟩ <;> constructor <;> linarith [hε.1]
    obtain ⟨hD₁, hD₂⟩ := abs_lt.1 hD'
    obtain ⟨hX₁, hX₂⟩ := abs_le.1 hX
    have h1 : ((a.z - c.z : ℤ) : ℝ) < 1 := by linarith [hε.2.1]
    have h2 : (-1 : ℝ) < ((a.z - c.z : ℤ) : ℝ) := by linarith [hε.2.1]
    have h1' : a.z - c.z < 1 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < a.z - c.z := by exact_mod_cast h2
    have hz : a.z - c.z = 0 := by omega
    rw [hz, Int.cast_zero, sub_zero] at hD₁ hD₂
    have h3 : ((a.x - c.x : ℤ) : ℝ) < 1 := by push_cast; nlinarith [hε.1]
    have h4 : (-1 : ℝ) < ((a.x - c.x : ℤ) : ℝ) := by push_cast; nlinarith [hε.1]
    have h3' : a.x - c.x < 1 := by exact_mod_cast h3
    have h4' : (-1 : ℤ) < a.x - c.x := by exact_mod_cast h4
    apply hne
    unfold Vertex.level at hk
    ext <;> omega
  · -- the second edge is steep
    refine steep_flat_ne hS ht ?_ hX hq ?_ h''
    · rw [hp]
      rcases hxa with hxa | hxa <;> rw [hxa] <;> push_cast <;> linarith [hε.1, hε.2.1]
    · rw [hp]
      rcases hxa with hxa | hxa <;> rw [hxa] <;> push_cast <;> linarith [hε.1]
  · -- the first edge is steep
    refine steep_flat_ne (X := ε * ((c.x : ℝ) - a.x)) (Z := c.z - a.z) (p := q) (q := p) hS ht
      ?_ (hε.2.2 c hc a ha) hp ?_ ?_
    · rw [hq]
      rcases hxc with hxc | hxc <;> rw [hxc] <;> push_cast <;> linarith [hε.1, hε.2.1]
    · rw [hq]
      rcases hxc with hxc | hxc <;> rw [hxc] <;> push_cast <;> linarith [hε.1]
    · rw [← h'', ← mul_assoc, ← Complex.exp_add]
      conv_rhs => rw [← one_mul (((1 - t : ℝ) : ℂ) + _)]
      congr 1
      rw [← Complex.exp_zero]
      congr 1
      push_cast
      ring
  · -- two steep edges
    have hnorm := congrArg normSq h''
    rw [map_mul, normSq_step, normSq_step, normSq_eq_norm_sq, norm_exp] at hnorm
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero,
      add_zero] at hnorm
    rcases eq_or_lt_of_normSq_eq hτ0 ht hC hnorm with ⟨-, h₀⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact hne (eq_of_real_exponent hε ha hc hk h₀)
    · exact absurd h₁ (by rw [hp, hq]; exact lt_irrefl _)
    · exact absurd h₁ (by rw [hp, hq]; exact lt_irrefl _)

/-- **The folded drawings are embeddings**, whatever the translations in the levels. -/
theorem isEdgeEmbedding_foldPoint {ε τ : ℝ} {S : Set Vertex} (hε : IsSmallFor ε S)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (g : ℤ → ℂ) : IsEdgeEmbedding S (foldPoint ε τ g) := by
  refine isEdgeEmbedding_of_layered (LinearMap.snd ℝ ℂ ℝ) (LinearMap.fst ℝ ℂ ℝ) (fun v => rfl)
    (fun a ha b hb hk h => ?_) (fun a ha b _ c hc d _ hab hcd hl hl' hk hac _ t ht h => ?_)
  · simp only [LinearMap.fst_apply, foldPoint, hk, add_left_inj] at h
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · rw [foldValue_zero, foldValue_zero] at h
      have hr := congrArg Complex.re h
      simp only [foldExponent, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
        zero_mul, sub_zero, add_zero] at hr
      exact eq_of_real_exponent hε ha hb hk (by push_cast; linarith)
    · have e : exp ((τ : ℂ) * foldExponent ε a) = exp ((τ : ℂ) * foldExponent ε b) := by
        rw [foldValue, foldValue, hk] at h
        have h1 := congrArg ((τ : ℂ) * ·) (mul_left_cancel₀ (Complex.exp_ne_zero _) h)
        simp only [foldExponent_mul_dslope] at h1
        exact sub_left_inj.1 h1
      rw [exp_mul_foldExponent_sub ε τ a b] at e
      have e' := congrArg (‖·‖) (mul_eq_left₀ (Complex.exp_ne_zero _) |>.1 e)
      simp only [norm_one, norm_exp, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
        zero_mul, sub_zero, add_zero] at e'
      exact eq_of_real_exponent hε ha hb hk
        ((mul_eq_zero.1 ((Real.exp_eq_one_iff _).1 e')).resolve_left hτ0.ne')
  · simp only [LinearMap.fst_apply, foldPoint, hl, hl', ← hk, add_sub_add_right_eq_sub] at h
    exact foldValue_sub_ne hε hτ ha hc hab hcd hl hl' hk hac ht h

/-- Folding is continuous in time. -/
theorem continuous_foldValue (ε : ℝ) (v : Vertex) : Continuous fun τ => foldValue ε τ v := by
  have hd : Continuous (dslope Complex.exp 0) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · exact continuousAt_dslope_same.2 Complex.differentiable_exp.differentiableAt
    · exact (continuousAt_dslope_of_ne hz).2 Complex.continuous_exp.continuousAt
  unfold foldValue foldTurn
  fun_prop

/-! ### From the lattice to the folded drawing -/

/-- The lattice drawing recovered from the drawing by levels. -/
noncomputable def unfoldMap (ε : ℝ) : (ℂ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.2 - (p.1.re + p.1.im / Real.pi) / ε - p.1.im / Real.pi,
    (p.1.re + p.1.im / Real.pi) / ε, p.1.im / Real.pi]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring

/-- Unfolding the drawing by levels gives the lattice. -/
theorem unfoldMap_foldPoint_zero {ε : ℝ} (hε : ε ≠ 0) (v : Vertex) :
    unfoldMap ε (foldPoint ε 0 (fun _ => 0) v) = latticePoint v := by
  have hπ := Real.pi_ne_zero
  simp only [unfoldMap, LinearMap.coe_mk, AddHom.coe_mk, foldPoint, foldValue_zero, add_zero,
    foldExponent, latticePoint, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, zero_add, Vertex.level]
  ext i
  fin_cases i <;> simp <;> field_simp; ring

/-- Unfolding is injective. -/
theorem unfoldMap_injective {ε : ℝ} (hε : ε ≠ 0) : Function.Injective (unfoldMap ε) := by
  intro p q h
  have e₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
  have e₁ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h
  have e₂ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) h
  simp [unfoldMap, hε, Real.pi_ne_zero] at e₀ e₁ e₂
  rw [e₂] at e₁
  have e₁' : p.1.re = q.1.re := by linarith
  refine Prod.ext (Complex.ext e₁' e₂) ?_
  rw [e₁', e₂] at e₀
  linarith

/-- The drawing in the directions of `(y, x, z)` turned to those of `(x, z, y)`. -/
noncomputable def turnMap (s : ℝ) : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[(1 - s) * p 0 + s * p 1, (1 - s) * p 1 + s * p 2, (1 - s) * p 2 + s * p 0]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring

/-- The turn is injective. -/
theorem turnMap_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Function.Injective (turnMap s) := by
  refine (injective_iff_map_eq_zero _).2 fun p h => ?_
  have e₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
  have e₁ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h
  have e₂ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) h
  simp [turnMap] at e₀ e₁ e₂
  obtain ⟨h0, h1⟩ := hs
  have hd : (1 - s) ^ 3 + s ^ 3 ≠ 0 := by nlinarith [sq_nonneg (2 * s - 1)]
  have k₀ : ((1 - s) ^ 3 + s ^ 3) * p 0 = 0 := by
    linear_combination (1 - s) ^ 2 * e₀ - s * (1 - s) * e₁ + s ^ 2 * e₂
  have k₁ : ((1 - s) ^ 3 + s ^ 3) * p 1 = 0 := by
    linear_combination (1 - s) ^ 2 * e₁ - s * (1 - s) * e₂ + s ^ 2 * e₀
  have k₂ : ((1 - s) ^ 3 + s ^ 3) * p 2 = 0 := by
    linear_combination (1 - s) ^ 2 * e₂ - s * (1 - s) * e₀ + s ^ 2 * e₁
  ext i
  fin_cases i
  · simpa using (mul_eq_zero.1 k₀).resolve_left hd
  · simpa using (mul_eq_zero.1 k₁).resolve_left hd
  · simpa using (mul_eq_zero.1 k₂).resolve_left hd

/-- The shear from `(x, z, y)` to the coordinates by levels. -/
noncomputable def shearMap (ε s : ℝ) :
    (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[((1 - s) + s * ε) * p 1 - s * p 2, ((1 - s) + s * Real.pi) * p 2,
    p 0 + s * p 1 + s * p 2]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring

/-- The shear is injective. -/
theorem shearMap_injective {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Injective (shearMap ε s) := by
  refine (injective_iff_map_eq_zero _).2 fun p h => ?_
  have e₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
  have e₁ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h
  have e₂ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) h
  simp [shearMap] at e₀ e₁ e₂
  obtain ⟨h0, h1⟩ := hs
  have hb : 0 < (1 - s) + s * Real.pi := by nlinarith [Real.two_le_pi]
  have ha : 0 < (1 - s) + s * ε := by
    rcases h1.eq_or_lt with rfl | h1'
    · simpa using hε
    · have : 0 ≤ s * ε := mul_nonneg h0 hε.le
      linarith
  have k₂ : p 2 = 0 := by
    rcases e₁ with e₁ | e₁
    · exact absurd e₁ hb.ne'
    · exact e₁
  rw [k₂, mul_zero, sub_zero] at e₀
  have k₁ : p 1 = 0 := (mul_eq_zero.1 e₀).resolve_left ha.ne'
  rw [k₁, k₂] at e₂
  ext i
  fin_cases i
  · simpa using e₂
  · simpa using k₁
  · simpa using k₂

/-- The drawing of the lattice is an embedding. -/
theorem isEdgeEmbedding_latticePoint {ε : ℝ} {S : Set Vertex} (hε : IsSmallFor ε S) :
    IsEdgeEmbedding S latticePoint := by
  have := (isEdgeEmbedding_foldPoint hε ⟨le_rfl, zero_le_one⟩ (fun _ => 0)).map _
    (unfoldMap_injective hε.1.ne')
  simpa only [unfoldMap_foldPoint_zero hε.1.ne'] using this

/-- **A lattice loop and its folded image have the same class.** -/
theorem nearIso_latticePoint_iff_foldPoint {ε : ℝ} {S : Set Vertex} (hε : IsSmallFor ε S)
    {m : ℕ} {u : Fin (m + 1) → Vertex} (hu : Function.Injective u) (hS : ∀ r, u r ∈ S)
    (hadj : ∀ r, Adjacent (u r) (u (r + 1))) (hm : 2 ≤ m)
    {L : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1} :
    Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r => latticePoint (u r)) L ↔
      Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r =>
        spacePoint (foldTurn 1 (u r).level * (foldKey ε (u r) : ℂ), ((u r).level : ℝ))) L := by
  have hbase := isEdgeEmbedding_latticePoint hε
  -- turn
  have h₁ := nearIso_iff_of_forall_isEdgeEmbedding (fun s v => turnMap s (latticePoint v))
    (fun v => by
      apply Continuous.continuousOn
      simp only [turnMap, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s hs => hbase.map _ (turnMap_injective hs)) hu hS hadj hm (L := L)
  have e₁ : ∀ v, turnMap 0 (latticePoint v) = latticePoint v := fun v => by
    ext i; fin_cases i <;> simp [turnMap]
  -- shear
  have h₂ := nearIso_iff_of_forall_isEdgeEmbedding
    (fun s v => shearMap ε s (latticePoint v))
    (fun v => by
      apply Continuous.continuousOn
      simp only [shearMap, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s hs => hbase.map _ (shearMap_injective hε.1 hs)) hu hS hadj hm (L := L)
  have e₂ : ∀ v, turnMap 1 (latticePoint v) = shearMap ε 0 (latticePoint v) := fun v => by
    ext i; fin_cases i <;> simp [turnMap, shearMap]
  have e₃ : ∀ v, shearMap ε 1 (latticePoint v) =
      spacePoint (foldPoint ε 0 (fun _ => 0) v) := fun v => by
    ext i
    fin_cases i <;> simp [shearMap, spacePoint, latticePoint, foldPoint, foldValue_zero,
      foldExponent, Vertex.level]
    ring
  -- fold
  have h₃ := nearIso_iff_of_forall_isEdgeEmbedding
    (fun s v => spacePoint (foldPoint ε s (fun _ => 0) v))
    (fun v => by
      exact (spacePoint.continuous_of_finiteDimensional.comp
        (((continuous_foldValue ε v).add continuous_const).prodMk continuous_const)).continuousOn)
    (fun s hs => (isEdgeEmbedding_foldPoint hε hs _).map _ spacePoint_injective) hu hS hadj hm
    (L := L)
  -- translate
  have h₄ := nearIso_iff_of_forall_isEdgeEmbedding
    (fun s v => spacePoint (foldPoint ε 1 (fun k => (s : ℂ) * foldTurn 1 k) v))
    (fun v => by
      apply Continuous.continuousOn
      simp only [spacePoint, foldPoint, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s _ => (isEdgeEmbedding_foldPoint hε ⟨zero_le_one, le_rfl⟩ _).map _ spacePoint_injective)
    hu hS hadj hm (L := L)
  have e₄ : ∀ v, spacePoint (foldPoint ε 1 (fun k => ((1 : ℝ) : ℂ) * foldTurn 1 k) v) =
      spacePoint (foldTurn 1 v.level * (foldKey ε v : ℂ), (v.level : ℝ)) := fun v => by
    rw [foldPoint, foldValue_one, Complex.ofReal_one, one_mul, sub_add_cancel]
  simp only [e₁, e₂, e₃, e₄, Complex.ofReal_zero, zero_mul] at h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (h₃.trans h₄))

end Grid.Cubical
