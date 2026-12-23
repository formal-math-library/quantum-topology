/-
Stability of cocompact groups of Moebius transformations.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Stability of cocompact groups

A homomorphism of a group to `SL(2, ℝ)` which acts properly and cocompactly on the half-plane keeps
doing so when it is moved a little, uniformly: along a path `a diag(e ^ t, e ^ -t)` the group brings
every point back to a compact set, and the products of the corresponding matrices of a nearby
homomorphism expand a cone of vectors.

## Main results

* `FurtherTheory.Faithful.exists_finset_moebius`: uniform proper discontinuity.
* `FurtherTheory.Faithful.exists_isCompact_moebius`: uniform cocompactness.
-/

open Complex Set Filter Topology Matrix
open UpperHalfPlane (upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The entries of the matrix are at most `C` in absolute value. -/
def IsBoundedBy (C : ℝ) (a : SL(2, ℝ)) : Prop :=
  ∀ i j, |a i j| ≤ C

/-- The entries of the matrix differ from those of the unit by at most `ε`. -/
def IsNear (ε : ℝ) (a : SL(2, ℝ)) : Prop :=
  ∀ i j, |a i j - (1 : SL(2, ℝ)) i j| ≤ ε

variable {C D ε : ℝ} {a b : SL(2, ℝ)}

/-- The entries of a product. -/
theorem mul_apply_fin_two (a b : SL(2, ℝ)) (i j : Fin 2) :
    (a * b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The entries of the inverse. -/
theorem inv_apply_fin_two (a : SL(2, ℝ)) :
    a⁻¹ 0 0 = a 1 1 ∧ a⁻¹ 0 1 = -a 0 1 ∧ a⁻¹ 1 0 = -a 1 0 ∧ a⁻¹ 1 1 = a 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The inverse has the same bound. -/
theorem IsBoundedBy.inv (h : IsBoundedBy C a) : IsBoundedBy C a⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := inv_apply_fin_two a
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [h1] using h 1 1
  · simpa [h2] using h 0 1
  · simpa [h3] using h 1 0
  · simpa [h4] using h 0 0

/-- The bound of a product. -/
theorem IsBoundedBy.mul (ha : IsBoundedBy C a) (hb : IsBoundedBy D b) :
    IsBoundedBy (2 * C * D) (a * b) := by
  intro i j
  have hC : 0 ≤ C := (abs_nonneg _).trans (ha 0 0)
  rw [mul_apply_fin_two]
  calc |a i 0 * b 0 j + a i 1 * b 1 j| ≤ |a i 0| * |b 0 j| + |a i 1| * |b 1 j| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ C * D + C * D := add_le_add
        (mul_le_mul (ha i 0) (hb 0 j) (abs_nonneg _) hC)
        (mul_le_mul (ha i 1) (hb 1 j) (abs_nonneg _) hC)
    _ = 2 * C * D := by ring

/-- A larger bound. -/
theorem IsBoundedBy.mono (h : IsBoundedBy C a) (hCD : C ≤ D) : IsBoundedBy D a :=
  fun i j => (h i j).trans hCD

/-- A conjugate of a matrix near the unit is near the unit. -/
theorem IsNear.conj (h : IsNear ε a) (hb : IsBoundedBy C b) :
    IsNear (4 * C ^ 2 * ε) (b⁻¹ * a * b) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0 0)
  have hi := hb.inv
  intro i j
  have e : (b⁻¹ * a * b) i j - (1 : SL(2, ℝ)) i j =
      b⁻¹ i 0 * (a 0 0 - 1) * b 0 j + b⁻¹ i 0 * a 0 1 * b 1 j + b⁻¹ i 1 * a 1 0 * b 0 j +
        b⁻¹ i 1 * (a 1 1 - 1) * b 1 j := by
    have h1 : (1 : SL(2, ℝ)) i j = b⁻¹ i 0 * b 0 j + b⁻¹ i 1 * b 1 j := by
      rw [← mul_apply_fin_two, inv_mul_cancel]
    rw [h1, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two]
    ring
  have key : ∀ x y z : ℝ, |x| ≤ C → |y| ≤ ε → |z| ≤ C → |x * y * z| ≤ C ^ 2 * ε := by
    intro x y z hx hy hz
    rw [abs_mul, abs_mul]
    calc |x| * |y| * |z| ≤ C * ε * C := by gcongr
      _ = C ^ 2 * ε := by ring
  have h00 : |a 0 0 - 1| ≤ ε := by simpa using h 0 0
  have h01 : |a 0 1| ≤ ε := by simpa using h 0 1
  have h10 : |a 1 0| ≤ ε := by simpa using h 1 0
  have h11 : |a 1 1 - 1| ≤ ε := by simpa using h 1 1
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_three _ _ _) le_rfl).trans ?_
  have k1 := key _ _ _ (hi i 0) h00 (hb 0 j)
  have k2 := key _ _ _ (hi i 0) h01 (hb 1 j)
  have k3 := key _ _ _ (hi i 1) h10 (hb 0 j)
  have k4 := key _ _ _ (hi i 1) h11 (hb 1 j)
  linarith

/-- The diagonal matrix with entries `e ^ t` and `e ^ -t`. -/
def diagExp (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp t, 0; 0, Real.exp (-t)], by
    rw [det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add, add_neg_cancel, Real.exp_zero]⟩

/-- The entries of the diagonal matrix. -/
theorem diagExp_apply (t : ℝ) : diagExp t 0 0 = Real.exp t ∧ diagExp t 0 1 = 0 ∧
    diagExp t 1 0 = 0 ∧ diagExp t 1 1 = Real.exp (-t) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The diagonal matrices form a one-parameter group. -/
theorem diagExp_add (s t : ℝ) : diagExp (s + t) = diagExp s * diagExp t := by
  obtain ⟨a1, a2, a3, a4⟩ := diagExp_apply s
  obtain ⟨b1, b2, b3, b4⟩ := diagExp_apply t
  obtain ⟨c1, c2, c3, c4⟩ := diagExp_apply (s + t)
  ext i j
  rw [mul_apply_fin_two]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, a1, a2, b1, b3, c1, Real.exp_add]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, a1, a2, b2, b4, c2]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, a3, a4, b1, b3, c3]; ring
  · simp only [Fin.mk_one, a3, a4, b2, b4, c4, neg_add, Real.exp_add]; ring

/-- The trivial diagonal matrix. -/
theorem diagExp_zero : diagExp 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagExp]

/-- The bound of a diagonal matrix. -/
theorem isBoundedBy_diagExp {t : ℝ} (ht : 0 ≤ t) : IsBoundedBy (Real.exp t) (diagExp t) := by
  obtain ⟨b1, b2, b3, b4⟩ := diagExp_apply t
  intro i j
  fin_cases i <;> fin_cases j
  · simp [b1]
  · simpa [b2] using (Real.exp_pos t).le
  · simpa [b3] using (Real.exp_pos t).le
  · simpa [b4] using by linarith

/-- The rotation matrix. -/
def turn (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq θ]⟩

/-- A rotation has entries at most one. -/
theorem isBoundedBy_turn (θ : ℝ) : IsBoundedBy 1 (turn θ) := by
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [turn] using Real.abs_cos_le_one θ
  · simpa [turn] using Real.abs_sin_le_one θ
  · simpa [turn] using Real.abs_sin_le_one θ
  · simpa [turn] using Real.abs_cos_le_one θ

/-- A matrix with orthogonal columns, the first not the shorter one, is a bounded matrix times a
diagonal one. -/
theorem exists_eq_mul_diagExp (h : a 0 0 * a 0 1 + a 1 0 * a 1 1 = 0)
    (h1 : 1 ≤ a 0 0 ^ 2 + a 1 0 ^ 2) :
    ∃ (k : SL(2, ℝ)) (t : ℝ), 0 ≤ t ∧ IsBoundedBy 1 k ∧ a = k * diagExp t := by
  have hdet : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by
    have := a.2
    rwa [det_fin_two] at this
  set r := Real.sqrt (a 0 0 ^ 2 + a 1 0 ^ 2) with hr
  have hr2 : r ^ 2 = a 0 0 ^ 2 + a 1 0 ^ 2 := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 h1
  have hr0 : 0 < r := by linarith
  have e1 : a 0 1 * r ^ 2 = -a 1 0 := by rw [hr2]; linear_combination a 0 0 * h - a 1 0 * hdet
  have e2 : a 1 1 * r ^ 2 = a 0 0 := by rw [hr2]; linear_combination a 1 0 * h + a 0 0 * hdet
  have hexp : Real.exp (Real.log r) = r := Real.exp_log hr0
  refine ⟨a * diagExp (-Real.log r), Real.log r, Real.log_nonneg hr1, ?_, ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := diagExp_apply (-Real.log r)
    rw [Real.exp_neg, hexp] at b1
    rw [neg_neg, hexp] at b4
    have k1 : |a 0 0| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg (a 1 0)])
    have k2 : |a 1 0| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg (a 0 0)])
    have k3 : a 0 1 * r = -a 1 0 * r⁻¹ := by field_simp; linarith
    have k4 : a 1 1 * r = a 0 0 * r⁻¹ := by field_simp; linarith
    have key : ∀ x : ℝ, |x| ≤ r → |x * r⁻¹| ≤ 1 := fun x hx => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hr0), ← div_eq_mul_inv, div_le_one hr0]
      exact hx
    intro i j
    rw [mul_apply_fin_two]
    fin_cases i <;> fin_cases j
    · simpa [b1, b3] using key _ k1
    · simpa [b2, b4, k3] using key _ k2
    · simpa [b1, b3] using key _ k2
    · simpa [b2, b4, k4] using key _ k1
  · rw [mul_assoc, ← diagExp_add, neg_add_cancel, diagExp_zero, mul_one]

/-- **Every matrix is diagonal up to two bounded ones.** -/
theorem exists_eq_mul_diagExp_mul (a : SL(2, ℝ)) :
    ∃ (k k' : SL(2, ℝ)) (t : ℝ), 0 ≤ t ∧ IsBoundedBy 1 k ∧ IsBoundedBy 1 k' ∧
      a = k * diagExp t * k' := by
  set f : ℝ → ℝ := fun θ => (a * turn θ) 0 0 * (a * turn θ) 0 1 +
    (a * turn θ) 1 0 * (a * turn θ) 1 1 with hf
  have hfe : f = fun θ => (a 0 0 * Real.cos θ + a 0 1 * Real.sin θ) *
      (a 0 0 * -Real.sin θ + a 0 1 * Real.cos θ) +
      (a 1 0 * Real.cos θ + a 1 1 * Real.sin θ) *
        (a 1 0 * -Real.sin θ + a 1 1 * Real.cos θ) := by
    funext θ
    simp only [hf, mul_apply_fin_two]
    rfl
  have hfc : Continuous f := by rw [hfe]; fun_prop
  have h2 : f (Real.pi / 2) = -f 0 := by rw [hfe]; simp; ring
  obtain ⟨θ, -, hθ⟩ : (0 : ℝ) ∈ f '' uIcc 0 (Real.pi / 2) := by
    refine intermediate_value_uIcc hfc.continuousOn ?_
    rw [h2, mem_uIcc]
    rcases le_total (f 0) 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  have main : ∀ (b m : SL(2, ℝ)), a = b * m → IsBoundedBy 1 m →
      b 0 0 * b 0 1 + b 1 0 * b 1 1 = 0 → 1 ≤ b 0 0 ^ 2 + b 1 0 ^ 2 →
      ∃ (k k' : SL(2, ℝ)) (t : ℝ), 0 ≤ t ∧ IsBoundedBy 1 k ∧ IsBoundedBy 1 k' ∧
        a = k * diagExp t * k' := by
    intro b m hb hm h0 h1
    obtain ⟨k, t, ht, hk, e⟩ := exists_eq_mul_diagExp h0 h1
    exact ⟨k, m, t, ht, hk, hm, by rw [← e, hb]⟩
  set b := a * turn θ with hb
  have hbe : a = b * (turn θ)⁻¹ := by rw [hb, mul_inv_cancel_right]
  rcases le_total 1 (b 0 0 ^ 2 + b 1 0 ^ 2) with h | h
  · exact main b _ hbe (isBoundedBy_turn θ).inv hθ h
  · have hdet : b 0 0 * b 1 1 - b 0 1 * b 1 0 = 1 := by
      have := b.2
      rwa [det_fin_two] at this
    set c := a * turn (θ + Real.pi / 2) with hc
    have ec : ∀ i, c i 0 = b i 1 ∧ c i 1 = -b i 0 := fun i => by
      have e1 : turn (θ + Real.pi / 2) 0 0 = turn θ 0 1 := Real.cos_add_pi_div_two θ
      have e2 : turn (θ + Real.pi / 2) 1 0 = turn θ 1 1 := Real.sin_add_pi_div_two θ
      have e3 : turn (θ + Real.pi / 2) 0 1 = -turn θ 0 0 := by
        simpa [turn] using Real.sin_add_pi_div_two θ
      have e4 : turn (θ + Real.pi / 2) 1 1 = -turn θ 1 0 := Real.cos_add_pi_div_two θ
      rw [hc, hb, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two, e1,
        e2, e3, e4]
      exact ⟨rfl, by ring⟩
    refine main c (turn (θ + Real.pi / 2))⁻¹ (by rw [hc, mul_inv_cancel_right])
      (isBoundedBy_turn _).inv ?_ ?_
    · rw [(ec 0).1, (ec 0).2, (ec 1).1, (ec 1).2]
      linear_combination -hθ
    · rw [(ec 0).1, (ec 1).1]
      have h3 : (b 0 0 ^ 2 + b 1 0 ^ 2) * (b 0 1 ^ 2 + b 1 1 ^ 2) = 1 := by
        have e0 : b 0 0 * b 0 1 + b 1 0 * b 1 1 = 0 := hθ
        linear_combination (b 0 0 * b 0 1 + b 1 0 * b 1 1) * e0 +
          (b 0 0 * b 1 1 - b 0 1 * b 1 0 + 1) * hdet
      nlinarith [sq_nonneg (b 0 1), sq_nonneg (b 1 1), sq_nonneg (b 0 0), sq_nonneg (b 1 0)]

variable {Γ : Type*} [Group Γ]

/-- **The cone is expanded.**  Let the group bring every matrix back to a bounded one, and let `ι'`
be near `ι₀` on the elements with matrices bounded by a constant.  Along a path
`a diag(e ^ t, e ^ -t)` the first row of the transported matrix grows. -/
theorem cone_expansion {ι₀ ι' : Γ →* SL(2, ℝ)} (hC : 1 ≤ C)
    (hco : ∀ b, ∃ γ, IsBoundedBy C (ι₀ γ * b))
    (hnear : ∀ γ, IsBoundedBy (2 * (2 * C * Real.exp 1) * C) (ι₀ γ) →
      IsNear (1 / (80 * C ^ 2)) ((ι' γ)⁻¹ * ι₀ γ))
    (ha : IsBoundedBy 1 a) {s : ℝ} (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ∀ γ, IsBoundedBy C (ι₀ γ * (a * diagExp (n * s))) →
      |(a⁻¹ * ((ι' γ)⁻¹ * ι₀ γ) * (a * diagExp (n * s))) 0 1| ≤
          |(a⁻¹ * ((ι' γ)⁻¹ * ι₀ γ) * (a * diagExp (n * s))) 0 0| ∧
        9 / 10 * (11 / 10) ^ n ≤
          |(a⁻¹ * ((ι' γ)⁻¹ * ι₀ γ) * (a * diagExp (n * s))) 0 0| := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hC2 : C ≤ C ^ 2 := by nlinarith
  have hC0 : 0 < C ^ 2 := by positivity
  induction n with
  | zero =>
    intro γ hγ
    rw [Nat.cast_zero, zero_mul, diagExp_zero, mul_one] at hγ ⊢
    have h1 : IsBoundedBy (2 * (2 * C * Real.exp 1) * C) (ι₀ γ) := by
      have := hγ.mul ha.inv
      rw [mul_inv_cancel_right] at this
      refine this.mono ?_
      nlinarith [mul_le_mul hC2 he zero_le_one hC0.le]
    have h2 := (hnear γ h1).conj ha
    have h3 : 4 * (1 : ℝ) ^ 2 * (1 / (80 * C ^ 2)) ≤ 1 / 20 := by
      rw [one_pow, mul_one, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h00 := (h2 0 0).trans h3
    have h01 := (h2 0 1).trans h3
    rw [show (1 : SL(2, ℝ)) 0 0 = 1 from rfl, abs_le] at h00
    rw [show (1 : SL(2, ℝ)) 0 1 = 0 from rfl, sub_zero] at h01
    have h4 := le_abs_self ((a⁻¹ * ((ι' γ)⁻¹ * ι₀ γ) * a) 0 0)
    exact ⟨by linarith, by rw [pow_zero, mul_one]; linarith⟩
  | succ n ih =>
    intro γ' hγ'
    obtain ⟨γ, hγ⟩ := hco (a * diagExp (n * s))
    obtain ⟨ih1, ih2⟩ := ih γ hγ
    have hb : a * diagExp ((n + 1 : ℕ) * s) = a * diagExp (n * s) * diagExp s := by
      rw [mul_assoc, ← diagExp_add]
      congr 2
      push_cast
      ring
    set b := a * diagExp (n * s) with hbdef
    set W := a⁻¹ * ((ι' γ)⁻¹ * ι₀ γ) * b with hW
    obtain ⟨δ, rfl⟩ : ∃ δ, γ' = δ * γ := ⟨γ' * γ⁻¹, (inv_mul_cancel_right γ' γ).symm⟩
    have h1 : IsBoundedBy (2 * (2 * C * Real.exp 1) * C) (ι₀ δ) := by
      have e : ι₀ δ = ι₀ (δ * γ) * (a * diagExp ((n + 1 : ℕ) * s)) * (diagExp s)⁻¹ *
          (ι₀ γ * b)⁻¹ := by
        rw [hb, map_mul]
        group
      rw [e]
      refine (hγ'.mul ((isBoundedBy_diagExp (by linarith)).inv.mono ?_)).mul hγ.inv
      exact Real.exp_le_exp.2 hs1
    have h2 := (hnear δ h1).conj hγ
    set M := (ι₀ γ * b)⁻¹ * ((ι' δ)⁻¹ * ι₀ δ) * (ι₀ γ * b) with hM
    have h3 : 4 * C ^ 2 * (1 / (80 * C ^ 2)) = 1 / 20 := by field_simp; norm_num
    rw [h3] at h2
    have e : a⁻¹ * ((ι' (δ * γ))⁻¹ * ι₀ (δ * γ)) * (a * diagExp ((n + 1 : ℕ) * s)) =
        W * M * diagExp s := by
      rw [hb, hW, hM, map_mul, map_mul]
      group
    obtain ⟨d1, d2, d3, d4⟩ := diagExp_apply s
    have e0 : (W * M * diagExp s) 0 0 = (W 0 0 * M 0 0 + W 0 1 * M 1 0) * Real.exp s := by
      rw [mul_apply_fin_two, mul_apply_fin_two, d1, d3]; ring
    have e1 : (W * M * diagExp s) 0 1 = (W 0 0 * M 0 1 + W 0 1 * M 1 1) * Real.exp (-s) := by
      rw [mul_apply_fin_two, mul_apply_fin_two W M 0 1, d2, d4]; ring
    have m00 := h2 0 0
    have m01 := h2 0 1
    have m10 := h2 1 0
    have m11 := h2 1 1
    rw [show (1 : SL(2, ℝ)) 0 0 = 1 from rfl] at m00
    rw [show (1 : SL(2, ℝ)) 0 1 = 0 from rfl, sub_zero] at m01
    rw [show (1 : SL(2, ℝ)) 1 0 = 0 from rfl, sub_zero] at m10
    rw [show (1 : SL(2, ℝ)) 1 1 = 1 from rfl] at m11
    have hw : 0 ≤ |W 0 0| := abs_nonneg _
    have l0 : 9 / 10 * |W 0 0| ≤ |W 0 0 * M 0 0 + W 0 1 * M 1 0| := by
      have k1 : |W 0 0| ≤ |W 0 0 * M 0 0 + W 0 1 * M 1 0| +
          (|W 0 0 * (M 0 0 - 1)| + |W 0 1 * M 1 0|) := by
        have e : W 0 0 = (W 0 0 * M 0 0 + W 0 1 * M 1 0) - (W 0 0 * (M 0 0 - 1) + W 0 1 * M 1 0) :=
          by ring
        calc |W 0 0| = _ := congrArg _ e
          _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      have k2 : |W 0 0 * (M 0 0 - 1)| ≤ |W 0 0| * (1 / 20) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left m00 hw
      have k3 : |W 0 1 * M 1 0| ≤ |W 0 0| * (1 / 20) := by
        rw [abs_mul]; exact mul_le_mul ih1 m10 (abs_nonneg _) hw
      linarith
    have l1 : |W 0 0 * M 0 1 + W 0 1 * M 1 1| ≤ 11 / 10 * |W 0 0| := by
      have k1 : |M 1 1| ≤ 21 / 20 := by
        have := abs_le.1 m11
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have k2 : |W 0 0 * M 0 1| ≤ |W 0 0| * (1 / 20) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left m01 hw
      have k3 : |W 0 1 * M 1 1| ≤ |W 0 0| * (21 / 20) := by
        rw [abs_mul]; exact mul_le_mul ih1 k1 (abs_nonneg _) hw
      have := abs_add_le (W 0 0 * M 0 1) (W 0 1 * M 1 1)
      linarith
    have hexp : 3 / 2 ≤ Real.exp s := by
      have := Real.add_one_le_exp s
      linarith
    have hexp' : Real.exp (-s) ≤ 2 / 3 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) hexp).trans (by norm_num)
    have hp : 0 < Real.exp (-s) := Real.exp_pos _
    rw [e, e0, e1, abs_mul, abs_mul, abs_of_pos (Real.exp_pos s), abs_of_pos hp]
    have u0 : 9 / 10 * |W 0 0| * (3 / 2) ≤
        |W 0 0 * M 0 0 + W 0 1 * M 1 0| * Real.exp s :=
      mul_le_mul l0 hexp (by norm_num) (abs_nonneg _)
    have u1 : |W 0 0 * M 0 1 + W 0 1 * M 1 1| * Real.exp (-s) ≤ 11 / 10 * |W 0 0| * (2 / 3) :=
      mul_le_mul l1 hexp' hp.le (by positivity)
    refine ⟨by linarith, ?_⟩
    rw [pow_succ]
    linarith

/-- An element with a bounded matrix for `ι'` has a bounded matrix for `ι₀`. -/
theorem bounded_of_near {ι₀ ι' : Γ →* SL(2, ℝ)} (hC : 1 ≤ C)
    (hco : ∀ b, ∃ γ, IsBoundedBy C (ι₀ γ * b))
    (hnear : ∀ γ, IsBoundedBy (2 * (2 * C * Real.exp 1) * C) (ι₀ γ) →
      IsNear (1 / (80 * C ^ 2)) ((ι' γ)⁻¹ * ι₀ γ)) {N : ℕ} (hN : 4 * D < 9 / 10 * (11 / 10) ^ N)
    (hN1 : 1 ≤ N) {δ : Γ} (h : IsBoundedBy D (ι' δ)) : IsBoundedBy (4 * Real.exp N) (ι₀ δ) := by
  obtain ⟨k, k', t, ht, hk, hk', e⟩ := exists_eq_mul_diagExp_mul (ι₀ δ)
  have main : t ≤ N := by
    rcases lt_or_ge t (1 / 2) with h2 | h2
    · have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    · have hn : 0 < ⌈t⌉₊ := Nat.ceil_pos.2 (by linarith)
      have hn' : (0 : ℝ) < ⌈t⌉₊ := by exact_mod_cast hn
      have hnt : t ≤ ⌈t⌉₊ := Nat.le_ceil t
      have hs : 1 / 2 ≤ t / ⌈t⌉₊ := by
        rw [div_le_div_iff₀ (by norm_num) hn', one_mul]
        rcases le_total t 1 with h1 | h1
        · have : ⌈t⌉₊ ≤ 1 := Nat.ceil_le.2 (by exact_mod_cast h1)
          have : (⌈t⌉₊ : ℝ) ≤ 1 := by exact_mod_cast this
          linarith
        · have := (Nat.ceil_lt_add_one ht).le
          linarith
      have hnts : (⌈t⌉₊ : ℝ) * (t / ⌈t⌉₊) = t := mul_div_cancel₀ t hn'.ne'
      have hγ : IsBoundedBy C (ι₀ δ⁻¹ * (k * diagExp (⌈t⌉₊ * (t / ⌈t⌉₊)))) := by
        rw [hnts, map_inv, e]
        have : (k * diagExp t * k')⁻¹ * (k * diagExp t) = k'⁻¹ := by group
        rw [this]
        exact hk'.inv.mono hC
      have h3 := (cone_expansion hC hco hnear hk hs ((div_le_one hn').2 hnt) _ _ hγ).2
      have h4 : k⁻¹ * ((ι' δ⁻¹)⁻¹ * ι₀ δ⁻¹) * (k * diagExp (⌈t⌉₊ * (t / ⌈t⌉₊))) =
          k⁻¹ * ι' δ * k'⁻¹ := by
        rw [hnts, map_inv, map_inv, e]
        group
      rw [h4] at h3
      have h5 := ((hk.inv.mul h).mul hk'.inv) 0 0
      have h6 : ⌈t⌉₊ < N := by
        by_contra hle
        have : (11 / 10 : ℝ) ^ N ≤ (11 / 10) ^ ⌈t⌉₊ :=
          pow_le_pow_right₀ (by norm_num) (not_lt.1 hle)
        linarith
      have : (⌈t⌉₊ : ℝ) < N := by exact_mod_cast h6
      linarith
  rw [e]
  refine ((hk.mul (isBoundedBy_diagExp ht)).mul hk').mono ?_
  have := Real.exp_le_exp.2 main
  linarith

/-- **Nearby homomorphisms bring every matrix back to a bounded one.** -/
theorem exists_bounded_of_near {ι₀ ι' : Γ →* SL(2, ℝ)} (hC : 1 ≤ C)
    (hco : ∀ b, ∃ γ, IsBoundedBy C (ι₀ γ * b))
    (hnear : ∀ γ, IsBoundedBy (2 * C * (2 * (C + 1) * Real.exp 1)) (ι₀ γ) →
      IsNear (1 / (2 * C)) (ι' γ * (ι₀ γ)⁻¹)) (b : SL(2, ℝ)) :
    ∃ γ, IsBoundedBy (2 * (C + 1) * 1) (ι' γ * b) := by
  obtain ⟨k, k', t, ht, hk, hk', rfl⟩ := exists_eq_mul_diagExp_mul b
  have hn : (0 : ℝ) < ⌈t⌉₊ + 1 := by positivity
  set s := t / (⌈t⌉₊ + 1) with hs
  have hs0 : 0 ≤ s := div_nonneg ht hn.le
  have hs1 : s ≤ 1 := (div_le_one hn).2 ((Nat.le_ceil t).trans (by linarith))
  have main : ∀ n : ℕ, ∃ γ, IsBoundedBy (C + 1) (ι' γ * (k * diagExp (n * s))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, ?_⟩
      rw [map_one, one_mul, Nat.cast_zero, zero_mul, diagExp_zero, mul_one]
      exact hk.mono (by linarith)
    | succ n ih =>
      obtain ⟨γ, hγ⟩ := ih
      have e : k * diagExp ((n + 1 : ℕ) * s) = k * diagExp (n * s) * diagExp s := by
        rw [mul_assoc, ← diagExp_add]
        congr 2
        push_cast
        ring
      set x := ι' γ * (k * diagExp (n * s)) with hx
      have h1 := hγ.mul ((isBoundedBy_diagExp hs0).mono (Real.exp_le_exp.2 hs1))
      obtain ⟨δ, hδ⟩ := hco (x * diagExp s)
      have h2 := hδ.mul h1.inv
      rw [mul_inv_cancel_right] at h2
      have h3 := hnear δ h2
      refine ⟨δ * γ, ?_⟩
      set y := ι₀ δ * (x * diagExp s) with hy
      set m := ι' δ * (ι₀ δ)⁻¹ with hm
      have e' : ι' (δ * γ) * (k * diagExp ((n + 1 : ℕ) * s)) = m * y := by
        rw [e, hm, hy, hx, map_mul]
        group
      rw [e']
      intro i j
      have e1 : (m * y) i j = y i j + ((m i 0 - (1 : SL(2, ℝ)) i 0) * y 0 j +
          (m i 1 - (1 : SL(2, ℝ)) i 1) * y 1 j) := by
        have h0 : y i j = (1 : SL(2, ℝ)) i 0 * y 0 j + (1 : SL(2, ℝ)) i 1 * y 1 j := by
          rw [← mul_apply_fin_two, one_mul]
        rw [mul_apply_fin_two, h0]
        ring
      have k1 : ∀ l, |(m i l - (1 : SL(2, ℝ)) i l) * y l j| ≤ 1 / 2 := fun l => by
        rw [abs_mul]
        calc _ ≤ 1 / (2 * C) * C := mul_le_mul (h3 i l) (hδ l j) (abs_nonneg _) (by positivity)
          _ = 1 / 2 := by field_simp
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add (hδ i j) ((abs_add_le _ _).trans ?_))
      linarith [k1 0, k1 1]
  obtain ⟨γ, hγ⟩ := main (⌈t⌉₊ + 1)
  refine ⟨γ, ?_⟩
  have e : ((⌈t⌉₊ + 1 : ℕ) : ℝ) * s = t := by
    push_cast
    rw [hs, mul_div_cancel₀ _ hn.ne']
  rw [e] at hγ
  have := hγ.mul hk'
  rwa [mul_assoc (ι' γ)] at this

/-- A matrix which moves a point of one compact set to another one is bounded. -/
theorem exists_isBoundedBy {K L : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ upperHalfPlaneSet)
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ C, 1 ≤ C ∧ ∀ a, ∀ z ∈ K, moebius a z ∈ L → IsBoundedBy C a := by
  have hKL := hK.union hL
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K ∪ L, m ≤ z.im := by
    rcases (K ∪ L).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by simp [h] at hz⟩
    · obtain ⟨z, hz, hmin⟩ := hKL.exists_isMinOn h Complex.continuous_im.continuousOn
      exact ⟨z.im, union_subset hKU hLU hz, fun w hw => hmin hw⟩
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ K ∪ L, ‖z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hKL.isBounded.exists_norm_le
    exact ⟨max M 1, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  -- the denominator is bounded
  set R := Real.sqrt (M / m) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨max 1 (M * R / m * M + M * R + R / m * M + R), le_max_left _ _, fun a z hz hw => ?_⟩
  have hz' := hKU hz
  have hden := denom_moebius_ne_zero a hz'
  have hzM := hM z (Or.inl hz)
  have hzm := hmK z (Or.inl hz)
  set D := (a 1 0 : ℂ) * z + (a 1 1 : ℂ) with hD
  set N := (a 0 0 : ℂ) * z + (a 0 1 : ℂ) with hN
  have hw' : moebius a z = N / D := rfl
  have him : (moebius a z).im * ‖D‖ ^ 2 = z.im := by
    have hdet : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by
      have := a.2
      rwa [det_fin_two] at this
    have h0 : (0 : ℝ) < normSq D := normSq_pos.2 hden
    rw [hw', Complex.sq_norm, Complex.div_im]
    have e1 : N.re = a 0 0 * z.re + a 0 1 := by simp [hN]
    have e2 : N.im = a 0 0 * z.im := by simp [hN]
    have e3 : D.re = a 1 0 * z.re + a 1 1 := by simp [hD]
    have e4 : D.im = a 1 0 * z.im := by simp [hD]
    field_simp
    rw [e1, e2, e3, e4]
    linear_combination z.im * hdet
  have hDR : ‖D‖ ≤ R := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hm]
    calc ‖D‖ ^ 2 * m ≤ ‖D‖ ^ 2 * (moebius a z).im :=
          mul_le_mul_of_nonneg_left (hmK _ (Or.inr hw)) (by positivity)
      _ = z.im := by rw [mul_comm, him]
      _ ≤ M := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans hzM
  have hNR : ‖N‖ ≤ M * R := by
    have e : N = moebius a z * D := by rw [hw', div_mul_cancel₀ _ hden]
    rw [e, norm_mul]
    exact mul_le_mul (hM _ (Or.inr hw)) hDR (norm_nonneg _) (by linarith)
  have key : ∀ x y : ℝ, |x| ≤ ‖(x : ℂ) * z + (y : ℂ)‖ / m ∧
      |y| ≤ ‖(x : ℂ) * z + (y : ℂ)‖ + |x| * M := by
    intro x y
    constructor
    · rw [le_div_iff₀ hm]
      calc |x| * m ≤ |x| * z.im := mul_le_mul_of_nonneg_left hzm (abs_nonneg _)
        _ = |((x : ℂ) * z + (y : ℂ)).im| := by
          rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, abs_mul,
            abs_of_pos (hm.trans_le hzm)]
        _ ≤ _ := Complex.abs_im_le_norm _
    · calc |y| = ‖((x : ℂ) * z + (y : ℂ)) - (x : ℂ) * z‖ := by
            rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖(x : ℂ) * z + (y : ℂ)‖ + ‖(x : ℂ) * z‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hzM (abs_nonneg _))
  obtain ⟨a1, a2⟩ := key (a 0 0) (a 0 1)
  obtain ⟨a3, a4⟩ := key (a 1 0) (a 1 1)
  have q1 : ‖N‖ / m ≤ M * R / m := by gcongr
  have q2 : ‖D‖ / m ≤ R / m := by gcongr
  have p1 : M * R / m ≤ M * R / m * M := le_mul_of_one_le_right (by positivity) hM1
  have p2 : R / m ≤ R / m * M := le_mul_of_one_le_right (by positivity) hM1
  have r1 : |a 0 0| * M ≤ M * R / m * M :=
    mul_le_mul_of_nonneg_right (a1.trans q1) (by linarith)
  have r2 : |a 1 0| * M ≤ R / m * M := mul_le_mul_of_nonneg_right (a3.trans q2) (by linarith)
  have p3 : 0 ≤ M * R := by positivity
  have p4 : 0 ≤ M * R / m := by positivity
  have p5 : 0 ≤ R / m := by positivity
  intro i j
  refine le_trans ?_ (le_max_right _ _)
  fin_cases i <;> fin_cases j
  · exact a1.trans (by linarith)
  · exact a2.trans (by linarith)
  · exact a3.trans (by linarith)
  · exact a4.trans (by linarith)

variable {Q : Type*} [TopologicalSpace Q] {q₀ : Q} {ι : Q → Γ →* SL(2, ℝ)}

/-- A continuous family of homomorphisms is near its member on a finite set. -/
theorem eventually_isNear (hι : ∀ γ i j, ContinuousAt (fun q => ι q γ i j) q₀) {S : Set Γ}
    (hS : S.Finite) (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 q₀, ∀ γ ∈ S, IsNear ε ((ι q γ)⁻¹ * ι q₀ γ) ∧ IsNear ε (ι q γ * (ι q₀ γ)⁻¹) := by
  refine (eventually_all_finite hS).2 fun γ _ => ?_
  have hinv : ∀ i j, ContinuousAt (fun q => (ι q γ)⁻¹ i j) q₀ := by
    have e : ∀ i j, (fun q => (ι q γ)⁻¹ i j) = fun q => ι q γ⁻¹ i j := fun i j => by
      simp only [map_inv]
    exact fun i j => (e i j) ▸ hι γ⁻¹ i j
  have h1 : ∀ i j, ContinuousAt (fun q => ((ι q γ)⁻¹ * ι q₀ γ) i j) q₀ := fun i j => by
    simp only [mul_apply_fin_two]
    exact ((hinv i 0).mul continuousAt_const).add ((hinv i 1).mul continuousAt_const)
  have h2 : ∀ i j, ContinuousAt (fun q => (ι q γ * (ι q₀ γ)⁻¹) i j) q₀ := fun i j => by
    simp only [mul_apply_fin_two]
    exact ((hι γ i 0).mul continuousAt_const).add ((hι γ i 1).mul continuousAt_const)
  have key : ∀ f : Q → SL(2, ℝ), (∀ i j, ContinuousAt (fun q => f q i j) q₀) → f q₀ = 1 →
      ∀ᶠ q in 𝓝 q₀, IsNear ε (f q) := by
    intro f hf h1
    have : ∀ i j, ∀ᶠ q in 𝓝 q₀, |f q i j - (1 : SL(2, ℝ)) i j| ≤ ε := fun i j => by
      have h2 : Tendsto (fun q => |f q i j - (1 : SL(2, ℝ)) i j|) (𝓝 q₀) (𝓝 0) := by
        have := ((hf i j).sub (continuousAt_const (y := (1 : SL(2, ℝ)) i j))).abs
        simpa [ContinuousAt, h1] using this
      exact (h2.eventually (gt_mem_nhds hε)).mono fun q hq => hq.le
    exact eventually_all.2 fun i => eventually_all.2 fun j => this i j
  exact (key _ h1 (inv_mul_cancel _)).and (key _ h2 (mul_inv_cancel _))

/-- The images of `i` under bounded matrices lie in a compact subset of the half-plane. -/
theorem exists_isCompact_moebius_I (D : ℝ) : ∃ M : Set ℂ, IsCompact M ∧ M ⊆ upperHalfPlaneSet ∧
    ∀ a, IsBoundedBy D a → moebius a I ∈ M := by
  refine ⟨Metric.closedBall 0 (4 * D ^ 2) ∩ {z | 1 / (2 * D ^ 2 + 1) ≤ z.im},
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im),
    fun z hz => lt_of_lt_of_le (show (0 : ℝ) < 1 / (2 * D ^ 2 + 1) by positivity) hz.2,
    fun a ha => ?_⟩
  have hdet : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by
    have := a.2
    rwa [det_fin_two] at this
  have hsq : ∀ i j, a i j ^ 2 ≤ D ^ 2 := fun i j => sq_le_sq' (abs_le.1 (ha i j)).1
    (abs_le.1 (ha i j)).2
  have hpos : 0 < a 1 0 ^ 2 + a 1 1 ^ 2 := by
    by_contra! h0
    have h1 : a 1 0 = 0 := by nlinarith [sq_nonneg (a 1 0), sq_nonneg (a 1 1)]
    have h2 : a 1 1 = 0 := by nlinarith [sq_nonneg (a 1 0), sq_nonneg (a 1 1)]
    rw [h1, h2] at hdet
    norm_num at hdet
  have hcs : 1 ≤ (a 0 0 ^ 2 + a 0 1 ^ 2) * (a 1 0 ^ 2 + a 1 1 ^ 2) := by
    nlinarith [sq_nonneg (a 0 0 * a 1 0 + a 0 1 * a 1 1)]
  have hn : ∀ x y : ℝ, ‖(x : ℂ) * I + (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [Complex.sq_norm, normSq_apply]
    simp
    ring
  have e : moebius a I = ((a 0 0 : ℂ) * I + (a 0 1 : ℂ)) / ((a 1 0 : ℂ) * I + (a 1 1 : ℂ)) := rfl
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, e]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_div, div_pow, hn, hn, div_le_iff₀ hpos]
    have h1 := hsq 0 0
    have h2 := hsq 0 1
    have h3 : 0 ≤ D ^ 2 := sq_nonneg D
    have h4 : 1 ≤ 2 * D ^ 2 * (a 1 0 ^ 2 + a 1 1 ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_right (by linarith) hpos.le)
    have h5 : D ^ 2 * 1 ≤ D ^ 2 * (2 * D ^ 2 * (a 1 0 ^ 2 + a 1 1 ^ 2)) :=
      mul_le_mul_of_nonneg_left h4 h3
    nlinarith [mul_nonneg (mul_nonneg h3 h3) hpos.le]
  · have him : (moebius a I).im = 1 / (a 1 0 ^ 2 + a 1 1 ^ 2) := by
      rw [e, Complex.div_im, ← Complex.sq_norm, hn]
      field_simp
      simp
      linarith
    rw [mem_ofPred_eq, him]
    exact one_div_le_one_div_of_le hpos (by linarith [hsq 1 0, hsq 1 1])

/-- Every point of the half-plane is the image of `i`. -/
theorem exists_moebius_I {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : ∃ b, moebius b I = z := by
  lift z to UpperHalfPlane using hz
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
  exact ⟨b, by rw [← hb, ← moebius_coe, UpperHalfPlane.coe_I]⟩

/-- A cocompact group brings every matrix back to a bounded one. -/
theorem exists_isBoundedBy_mul {ι₀ : Γ →* SL(2, ℝ)} (h : IsProperCocompact ι₀) :
    ∃ C, 1 ≤ C ∧ ∀ b, ∃ γ, IsBoundedBy C (ι₀ γ * b) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨K, hK, hKU, hcov⟩ := h.2
  obtain ⟨C, hC, hb⟩ := exists_isBoundedBy isCompact_singleton (singleton_subset_iff.2 hI) hK hKU
  refine ⟨C, hC, fun b => ?_⟩
  obtain ⟨γ, hγ⟩ := hcov _ (moebius_mem b hI)
  exact ⟨γ, hb _ I rfl (by rwa [moebius_mul _ _ hI])⟩

/-- Finitely many elements have bounded matrices. -/
theorem finite_isBoundedBy {ι₀ : Γ →* SL(2, ℝ)} (h : IsProperCocompact ι₀) (D : ℝ) :
    {γ | IsBoundedBy D (ι₀ γ)}.Finite := by
  obtain ⟨M, hM, hMU, hI⟩ := exists_isCompact_moebius_I D
  have h0 : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  exact (h.1 {I} M isCompact_singleton (singleton_subset_iff.2 h0) hM hMU).subset fun γ hγ =>
    ⟨I, rfl, hI _ hγ⟩

/-- **Elements with bounded matrices for a nearby homomorphism lie in one finite set.** -/
theorem exists_finset_forall_bounded (h : IsProperCocompact (ι q₀))
    (hι : ∀ γ i j, ContinuousAt (fun q => ι q γ i j) q₀) :
    ∃ S : ℝ → Finset Γ, ∀ᶠ q in 𝓝 q₀, ∀ D γ, IsBoundedBy D (ι q γ) → γ ∈ S D := by
  obtain ⟨C, hC, hco⟩ := exists_isBoundedBy_mul h
  have hN : ∀ D : ℝ, ∃ N : ℕ, 1 ≤ N ∧ 4 * D < 9 / 10 * (11 / 10) ^ N := fun D => by
    obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 11 / 10 by
      norm_num)).eventually_gt_atTop (10 / 9 * (4 * D))).and (eventually_ge_atTop 1) |>.exists
    exact ⟨N, hN.2, by linarith [hN.1]⟩
  choose N hN1 hN using hN
  refine ⟨fun D => (finite_isBoundedBy h (4 * Real.exp (N D))).toFinset, ?_⟩
  filter_upwards [eventually_isNear hι (finite_isBoundedBy h (2 * (2 * C * Real.exp 1) * C))
    (show 0 < 1 / (80 * C ^ 2) by positivity)] with q hq D γ hγ
  rw [Finite.mem_toFinset]
  exact bounded_of_near hC hco (fun γ hγ => (hq γ hγ).1) (hN D) (hN1 D) hγ

/-- **Uniform proper discontinuity.**  For nearby homomorphisms only finitely many elements move a
compact set to meet another one, and they lie in one finite set. -/
theorem exists_finset_moebius (h : IsProperCocompact (ι q₀))
    (hι : ∀ γ i j, ContinuousAt (fun q => ι q γ i j) q₀) {K L : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ S : Finset Γ, ∀ᶠ q in 𝓝 q₀, ∀ z ∈ K, ∀ γ, moebius (ι q γ) z ∈ L → γ ∈ S := by
  obtain ⟨S, hS⟩ := exists_finset_forall_bounded h hι
  obtain ⟨D, -, hD⟩ := exists_isBoundedBy hK hKU hL hLU
  exact ⟨S D, hS.mono fun q hq z hz γ hγ => hq D γ (hD _ z hz hγ)⟩

/-- **Uniform cocompactness.**  Nearby homomorphisms act properly and cocompactly, and one compact
set meets all orbits. -/
theorem exists_isCompact_moebius (h : IsProperCocompact (ι q₀))
    (hι : ∀ γ i j, ContinuousAt (fun q => ι q γ i j) q₀) :
    ∃ M : Set ℂ, IsCompact M ∧ M ⊆ upperHalfPlaneSet ∧ ∀ᶠ q in 𝓝 q₀, IsProperCocompact (ι q) ∧
      ∀ z ∈ upperHalfPlaneSet, ∃ γ, moebius (ι q γ) z ∈ M := by
  obtain ⟨C, hC, hco⟩ := exists_isBoundedBy_mul h
  obtain ⟨M, hM, hMU, hI⟩ := exists_isCompact_moebius_I (2 * (C + 1) * 1)
  obtain ⟨S, hS⟩ := exists_finset_forall_bounded h hι
  refine ⟨M, hM, hMU, ?_⟩
  filter_upwards [hS, eventually_isNear hι (finite_isBoundedBy h
    (2 * C * (2 * (C + 1) * Real.exp 1))) (show 0 < 1 / (2 * C) by positivity)] with q hq hq'
  have hcov : ∀ z ∈ upperHalfPlaneSet, ∃ γ, moebius (ι q γ) z ∈ M := fun z hz => by
    obtain ⟨b, rfl⟩ := exists_moebius_I hz
    obtain ⟨γ, hγ⟩ := exists_bounded_of_near hC hco (fun γ hγ => (hq' γ hγ).2) b
    exact ⟨γ, by rw [← moebius_mul _ _ (by simp [upperHalfPlaneSet])]; exact hI _ hγ⟩
  refine ⟨⟨fun K L hK hKU hL hLU => ?_, M, hM, hMU, hcov⟩, hcov⟩
  obtain ⟨D, -, hD⟩ := exists_isBoundedBy hK hKU hL hLU
  exact (S D).finite_toSet.subset fun γ ⟨z, hz, hγ⟩ => hq D γ (hD _ z hz hγ)

end FurtherTheory.Faithful

end
