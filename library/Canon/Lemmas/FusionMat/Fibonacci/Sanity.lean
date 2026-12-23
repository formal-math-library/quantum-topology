/-
Tests for the parameters of the Fibonacci categories.
-/
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.FusionMat.FibonacciModular
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.YangLee.StringNet
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for the parameters of the Fibonacci categories

The parameters are exactly the solutions of the pentagon equation with a symmetric block
`F^{τττ}_τ = [[a, b], [b, -a]]`; over an algebraically closed field they give, up to gauge,
every solution with trivial unit blocks.  Over `ℂ` there are four: the Fibonacci values
`(φ⁻¹, ±φ^{-1/2})` and the Yang-Lee values `(-φ, ±i√φ)`, and only the first ones give a unitary
block in some gauge.
-/

noncomputable section

open CategoryTheory MonoidalCategory Real
open scoped goldenRatio

namespace FurtherTheory.FibonacciDatumSanity

open FSymbol FSymbol.Fibonacci

/-! ### The pentagon equation -/

/-- The Fibonacci F-symbols with an arbitrary block `[[p, q], [r, t]]` at `τττ → τ` and `1` on
every other admissible label. -/
def blockSymbol {k : Type*} [Field k] (p q r t : k) (i j l m x y : Fin 2) : k :=
  if fusion i j x ∧ fusion x l m ∧ fusion j l y ∧ fusion i y m then
    if i = 1 ∧ j = 1 ∧ l = 1 ∧ m = 1 then !![p, q; r, t] x y else 1
  else 0

variable {k : Type*} [Field k]

/-- The symmetric block gives the Fibonacci F-symbols. -/
theorem blockSymbol_symmetric (a b : k) : blockSymbol a b b (-a) = fSymbol a b := by
  funext i j l m x y
  fin_cases x <;> fin_cases y <;> simp [blockSymbol, fSymbol]

-- The converse is checked on each of the 512 tuples of labels, one `simp` each.
set_option maxHeartbeats 8000000 in
/-- An arbitrary block solves the pentagon equation exactly when it is `[[p, q], [r, -p]]` with
`q r = p` and `p² + p = 1`. -/
theorem pentagon_blockSymbol_iff (p q r t : k) :
    Pentagon (blockSymbol p q r t) ↔ t = -p ∧ q * r = p ∧ p * p + p = 1 := by
  constructor
  · intro h
    have h1 := h 1 1 1 1 1 0 1 1 0
    have h2 := h 1 1 1 1 0 0 1 0 1
    have h3 := h 1 1 1 1 0 0 1 1 1
    simp [blockSymbol, fusion, Fin.sum_univ_two] at h1 h2 h3
    have hqr : q * r = p := by grind
    have hq : p * p + p = 1 := by grind
    have hp : p ≠ 0 := by rintro rfl; simp at hq
    have hq0 : q ≠ 0 := by rintro rfl; exact hp (by simpa using hqr.symm)
    exact ⟨mul_left_cancel₀ hq0 (by grind), hqr, hq⟩
  · rintro ⟨rfl, hqr, hp⟩ i j l w v x y u z
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases w <;> fin_cases v <;>
      fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases z <;>
      simp [blockSymbol, fusion, Fin.sum_univ_two] <;> grind

/-- A pair `(a, b)` gives parameters exactly when the F-symbols with the block
`[[a, b], [b, -a]]` satisfy the pentagon equation. -/
theorem pentagon_iff_exists_datum (a b : k) :
    Pentagon (fSymbol a b) ↔ ∃ d : Datum k, d.a = a ∧ d.b = b := by
  rw [← blockSymbol_symmetric, pentagon_blockSymbol_iff]
  constructor
  · rintro ⟨-, hb, ha⟩
    exact ⟨⟨a, b, hb, ha⟩, rfl, rfl⟩
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨rfl, d.b_mul_self, d.a_mul_self_add⟩

/-- The gauge that rescales the basis vector of the channel `1` of `τ ⊗ τ` by `c`. -/
def channelGauge (c : kˣ) (i j l : Fin 2) : kˣ :=
  if i = 1 ∧ j = 1 ∧ l = 0 then c else 1

/-- This gauge does not touch the channels with the unit. -/
theorem unitalGauge_channelGauge (c : kˣ) : UnitalGauge 0 (channelGauge c) := by
  intro i
  fin_cases i <;> simp [channelGauge]

/-- Rescaling by `c` multiplies the two off-diagonal entries by `c` and `c⁻¹`. -/
theorem gauge_channelGauge (c : kˣ) (a b : k) :
    FSymbol.gauge (channelGauge c) (fSymbol a b) = blockSymbol a (c * b) (c⁻¹ * b) (-a) := by
  funext i j l m x y
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> fin_cases x <;>
    fin_cases y <;> simp [FSymbol.gauge, channelGauge, blockSymbol, fSymbol, fusion]

/-- Over an algebraically closed field the pentagon solutions with trivial unit blocks are, up
to a unital gauge, exactly the F-symbols of the parameters. -/
theorem pentagon_iff_gauge_datum [IsAlgClosed k] (p q r t : k) :
    Pentagon (blockSymbol p q r t) ↔
      ∃ (d : Datum k) (g : Fin 2 → Fin 2 → Fin 2 → kˣ),
        UnitalGauge 0 g ∧ FSymbol.gauge g (fSymbol d.a d.b) = blockSymbol p q r t := by
  constructor
  · intro h
    obtain ⟨ht, hqr, hp⟩ := (pentagon_blockSymbol_iff p q r t).mp h
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_eq_mul_self p
    have hb0 : b ≠ 0 := by rintro rfl; simp [hb] at hp
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hqr
      simp [← hqr] at hp
    refine ⟨⟨p, b, hb.symm, hp⟩, channelGauge (Units.mk0 (q / b) (div_ne_zero hq0 hb0)),
      unitalGauge_channelGauge _, ?_⟩
    rw [gauge_channelGauge, ht]
    congr 1
    · simp [hb0]
    · simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp
      grind
  · rintro ⟨d, g, -, e⟩
    exact e ▸ FSymbol.Pentagon.gauge ((pentagon_iff_exists_datum _ _).mpr ⟨d, rfl, rfl⟩) g

/-- The block of every parameter squares to the identity and has determinant `-1`. -/
theorem block_involution (d : Datum k) :
    !![d.a, d.b; d.b, -d.a] * !![d.a, d.b; d.b, -d.a] = 1 ∧
      !![d.a, d.b; d.b, -d.a].det = -1 := by
  have h : d.a * d.a + d.b * d.b = 1 := by
    linear_combination d.b_mul_self + d.a_mul_self_add
  refine ⟨?_, by rw [Matrix.det_fin_two_of]; linear_combination -h⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- The inverse `1/a` is the dimension of `τ`: it satisfies `x² = x + 1`, and `1/b` squares
to it. -/
theorem inverse_golden_equation (d : Datum k) :
    d.a⁻¹ ^ 2 = d.a⁻¹ + 1 ∧ d.b⁻¹ ^ 2 = d.a⁻¹ := by
  refine ⟨?_, by rw [pow_two, ← mul_inv, d.b_mul_self]⟩
  have := d.a_ne_zero
  field_simp
  linear_combination -d.a_mul_self_add

/-- Parameters with the same `a` differ at most by the sign of `b`. -/
theorem b_eq_or_neg {d e : Datum k} (h : d.a = e.a) : d.b = e.b ∨ d.b = -e.b :=
  mul_self_eq_mul_self_iff.mp (d.b_mul_self.trans (h.trans e.b_mul_self.symm))

/-- Two parameters give gauge equivalent F-symbols exactly when they have the same `a`: the
choice of the square root `b` is only a gauge. -/
theorem gaugeEquiv_iff (d e : Datum k) :
    (∃ g : Fin 2 → Fin 2 → Fin 2 → kˣ,
      UnitalGauge 0 g ∧ FSymbol.gauge g (fSymbol d.a d.b) = fSymbol e.a e.b) ↔ d.a = e.a := by
  constructor
  · rintro ⟨g, hu, hg⟩
    have h := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hg 1) 1) 1) 1) 0) 0
    simpa [FSymbol.gauge, fSymbol, fusion, (hu 1).1, (hu 1).2] using h
  · intro h
    obtain ⟨c, hc, hc'⟩ : ∃ c : kˣ, (c : k) * d.b = e.b ∧ (↑c⁻¹ : k) * d.b = e.b := by
      rcases b_eq_or_neg h with hb | hb
      · exact ⟨1, by simp [hb], by simp [hb]⟩
      · exact ⟨-1, by simp [hb], by simp [hb]⟩
    refine ⟨channelGauge c, unitalGauge_channelGauge c, ?_⟩
    rw [gauge_channelGauge, ← blockSymbol_symmetric, hc, hc', h]

/-- A homomorphism of fields carries parameters to parameters, entry by entry. -/
theorem exists_datum_map {l : Type*} [Field l] (σ : k →+* l) (d : Datum k) :
    ∃ e : Datum l, e.a = σ d.a ∧ e.b = σ d.b :=
  ⟨⟨σ d.a, σ d.b, by rw [← map_mul, d.b_mul_self],
    by rw [← map_mul, ← map_add, d.a_mul_self_add, map_one]⟩, rfl, rfl⟩

/-- Every algebraically closed field carries parameters, in characteristic `2` and `5` too. -/
theorem nonempty_datum_algebraicClosure (p : ℕ) [Fact p.Prime] :
    Nonempty (Datum (AlgebraicClosure (ZMod p))) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial (AlgebraicClosure (ZMod p)))
    (ne_of_eq_of_ne (by compute_degree!) two_ne_zero)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_eq_mul_self a
  refine ⟨⟨a, b, hb.symm, ?_⟩⟩
  simp [Polynomial.IsRoot] at ha
  linear_combination ha

/-- In characteristic `5`, where the two roots fall together, there are still parameters. -/
theorem nonempty_datum_char_five :
    ∃ (K : Type) (_ : Field K), (5 : K) = 0 ∧ Nonempty (Datum K) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨AlgebraicClosure (ZMod 5), inferInstance, ?_, nonempty_datum_algebraicClosure 5⟩
  exact CharP.cast_eq_zero (AlgebraicClosure (ZMod 5)) 5

/-- There are no rational parameters. -/
theorem isEmpty_datum_rat : IsEmpty (Datum ℚ) := by
  refine ⟨fun d => ?_⟩
  have h : (2 * d.a + 1) ^ 2 = 5 := by linear_combination 4 * d.a_mul_self_add
  have h' : (2 * (d.a : ℝ) + 1) ^ 2 = 5 := by exact_mod_cast h
  have h5 : Irrational (√(5 : ℕ)) := Nat.prime_five.irrational_sqrt
  refine h5 ⟨|2 * d.a + 1|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  push_cast
  rw [h']

/-! ### The values over `ℝ` and `ℂ` -/

/-- `φ⁻¹` is a root of `x² + x = 1`. -/
theorem inv_goldenRatio_equation : φ⁻¹ * φ⁻¹ + φ⁻¹ = 1 := by
  rw [inv_goldenRatio]
  linear_combination goldenConj_sq

/-- The Fibonacci values `a = φ⁻¹`, `b = φ^{-1/2}` are parameters over `ℝ`. -/
theorem exists_datum_fibonacci_real : ∃ d : Datum ℝ, d.a = φ⁻¹ ∧ d.b = (√φ)⁻¹ :=
  ⟨⟨φ⁻¹, (√φ)⁻¹, by rw [← mul_inv, Real.mul_self_sqrt goldenRatio_pos.le],
    inv_goldenRatio_equation⟩, rfl, rfl⟩

/-- The Fibonacci values are parameters over `ℂ`. -/
theorem exists_datum_fibonacci :
    ∃ d : Datum ℂ, d.a = ((φ⁻¹ : ℝ) : ℂ) ∧ d.b = (((√φ)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨d, ha, hb⟩ := exists_datum_fibonacci_real
  obtain ⟨e, hea, heb⟩ := exists_datum_map Complex.ofRealHom d
  exact ⟨e, by simp [hea, ha], by simp [heb, hb]⟩

/-- `i √φ` squares to `-φ`. -/
theorem I_sqrt_goldenRatio_sq :
    (Complex.I * ((√φ : ℝ) : ℂ)) * (Complex.I * ((√φ : ℝ) : ℂ)) = -(φ : ℂ) := by
  rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul,
    Real.mul_self_sqrt goldenRatio_pos.le, neg_one_mul]

/-- The Yang-Lee values `a = -φ`, `b = i √φ` are parameters over `ℂ`. -/
theorem exists_datum_yangLee :
    ∃ d : Datum ℂ, d.a = -(φ : ℂ) ∧ d.b = Complex.I * ((√φ : ℝ) : ℂ) := by
  refine ⟨⟨-(φ : ℂ), _, I_sqrt_goldenRatio_sq, ?_⟩, rfl, rfl⟩
  have h : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast goldenRatio_sq
  linear_combination h

/-- The golden ratio itself is not a value of `a`: that is `φ⁻¹`, the inverse dimension. -/
theorem a_ne_goldenRatio (d : Datum ℝ) : d.a ≠ φ := by
  intro h
  have := d.a_mul_self_add
  rw [h] at this
  nlinarith [goldenRatio_sq, one_lt_goldenRatio]

/-- The entry `b` never equals `a`: the block is not `[[a, a], [a, -a]]`. -/
theorem b_ne_a (d : Datum ℝ) : d.b ≠ d.a := by
  intro h
  have hb := d.b_mul_self
  rw [h] at hb
  have h0 : d.a * (d.a - 1) = 0 := by linear_combination hb
  have h1 := d.a_mul_self_add
  rcases mul_eq_zero.mp h0 with h2 | h2
  · rw [h2] at h1; norm_num at h1
  · rw [sub_eq_zero.mp h2] at h1; norm_num at h1

/-- Over `ℝ` the value of `a` is `φ⁻¹`: there are no real Yang-Lee parameters. -/
theorem a_eq_inv_goldenRatio_real (d : Datum ℝ) : d.a = φ⁻¹ := by
  have h : (d.a - φ⁻¹) * (d.a + φ⁻¹ + 1) = 0 := by
    linear_combination d.a_mul_self_add - inv_goldenRatio_equation
  rcases mul_eq_zero.mp h with h1 | h1
  · exact sub_eq_zero.mp h1
  · nlinarith [d.b_mul_self, mul_self_nonneg d.b, inv_pos.mpr goldenRatio_pos]

/-- Over `ℂ` the value of `a` is `φ⁻¹` or its Galois conjugate `-φ`. -/
theorem a_eq_or (d : Datum ℂ) : d.a = ((φ⁻¹ : ℝ) : ℂ) ∨ d.a = -(φ : ℂ) := by
  have hs : ((φ⁻¹ : ℝ) : ℂ) = (φ : ℂ) - 1 := by
    rw [inv_goldenRatio, ← one_sub_goldenRatio]; push_cast; ring
  have h : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast goldenRatio_sq
  have h0 : (d.a - ((φ⁻¹ : ℝ) : ℂ)) * (d.a + (φ : ℂ)) = 0 := by
    rw [hs]; linear_combination d.a_mul_self_add - h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

/-- There are exactly four parameters over `ℂ`: `(φ⁻¹, ±φ^{-1/2})` and `(-φ, ±i√φ)`. -/
theorem classification_complex :
    Set.range (fun d : Datum ℂ => (d.a, d.b)) =
      {(((φ⁻¹ : ℝ) : ℂ), (((√φ)⁻¹ : ℝ) : ℂ)), (((φ⁻¹ : ℝ) : ℂ), -(((√φ)⁻¹ : ℝ) : ℂ)),
        (-(φ : ℂ), Complex.I * ((√φ : ℝ) : ℂ)), (-(φ : ℂ), -(Complex.I * ((√φ : ℝ) : ℂ)))} := by
  obtain ⟨F, hFa, hFb⟩ := exists_datum_fibonacci
  obtain ⟨Y, hYa, hYb⟩ := exists_datum_yangLee
  ext ⟨a, b⟩
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hd
    rcases a_eq_or d with h | h
    · rcases b_eq_or_neg (h.trans hFa.symm) with hb | hb <;> simp [h, hb, hFb]
    · rcases b_eq_or_neg (h.trans hYa.symm) with hb | hb <;> simp [h, hb, hYb]
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨F, by simp [hFa, hFb]⟩
    · exact ⟨⟨F.a, -F.b, by rw [neg_mul_neg]; exact F.b_mul_self, F.a_mul_self_add⟩,
        by simp [hFa, hFb]⟩
    · exact ⟨Y, by simp [hYa, hYb]⟩
    · exact ⟨⟨Y.a, -Y.b, by rw [neg_mul_neg]; exact Y.b_mul_self, Y.a_mul_self_add⟩,
        by simp [hYa, hYb]⟩

/-- A field homomorphism that negates `√5` carries the Fibonacci value `φ⁻¹` to the Yang-Lee
value `-φ`. -/
theorem galois_conjugate_a (σ : ℂ →+* ℂ) (hσ : σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ))
    (d e : Datum ℂ) (hd : d.a = ((φ⁻¹ : ℝ) : ℂ)) (he : e.a = σ d.a) : e.a = -(φ : ℂ) := by
  rw [he, hd, inv_goldenRatio, goldenConj, goldenRatio]
  push_cast
  simp only [map_neg, map_div₀, map_sub, map_one, map_ofNat, hσ]
  ring

/-- Fibonacci and Yang-Lee parameters are not gauge equivalent. -/
theorem fibonacci_not_gaugeEquiv_yangLee (d e : Datum ℂ) (hd : d.a = ((φ⁻¹ : ℝ) : ℂ))
    (he : e.a = -(φ : ℂ)) :
    ¬∃ g : Fin 2 → Fin 2 → Fin 2 → ℂˣ,
      UnitalGauge 0 g ∧ FSymbol.gauge g (fSymbol d.a d.b) = fSymbol e.a e.b := by
  rw [gaugeEquiv_iff, hd, he]
  intro h
  have h' : φ⁻¹ = -φ := by exact_mod_cast h
  linarith [goldenRatio_pos, inv_pos.mpr goldenRatio_pos]

/-- The Fibonacci block is unitary in the symmetric gauge; no rescaling makes the Yang-Lee
block unitary, as its row `τττ → τ` has norm at least `φ² > 1`. -/
theorem unitary_fibonacci_not_yangLee :
    (∃ d : Datum ℂ, d.a = ((φ⁻¹ : ℝ) : ℂ) ∧
      Complex.normSq d.a + Complex.normSq d.b = 1) ∧
      ∀ d : Datum ℂ, d.a = -(φ : ℂ) → ∀ c : ℂ,
        Complex.normSq d.a + Complex.normSq (c * d.b) ≠ 1 := by
  refine ⟨?_, fun d hd c h => ?_⟩
  · obtain ⟨d, ha, hb⟩ := exists_datum_fibonacci
    refine ⟨d, ha, ?_⟩
    rw [ha, hb, Complex.normSq_ofReal, Complex.normSq_ofReal, ← mul_inv (√φ),
      Real.mul_self_sqrt goldenRatio_pos.le]
    exact inv_goldenRatio_equation
  · rw [hd, Complex.normSq_neg, Complex.normSq_ofReal] at h
    nlinarith [Complex.normSq_nonneg (c * d.b), goldenRatio_sq, goldenRatio_pos]

/-- The algebraic normalisation `[[φ - 1, φ + 1], [2φ - 3, 1 - φ]]` is a gauge of the
Fibonacci parameters. -/
theorem algebraic_normalisation :
    ∃ (d : Datum ℂ) (g : Fin 2 → Fin 2 → Fin 2 → ℂˣ), d.a = (φ : ℂ) - 1 ∧ UnitalGauge 0 g ∧
      FSymbol.gauge g (fSymbol d.a d.b) =
        blockSymbol ((φ : ℂ) - 1) ((φ : ℂ) + 1) (2 * (φ : ℂ) - 3) (1 - (φ : ℂ)) := by
  have h : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast goldenRatio_sq
  have hP : Pentagon
      (blockSymbol ((φ : ℂ) - 1) ((φ : ℂ) + 1) (2 * (φ : ℂ) - 3) (1 - (φ : ℂ))) :=
    (pentagon_blockSymbol_iff _ _ _ _).mpr
      ⟨by ring, by linear_combination 2 * h, by linear_combination h⟩
  obtain ⟨d, g, hu, hg⟩ := (pentagon_iff_gauge_datum _ _ _ _).mp hP
  refine ⟨d, g, ?_, hu, hg⟩
  have e := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hg 1) 1) 1) 1) 0) 0
  simpa [FSymbol.gauge, fSymbol, blockSymbol, fusion, (hu 1).1, (hu 1).2] using e

/-- The label of the string-net model that stands for `0` or `1`. -/
def netLabel (i : Fin 2) : Bool :=
  decide (i = 1)

/-- For `s ≠ 0` with `d = s²` and `d² = d + 1`, the pair `(1/d, 1/s)` gives parameters, and
their F-symbols are those of the golden string-net model with parameter `s`. -/
theorem exists_datum_stringNet (s : ℂ) (hs : (s ^ 2) ^ 2 = s ^ 2 + 1) :
    ∃ d : Datum ℂ, d.a = 1 / s ^ 2 ∧ d.b = 1 / s ∧ ∀ i j l m x y : Fin 2,
      fSymbol d.a d.b i j l m x y =
        YangLee.StringNet.fSymbol s (netLabel i) (netLabel j) (netLabel l) (netLabel m)
          (netLabel x) (netLabel y) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  refine ⟨⟨1 / s ^ 2, 1 / s, by field_simp, by field_simp; linear_combination -hs⟩, rfl, rfl,
    fun i j l m x y => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> fin_cases x <;>
    fin_cases y <;>
    simp [fSymbol, fusion, netLabel, YangLee.StringNet.fSymbol,
      YangLee.StringNet.vertexAllowed, neg_div]

/-! ### The categories of the parameters -/

/-- The associator of the category of `d` has the block `[[a, b], [b, -a]]` on `τττ → τ`. -/
theorem realization_block (d : Datum k) :
    (Matrix.of fun x y => (Fib.realization d).fSymbol 1 1 1 1 x y) =
      !![d.a, d.b; d.b, -d.a] := by
  rw [Fib.realization_fSymbol]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [fSymbol, fusion]

/-- Every choice of parameters gives a fusion category. -/
theorem isFusion_fib (d : Datum k) : TensorCat.IsFusion k (Fib d) :=
  Fib.isFusion d

/-- The label `0` gives the unit object of the category of `d`. -/
theorem obj_zero_iso (d : Datum k) : Nonempty (Fib.obj d 0 ≅ 𝟙_ (Fib d)) :=
  ⟨Iso.refl _⟩

/-- Every choice of parameters gives the fusion rules `τ ⊗ τ = 1 ⊕ τ`. -/
theorem realisesFusionRules_fib (d : Datum k) :
    TensorCat.RealisesFusionRules k FusionRules.fibonacci (Fib.obj d) :=
  Fib.hasFusionRules d

/-- With the braiding at `z` and any duals, the dimension `D` of `τ` satisfies `D² = D + 1`. -/
theorem dimension_tau {z : k} (d : Datum k) (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0)
    (ha : d.a = z - z ^ 4 - 1) [RightRigidCategory (Fib d)] :
    letI := Fib.braidedCategory d z hz ha
    TensorCat.ribbonScalarDim k (Fib.twist d z hz) (Fib.obj d 1) ^ 2 =
      TensorCat.ribbonScalarDim k (Fib.twist d z hz) (Fib.obj d 1) + 1 := by
  let _ := Fib.braidedCategory d z hz ha
  rw [← Fib.realization_X, Fib.ribbonScalarDim_obj d hz ha, if_pos rfl]
  exact (inverse_golden_equation d).1

end FurtherTheory.FibonacciDatumSanity

end
