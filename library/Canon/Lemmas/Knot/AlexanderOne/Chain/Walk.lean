/-
Walks with prescribed coefficients and walks dual to the curves to be compressed.
-/
import Canon.Lemmas.Knot.AlexanderOne.DualCombination
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fintype.Option

/-!
# Walks on the levels

A walk takes steps `±1` on the integers, each step carrying a label.  A step from `l` to `l ± 1`
counts `± T ^ min (l, l ± 1)` for its label, so that all vectors of Laurent polynomials occur as
counts.  For a linking matrix with unit Alexander determinant some walks are dual to the curves to
be compressed and isotropic for the intersection form of the chains.

## Main definitions

* `Knot.AlexanderOne.Chain.stepTerm`, `Knot.AlexanderOne.Chain.dummyExtend`,
  `Knot.AlexanderOne.Chain.chainForm`

## Main results

* `Knot.AlexanderOne.Chain.exists_walk`
* `Knot.AlexanderOne.Chain.exists_dual_coefficients`
* `Knot.AlexanderOne.Chain.exists_dual_walks`
-/

open LaurentPolynomial Finset
open scoped Matrix

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- What the step `p` of a walk counts: its sign at the lower of its two levels. -/
def stepTerm {n : ℕ} (e : Fin n → ℤ) (L : Fin (n + 1) → ℤ) (p : Fin n) : ℤ[T;T⁻¹] :=
  C (e p) * T (min (L p.castSucc) (L p.succ))

/-- A function of the labels summed over the steps is the sum over the labels of the counts,
when it vanishes at the dummy label. -/
theorem sum_stepTerm_mul {k : Type*} [Fintype k] [DecidableEq k] {n : ℕ} {d : k} {x : Fin n → k}
    {e : Fin n → ℤ} {L : Fin (n + 1) → ℤ} {c : k → ℤ[T;T⁻¹]}
    (hc : ∀ y, y ≠ d → ∑ p with x p = y, stepTerm e L p = c y) {G : k → ℤ[T;T⁻¹]}
    (hG : G d = 0) : ∑ p, stepTerm e L p * G (x p) = ∑ y, c y * G y := by
  rw [← Finset.sum_fiberwise univ x]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases eq_or_ne y d with rfl | hy
  · rw [hG, mul_zero]
    exact Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.1 hp).2, hG, mul_zero]
  · rw [← hc y hy, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]

variable {k : Type*} [DecidableEq k]

/-- A walk from the level `a` with counts `c` off the dummy label. -/
private def HasWalk (d : k) (c : k → ℤ[T;T⁻¹]) (a : ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ (x : Fin n → k) (e : Fin n → ℤ) (L : Fin (n + 1) → ℤ),
    (∀ p, e p = 1 ∨ e p = -1) ∧ (∀ p, L p.succ = L p.castSucc + e p) ∧ L 0 = a ∧
      ∀ y, y ≠ d → ∑ p with x p = y, stepTerm e L p = c y

/-- A step may be put before a walk. -/
private theorem hasWalk_cons {d : k} {c : k → ℤ[T;T⁻¹]} (y₀ : k) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {a : ℤ} (h : HasWalk d c (a + s)) :
    HasWalk d (c + Pi.single y₀ (C s * T (min a (a + s)))) a := by
  obtain ⟨n, -, x, e, L, he, hL, hL0, hc⟩ := h
  refine ⟨n + 1, n.succ_pos, Fin.cons y₀ x, Fin.cons s e, Fin.cons a L,
    Fin.cases hs he, fun p => ?_, rfl, fun y hy => ?_⟩
  · refine Fin.cases ?_ (fun q => ?_) p
    · simp [hL0]
    · simp [hL]
  · rw [Pi.add_apply, ← hc y hy, Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter, add_comm]
    congr 1
    simp [stepTerm, hL0, Pi.single_apply, eq_comm]

/-- Dummy steps move the start of a walk to any level. -/
private theorem hasWalk_move {d : k} {c : k → ℤ[T;T⁻¹]} {b : ℤ} (h : HasWalk d c b) (a : ℤ) :
    HasWalk d c a := by
  have hstep : ∀ {s a : ℤ}, (s = 1 ∨ s = -1) → HasWalk d c (a + s) → HasWalk d c a := by
    intro s a hs hw
    obtain ⟨n, hn, x, e, L, he, hL, hL0, hc⟩ := hasWalk_cons d hs hw
    exact ⟨n, hn, x, e, L, he, hL, hL0, fun y hy => by simpa [hy] using hc y hy⟩
  induction a using Int.inductionOn' (b := b) with
  | zero => exact h
  | succ m _ ih => exact hstep (s := -1) (Or.inr rfl) (by simpa using ih)
  | pred m _ ih => exact hstep (s := 1) (Or.inl rfl) (by simpa using ih)

/-- **Every vector of Laurent polynomials is the count of a walk** that starts at level zero. -/
theorem exists_walk [Fintype k] (d : k) (c : k → ℤ[T;T⁻¹]) :
    ∃ n : ℕ, 0 < n ∧ ∃ (x : Fin n → k) (e : Fin n → ℤ) (L : Fin (n + 1) → ℤ),
      (∀ p, e p = 1 ∨ e p = -1) ∧ (∀ p, L p.succ = L p.castSucc + e p) ∧ L 0 = 0 ∧
        ∀ y, y ≠ d → ∑ p with x p = y, stepTerm e L p = c y := by
  -- the vectors that may be added to the count of any walk
  let Q : (k → ℤ[T;T⁻¹]) → Prop := fun δ =>
    ∀ c', (∀ a, HasWalk d c' a) → ∀ a, HasWalk d (c' + δ) a
  have hadd : ∀ δ δ', Q δ → Q δ' → Q (δ + δ') := fun δ δ' h h' c' hc a => by
    rw [← add_assoc]
    exact h' _ (h c' hc) a
  have hzero : Q 0 := fun c' hc a => by simpa using hc a
  have hup : ∀ (y : k) m, Q (Pi.single y (T m : ℤ[T;T⁻¹])) := fun y m c' hc a =>
    hasWalk_move (b := m) (by simpa using hasWalk_cons y (Or.inl rfl) (hc (m + 1))) a
  have hdown : ∀ (y : k) m, Q (-Pi.single y (T m : ℤ[T;T⁻¹])) := fun y m c' hc a =>
    hasWalk_move (b := m + 1)
      (by simpa [Pi.single_neg] using
        hasWalk_cons (a := m + 1) y (Or.inr rfl) (hc (m + 1 + -1))) a
  have hmono : ∀ y m (z : ℤ), Q (Pi.single y (C z * T m)) := by
    intro y m z
    induction z with
    | zero => simpa using hzero
    | succ z ih => simpa [add_mul, Pi.single_add] using hadd _ _ ih (hup y m)
    | pred z ih =>
      rw [show Pi.single y (C (-(z : ℤ) - 1) * T m) =
        Pi.single y (C (-(z : ℤ)) * T m) + -Pi.single y (T m : ℤ[T;T⁻¹]) by
          rw [← Pi.single_neg, ← Pi.single_add, map_sub, map_one]
          congr 1
          ring]
      exact hadd _ _ ih (hdown y m)
  have hsingle : ∀ y f, Q (Pi.single y f) := fun y f => by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simpa [Pi.single_add] using hadd _ _ hp hq
    | C_mul_T m z => exact hmono y m z
  have hall : Q c := by
    rw [← Finset.univ_sum_single c]
    exact Finset.sum_induction _ Q hadd hzero fun y _ => hsingle y _
  have h0 : ∀ a, HasWalk d 0 a := fun a =>
    ⟨1, one_pos, fun _ => d, fun _ => 1, ![a, a + 1], fun _ => Or.inl rfl,
      fun p => by fin_cases p; simp, rfl, fun y hy => by simp [hy.symm]⟩
  have := hall 0 h0 0
  rw [zero_add] at this
  exact this

variable {ι : Type*}

/-- A matrix with a zero row and column for the dummy label. -/
def dummyExtend (W : Matrix ι ι ℤ) : Matrix (Option ι) (Option ι) ℤ :=
  Matrix.of fun x y => x.elim 0 fun i => y.elim 0 (W i)

/-- The intersection form of chains over curves with linking matrix `W`. -/
def chainForm (W : Matrix ι ι ℤ) : Matrix (Option ι) (Option ι) ℤ[T;T⁻¹] :=
  -((1 - (T (-1) : ℤ[T;T⁻¹])) • (dummyExtend W).map C +
    (1 - (T 1 : ℤ[T;T⁻¹])) • (dummyExtend W)ᵀ.map C)

/-- **Dual isotropic coefficients**: for a linking matrix that vanishes on the curves `inr j` to
be compressed and has unit Alexander determinant, some counts pair to the identity with the
curves to be compressed and to zero with each other. -/
theorem exists_dual_coefficients {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix (n ⊕ n) (n ⊕ n) ℤ) (h22 : W.toBlocks₂₂ = 0)
    (hu : IsUnit ((T 1 : ℤ[T;T⁻¹]) • W.toBlocks₂₁.map C - W.toBlocks₁₂ᵀ.map C).det) :
    ∃ c : n → Option (n ⊕ n) → ℤ[T;T⁻¹], (∀ i, c i none = 0) ∧
      (∀ i j, ∑ y, (T (-1) * C (dummyExtend W (some (.inr j)) y) -
        C (dummyExtend W y (some (.inr j)))) * invert (c i y) = if j = i then 1 else 0) ∧
      ∀ i i', ∑ x, ∑ y, c i x * chainForm W x y * invert (c i' y) = 0 := by
  let _ : StarRing ℤ[T;T⁻¹] :=
    { star := fun f => invert f
      star_involutive := involutive_invert
      star_mul := fun f g => by rw [map_mul, mul_comm]
      star_add := map_add _ }
  have hstar : ∀ f : ℤ[T;T⁻¹], star f = invert f := fun _ => rfl
  let M : Matrix n n ℤ[T;T⁻¹] := (T (-1) : ℤ[T;T⁻¹]) • W.toBlocks₂₁.map C - W.toBlocks₁₂ᵀ.map C
  have hM : IsUnit M.det := by
    have := hu.map (invert (R := ℤ))
    rw [AlgEquiv.map_det] at this
    convert this using 2
    ext x y
    simp [M]
  obtain ⟨Y, X, h1, h2⟩ := exists_dual_isotropic_combination hM (1 - T 1 : ℤ[T;T⁻¹])
    (W.toBlocks₁₁.map C)
  let c : n → Option (n ⊕ n) → ℤ[T;T⁻¹] := fun i y => y.elim 0 (Sum.elim (X i) (Y i))
  have hsymm : ∀ i j, W (Sum.inr i) (Sum.inr j) = 0 := fun i j => congrFun (congrFun h22 i) j
  refine ⟨c, fun i => rfl, fun i j => ?_, fun i i' => ?_⟩
  · have := congrFun (congrFun h1 j) i
    rw [Matrix.one_apply] at this
    rw [← this]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option, dummyExtend, c, hsymm,
      hstar, M, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂]
  · have := congrFun (congrFun h2 i) i'
    rw [Matrix.zero_apply] at this
    rw [← this]
    have hF : ∀ x y : n ⊕ n, Matrix.fromBlocks 0 ((1 - T 1 : ℤ[T;T⁻¹]) • M)
        (star (1 - T 1 : ℤ[T;T⁻¹]) • Mᴴ)
        (-(star (1 - T 1 : ℤ[T;T⁻¹]) • W.toBlocks₁₁.map C +
          (1 - T 1 : ℤ[T;T⁻¹]) • (W.toBlocks₁₁.map C)ᴴ)) x.swap y.swap =
          chainForm W (some x) (some y) := by
      have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
      rintro (x | x) (y | y) <;>
        simp [chainForm, dummyExtend, M, hsymm, hstar, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
          Matrix.toBlocks₂₁]
      all_goals grind
    have hv : ∀ i (x : n ⊕ n), Matrix.fromCols Y X i x.swap = c i (some x) := by
      rintro i (x | x) <;> simp [c]
    have hn : c i none = 0 ∧ c i' none = 0 := ⟨rfl, rfl⟩
    rw [Fintype.sum_option, Finset.sum_eq_zero fun y _ => by rw [hn.1, zero_mul, zero_mul],
      zero_add, Matrix.mul_apply]
    simp only [Fintype.sum_option, hn.2, map_zero, mul_zero, zero_add, Matrix.conjTranspose_apply,
      hstar, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.sumComm n n) _ _ fun y => ?_
    refine Fintype.sum_equiv (Equiv.sumComm n n) _ _ fun x => ?_
    rw [← hv, ← hv, ← hF, hstar]
    rfl

/-- **Dual isotropic walks**: the same for walks, in sums over their steps, with any pairing `σ`
on the diagonal. -/
theorem exists_dual_walks {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix (n ⊕ n) (n ⊕ n) ℤ) (h22 : W.toBlocks₂₂ = 0)
    (hu : IsUnit ((T 1 : ℤ[T;T⁻¹]) • W.toBlocks₂₁.map C - W.toBlocks₁₂ᵀ.map C).det) (σ : ℤ) :
    ∃ (N : n → ℕ) (x : ∀ i, Fin (N i) → Option (n ⊕ n)) (e : ∀ i, Fin (N i) → ℤ)
      (L : ∀ i, Fin (N i + 1) → ℤ),
      (∀ i, 0 < N i ∧ L i 0 = 0 ∧ ∀ p, (e i p = 1 ∨ e i p = -1) ∧
        L i p.succ = L i p.castSucc + e i p) ∧
      (∀ i j, ∑ q, invert (stepTerm (e i) (L i) q) *
        (T (-1) * C (dummyExtend W (some (.inr j)) (x i q)) -
          C (dummyExtend W (x i q) (some (.inr j)))) = if j = i then C σ else 0) ∧
      ∀ i i', ∑ p, ∑ q, C (e i p * e i' q) *
        T (min (L i p.castSucc) (L i p.succ) - min (L i' q.castSucc) (L i' q.succ)) *
          chainForm W (x i p) (x i' q) = 0 := by
  classical
  obtain ⟨c₀, -, hdual₀, hiso₀⟩ := exists_dual_coefficients W h22 hu
  let c : n → Option (n ⊕ n) → ℤ[T;T⁻¹] := fun i y => C σ * c₀ i y
  have hdual : ∀ i j, ∑ y, (T (-1) * C (dummyExtend W (some (.inr j)) y) -
      C (dummyExtend W y (some (.inr j)))) * invert (c i y) = if j = i then C σ else 0 :=
    fun i j => by
      calc _ = C σ * ∑ y, (T (-1) * C (dummyExtend W (some (.inr j)) y) -
            C (dummyExtend W y (some (.inr j)))) * invert (c₀ i y) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by rw [map_mul, invert_C]; ring
        _ = _ := by rw [hdual₀, mul_ite, mul_one, mul_zero]
  have hiso : ∀ i i', ∑ x, ∑ y, c i x * chainForm W x y * invert (c i' y) = 0 := fun i i' => by
    calc _ = C σ * C σ * ∑ x, ∑ y, c₀ i x * chainForm W x y * invert (c₀ i' y) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [map_mul, invert_C]
            ring
      _ = 0 := by rw [hiso₀, mul_zero]
  choose N hN x e L he hL hL0 hc using fun i => exists_walk none (c i)
  have hinv : ∀ i (G : Option (n ⊕ n) → ℤ[T;T⁻¹]), G none = 0 →
      ∑ q, invert (stepTerm (e i) (L i) q) * G (x i q) = ∑ y, invert (c i y) * G y := by
    intro i G hG
    have := congrArg invert (sum_stepTerm_mul (hc i) (G := fun y => invert (G y)) (by simp [hG]))
    simpa [map_sum, involutive_invert _] using this
  have hl : ∀ y, chainForm W none y = 0 := fun y => by
    cases y <;> simp [chainForm, dummyExtend]
  have hr : ∀ y, chainForm W y none = 0 := fun y => by
    cases y <;> simp [chainForm, dummyExtend]
  refine ⟨N, x, e, L, fun i => ⟨hN i, hL0 i, fun p => ⟨he i p, hL i p⟩⟩, fun i j => ?_,
    fun i i' => ?_⟩
  · rw [hinv i (fun y => T (-1) * C (dummyExtend W (some (.inr j)) y) -
      C (dummyExtend W y (some (.inr j)))) (by simp [dummyExtend]), ← hdual i j]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  · calc _ = ∑ p, stepTerm (e i) (L i) p *
          ∑ q, invert (stepTerm (e i') (L i') q) * chainForm W (x i p) (x i' q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [stepTerm, map_mul, invert_C, invert_T, sub_eq_add_neg, T_add]
          ring
      _ = ∑ y, c i y * ∑ z, invert (c i' z) * chainForm W y z := by
          simp_rw [hinv i' _ (hr _)]
          exact sum_stepTerm_mul (hc i) (G := fun y => ∑ z, invert (c i' z) * chainForm W y z)
            (by simp [hl])
      _ = _ := by
          rw [← hiso i i']
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

end Knot.AlexanderOne.Chain
