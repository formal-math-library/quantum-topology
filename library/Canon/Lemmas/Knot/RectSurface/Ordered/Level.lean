/-
Ordered rectilinear data are moved to levelled ones.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.Insert
import Canon.Lemmas.Knot.RectSurface.Ordered.Marks

/-!
# Levelling ordered data

The product of the sines of the half distances to the turning times is positive inside the
vertical intervals and negative inside the horizontal ones.  Blended with the squares of the
vertex coordinates on the windows it is a height function of levelled data
(`Knot.SpineModel.levelHeight`); ordered data are joined to them by moving the heights linearly
(`Knot.SpineModel.exists_levelled_of_ordered`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology RealInnerProductSpace

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {k : ℕ}

/-- The alternating function of a sequence of turning times. -/
def alternating (m : ℕ) (τ : ℤ → ℝ) (θ : ℝ) : ℝ :=
  -∏ i ∈ Finset.range (2 * m), Real.sin ((θ - τ i) / 2)

theorem contDiff_alternating (m : ℕ) (τ : ℤ → ℝ) : ContDiff ℝ ∞ (alternating m τ) :=
  (contDiff_prod fun _ _ =>
    Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)).neg

theorem periodic_alternating (m : ℕ) (τ : ℤ → ℝ) : Periodic (alternating m τ) (2 * π) := by
  intro θ
  have e : ∀ i : ℕ, Real.sin ((θ + 2 * π - τ i) / 2) = -1 * Real.sin ((θ - τ i) / 2) := fun i => by
    rw [show (θ + 2 * π - τ i) / 2 = (θ - τ i) / 2 + π by ring, Real.sin_add_pi, neg_one_mul]
  simp only [alternating, e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [pow_mul, neg_one_sq, one_pow, one_mul]

/-- The signs of the factors multiply to the sign of the interval. -/
theorem exists_prod_sin {m : ℕ} {τ : ℤ → ℝ} (hτ : StrictMono τ)
    (hper : ∀ i, τ (i + 2 * m) = τ i + 2 * π) {l : ℕ} (hl : l < 2 * m) {θ : ℝ}
    (h1 : τ l ≤ θ) (h2 : θ < τ (l + 1)) (s : Finset ℕ) (hs : s ⊆ Finset.range (2 * m))
    (hne : θ = τ l → l ∉ s) :
    ∃ P > 0, ∏ i ∈ s, Real.sin ((θ - τ i) / 2) = (-1) ^ (s.filter (l < ·)).card * P := by
  refine ⟨∏ i ∈ s, |Real.sin ((θ - τ i) / 2)|, ?_, ?_⟩
  · refine Finset.prod_pos fun i hi => abs_pos.2 fun h0 => ?_
    have hi' := Finset.mem_range.1 (hs hi)
    have a1 : τ l - τ i ≤ θ - τ i := by linarith
    have a2 : τ (l + 1) - 2 * π ≤ τ 0 := by
      have := hper 0
      rw [zero_add] at this
      linarith [hτ.monotone (show (l : ℤ) + 1 ≤ 2 * m by omega)]
    have a3 := hτ.monotone (show (0 : ℤ) ≤ i by omega)
    have a4 := hτ.monotone (show (0 : ℤ) ≤ l by omega)
    have a5 : τ i < τ 0 + 2 * π := by
      have := hper 0
      rw [zero_add] at this
      linarith [hτ (show (i : ℤ) < 2 * m by omega)]
    have a0 : -π < (θ - τ i) / 2 ∧ (θ - τ i) / 2 < π := ⟨by linarith, by linarith⟩
    have h00 := (Real.sin_eq_zero_iff_of_lt_of_lt a0.1 a0.2).1 h0
    have hli : θ = τ i := by linarith
    rcases lt_trichotomy i l with h | h | h
    · linarith [hτ (show (i : ℤ) < l by omega)]
    · exact hne (h ▸ hli) (h ▸ hi)
    · linarith [hτ.monotone (show (l : ℤ) + 1 ≤ i by omega)]
  · rw [← Finset.prod_const (-1 : ℝ), Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 (hs hi)
    have a5 : τ i < τ 0 + 2 * π := by
      have := hper 0
      rw [zero_add] at this
      linarith [hτ (show (i : ℤ) < 2 * m by omega)]
    split_ifs with h
    · rw [abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt
        (by linarith [hτ.monotone (show (l : ℤ) + 1 ≤ i by omega)])
        (by linarith [hτ.monotone (show (0 : ℤ) ≤ l by omega)]))]
      ring
    · have b1 := hτ.monotone (show (i : ℤ) ≤ l by omega)
      have b2 : τ (l + 1) ≤ τ i + 2 * π := by
        rw [← hper]
        exact hτ.monotone (by omega)
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)), one_mul]

theorem filter_card_range (m l : ℕ) (hl : l < 2 * m) :
    ((Finset.range (2 * m)).filter (l < ·)).card = 2 * m - 1 - l := by
  rw [show (Finset.range (2 * m)).filter (l < ·) = Finset.Ioo l (2 * m) by ext; simp; omega,
    Nat.card_Ioo]
  omega

/-- Inside an even interval the alternating function is positive, inside an odd one negative. -/
theorem alternating_sign {m : ℕ} {τ : ℤ → ℝ} (hm : 0 < m) (hτ : StrictMono τ)
    (hper : ∀ i, τ (i + 2 * m) = τ i + 2 * π) {i : ℤ} {θ : ℝ} (hθ : θ ∈ Ioo (τ i) (τ (i + 1))) :
    (i % 2 = 0 → 0 < alternating m τ θ) ∧ (i % 2 = 1 → alternating m τ θ < 0) := by
  have hperZ := turnTimes_add_int hper
  have hM : (2 * m : ℤ) ≠ 0 := by omega
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = i % (2 * m) :=
    ⟨(i % (2 * m)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hM)⟩
  have hl' : l < 2 * m := by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < 2 * m by omega)
    omega
  have hi : i = l + i / (2 * m) * (2 * m) := by
    linarith [Int.emod_add_mul_ediv i (2 * m)]
  have hpar : i % 2 = (l : ℤ) % 2 := by
    rw [hi, show (l : ℤ) + i / (2 * m) * (2 * m) = l + i / (2 * m) * m * 2 by ring,
      Int.add_mul_emod_self_right]
  rw [hi, show (l : ℤ) + i / (2 * m) * (2 * m) + 1 = l + 1 + i / (2 * m) * (2 * m) by ring,
    hperZ, hperZ] at hθ
  obtain ⟨P, hP, he⟩ := exists_prod_sin hτ hper hl' (θ := θ - (i / (2 * m) : ℤ) * (2 * π))
    (by linarith [hθ.1]) (by linarith [hθ.2]) _ subset_rfl
    (fun h => by linarith [hθ.1])
  have hv : alternating m τ θ = alternating m τ (θ - (i / (2 * m) : ℤ) * (2 * π)) := by
    have := (periodic_alternating m τ).int_mul (i / (2 * m)) (θ - (i / (2 * m) : ℤ) * (2 * π))
    rw [← this]
    congr 1
    ring
  rw [hv, alternating, he, filter_card_range m l hl', hpar]
  constructor <;> intro hp
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
    linarith
  · rw [Even.neg_one_pow (Nat.even_iff.2 (by omega))]
    linarith

/-- At the turning times the alternating function rises and falls alternately. -/
theorem alternating_turns {m : ℕ} {τ : ℤ → ℝ} (hm : 0 < m) (hτ : StrictMono τ)
    (hper : ∀ i, τ (i + 2 * m) = τ i + 2 * π) (i : ℤ) :
    alternating m τ (τ i) = 0 ∧ (i % 2 = 0 → 0 < deriv (alternating m τ) (τ i)) ∧
      (i % 2 = 1 → deriv (alternating m τ) (τ i) < 0) := by
  have hperZ := turnTimes_add_int hper
  have hM : (2 * m : ℤ) ≠ 0 := by omega
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = i % (2 * m) :=
    ⟨(i % (2 * m)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hM)⟩
  have hl' : l < 2 * m := by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < 2 * m by omega)
    omega
  have hi : i = l + i / (2 * m) * (2 * m) := by
    linarith [Int.emod_add_mul_ediv i (2 * m)]
  have hpar : i % 2 = (l : ℤ) % 2 := by
    rw [hi, show (l : ℤ) + i / (2 * m) * (2 * m) = l + i / (2 * m) * m * 2 by ring,
      Int.add_mul_emod_self_right]
  have hdp : Periodic (deriv (alternating m τ)) (2 * π) := fun x => by
    rw [← deriv_comp_add_const, funext (periodic_alternating m τ)]
  rw [hpar, hi, hperZ, (periodic_alternating m τ).int_mul, hdp.int_mul]
  have hmem := Finset.mem_range.2 hl'
  have hdv : HasDerivAt (alternating m τ) (-(1 / 2 *
      ∏ j ∈ (Finset.range (2 * m)).erase l, Real.sin ((τ l - τ j) / 2))) (τ l) := by
    have e : alternating m τ = fun x => -(Real.sin ((x - τ l) / 2) *
        ∏ j ∈ (Finset.range (2 * m)).erase l, Real.sin ((x - τ j) / 2)) := funext fun x => by
      rw [alternating, Finset.mul_prod_erase _ (fun j : ℕ => Real.sin ((x - τ j) / 2)) hmem]
    rw [e]
    have h1 : HasDerivAt (fun x : ℝ => Real.sin ((x - τ l) / 2)) (1 / 2) (τ l) :=
      (((hasDerivAt_id (τ l)).sub_const (τ l)).div_const 2).sin.congr_deriv (by simp)
    have h2 : DifferentiableAt ℝ
        (fun x => ∏ j ∈ (Finset.range (2 * m)).erase l, Real.sin ((x - τ j) / 2)) (τ l) :=
      ((contDiff_prod (n := ∞) fun _ _ => Real.contDiff_sin.comp
        ((contDiff_id.sub contDiff_const).div_const 2)).differentiable (by simp)) _
    refine (h1.mul h2.hasDerivAt).neg.congr_deriv ?_
    simp
  obtain ⟨P, hP, he⟩ := exists_prod_sin hτ hper hl' le_rfl (hτ (lt_add_one _))
    ((Finset.range (2 * m)).erase l) (Finset.erase_subset _ _) fun _ => Finset.notMem_erase l _
  have hcard : (((Finset.range (2 * m)).erase l).filter (l < ·)).card = 2 * m - 1 - l := by
    rw [← filter_card_range m l hl', Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
  refine ⟨?_, fun hp => ?_, fun hp => ?_⟩
  · rw [alternating, Finset.prod_eq_zero hmem (by simp), neg_zero]
  · rw [hdv.deriv, he, hcard, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
    linarith
  · rw [hdv.deriv, he, hcard, Even.neg_one_pow (Nat.even_iff.2 (by omega))]
    linarith

/-- Minus the real part of the square of the coordinate of the vertex `j` along the circle `k`. -/
def squareTerm (g : ℕ) (a : ℕ → ℝ) (j k : ℕ) (θ : ℝ) : ℝ :=
  (vertexCoord j (loop g a k θ)).im ^ 2 - (vertexCoord j (loop g a k θ)).re ^ 2

/-- The height of levelled data. -/
def levelHeight (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k m : ℕ) (τ : ℤ → ℝ) (θ : ℝ) : ℝ :=
  (leftCut a δ k (loopX a k θ).re + rightCut g a δ k (loopX a k θ).re - 1) * alternating m τ θ +
    (1 - rightCut g a δ k (loopX a k θ).re) * squareTerm g a k k θ +
      (1 - leftCut a δ k (loopX a k θ).re) * squareTerm g a (k - 1) k θ

theorem contDiff_re_loopX (a : ℕ → ℝ) (k : ℕ) :
    ContDiff ℝ ∞ fun θ : ℝ => (loopX a k θ).re := by
  simp only [loopX_ofReal, ofReal_re]
  exact contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)

theorem contDiff_levelHeight (hr : IsRoots g a) (hk : k < 2 * g) (m : ℕ) (τ : ℤ → ℝ) :
    ContDiff ℝ ∞ (levelHeight g a δ k m τ) := by
  have hcut : ContDiff ℝ ∞ (leftCut a δ k) ∧ ContDiff ℝ ∞ (rightCut g a δ k) := by
    constructor
    · unfold leftCut
      split_ifs
      exacts [contDiff_const, Real.smoothTransition.contDiff.comp
        ((((contDiff_id.sub contDiff_const).mul contDiff_const).div_const δ).sub contDiff_const)]
    · unfold rightCut
      split_ifs
      exacts [contDiff_const, Real.smoothTransition.contDiff.comp
        ((((contDiff_const.sub contDiff_id).mul contDiff_const).div_const δ).sub contDiff_const)]
  have hsq : ∀ j, ContDiff ℝ ∞ (squareTerm g a j k) := fun j => by
    have hl : ContDiff ℝ ∞ fun θ : ℝ => vertexCoord j (loop g a k θ) :=
      contDiff_iff_contDiffAt.2 fun θ => ((((contDiffAt_loop
        (ofReal_mem_loopDomain hr hk θ)).of_le (by simp)).restrict_scalars ℝ).comp θ
          ofRealCLM.contDiff.contDiffAt).snd.mul contDiffAt_const
    exact ((imCLM.contDiff.comp hl).pow 2).sub ((reCLM.contDiff.comp hl).pow 2)
  have hX := contDiff_re_loopX a k
  exact (((((hcut.1.comp hX).add (hcut.2.comp hX)).sub contDiff_const).mul
    (contDiff_alternating m τ)).add ((contDiff_const.sub (hcut.2.comp hX)).mul (hsq k))).add
      ((contDiff_const.sub (hcut.1.comp hX)).mul (hsq (k - 1)))

theorem periodic_levelHeight (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k m : ℕ) (τ : ℤ → ℝ) :
    Periodic (levelHeight g a δ k m τ) (2 * π) := by
  intro θ
  have e := loop_add_two_pi g a k θ
  have e1 : loopX a k ((θ + 2 * π : ℝ) : ℂ) = loopX a k θ := by
    push_cast
    exact congrArg Prod.fst e
  simp only [levelHeight, squareTerm, e1, periodic_alternating m τ θ]
  push_cast
  rw [e]

theorem rightCut_eq_one (hδ : 0 < δ) {x : ℝ} (h : k + 1 < 2 * g → δ ≤ a (k + 1) - x)
    (hk : k < 2 * g) : rightCut g a δ k x = 1 := by
  unfold rightCut
  split_ifs with h'
  · rfl
  · refine Real.smoothTransition.one_of_one_le ?_
    have := h (by omega)
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith

theorem leftCut_eq_one (hδ : 0 < δ) {x : ℝ} (h : 0 < k → δ ≤ x - a k) :
    leftCut a δ k x = 1 := by
  unfold leftCut
  split_ifs with h'
  · rfl
  · refine Real.smoothTransition.one_of_one_le ?_
    have := h (by omega)
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith

/-- Next to a common point the height is minus the real part of the square of the vertex
coordinate. -/
theorem levelHeight_window (hδ : IsWindow g a δ) (hk : k < 2 * g) (m : ℕ)
    (τ : ℤ → ℝ) (θ : ℝ) :
    (k + 1 < 2 * g → |(loopX a k θ).re - a (k + 1)| < δ / 2 →
      levelHeight g a δ k m τ θ = squareTerm g a k k θ) ∧
    (0 < k → |(loopX a k θ).re - a k| < δ / 2 →
      levelHeight g a δ k m τ θ = squareTerm g a (k - 1) k θ) := by
  have hlen := hδ.2 k hk
  constructor <;> intro hk' hx <;> rw [abs_lt] at hx
  · have e1 : leftCut a δ k (loopX a k θ).re = 1 :=
      leftCut_eq_one hδ.1 fun _ => by linarith [hδ.1]
    have e2 : rightCut g a δ k (loopX a k θ).re = 0 := by
      rw [rightCut, if_neg (by omega)]
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [sub_nonpos, div_le_one hδ.1]
      linarith
    rw [levelHeight, e1, e2]
    ring
  · have e1 : rightCut g a δ k (loopX a k θ).re = 1 :=
      rightCut_eq_one hδ.1 (fun _ => by linarith [hδ.1]) hk
    have e2 : leftCut a δ k (loopX a k θ).re = 0 := by
      rw [leftCut, if_neg (by omega)]
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [sub_nonpos, div_le_one hδ.1]
      linarith
    rw [levelHeight, e1, e2]
    ring

namespace IsRectilinear

variable {d : SpineData} {r : ℕ → Rail}

/-- Off the intervals of one kind the windows of the other kind do not reach. -/
theorem cuts_eq_one (h : IsRectilinear g a δ d r) (hδ : IsWindow g a δ) (hk : k < 2 * g) {θ : ℝ} :
    (¬(r k).InHor θ → rightCut g a δ k (loopX a k θ).re = 1) ∧
      ((¬∃ q, θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1))) →
        leftCut a δ k (loopX a k θ).re = 1) := by
  refine ⟨fun hno => rightCut_eq_one hδ.1 (fun hk' => ?_) hk,
    fun hno => leftCut_eq_one hδ.1 fun hk' => ?_⟩
  · by_contra hlt
    refine hno (h.window_fst k hk' θ ?_)
    have := (abs_le.2 (⟨?_, ?_⟩ : -δ ≤ (loopX a k θ).re - a (k + 1) ∧
      (loopX a k θ).re - a (k + 1) ≤ δ))
    · exact this
    · linarith [not_le.1 hlt]
    · have hm := (loopX_ofReal a k θ)
      rw [hm, ofReal_re]
      simp only [mid, rad]
      nlinarith [Real.neg_one_le_cos θ, hδ.2 k hk, hδ.1]
  · by_contra hlt
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    refine hno (h.window_snd i hk θ (abs_le.2 ⟨?_, ?_⟩))
    · rw [loopX_ofReal, ofReal_re]
      simp only [mid, rad]
      nlinarith [Real.cos_le_one θ, hδ.2 (i + 1) hk, hδ.1]
    · linarith [not_le.1 hlt]

/-- The signs of the height of levelled data. -/
theorem levelHeight_sign (h : IsRectilinear g a δ d r) (hr : IsRoots g a) (hδ : IsWindow g a δ)
    (hk : k < 2 * g) :
    (∀ i, levelHeight g a δ k (r k).m (r k).τ ((r k).τ i) = 0 ∧
      (i % 2 = 0 → 0 < deriv (levelHeight g a δ k (r k).m (r k).τ) ((r k).τ i)) ∧
      (i % 2 = 1 → deriv (levelHeight g a δ k (r k).m (r k).τ) ((r k).τ i) < 0)) ∧
    (∀ q, ∀ θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)),
      0 < levelHeight g a δ k (r k).m (r k).τ θ ∨
        levelHeight g a δ k (r k).m (r k).τ θ = 0 ∧
          ∃ j, j + 1 = k ∧ loop g a k θ = loop g a j π) ∧
    (∀ q, ∀ θ ∈ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2)),
      levelHeight g a δ k (r k).m (r k).τ θ < 0 ∨
        levelHeight g a δ k (r k).m (r k).τ θ = 0 ∧
          k + 1 < 2 * g ∧ loop g a k θ = loop g a k π) := by
  have hrk := h.rail k hk
  have hval : ∀ θ, ¬(r k).InHor θ → (¬∃ q, θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1))) →
      levelHeight g a δ k (r k).m (r k).τ θ = alternating (r k).m (r k).τ θ :=
    fun θ h1 h2 => by
      rw [levelHeight, (h.cuts_eq_one hδ hk).1 h1, (h.cuts_eq_one hδ hk).2 h2]
      ring
  refine ⟨fun i => ?_, fun q θ hθ => ?_, fun q θ hθ => ?_⟩
  · obtain ⟨e0, e1, e2⟩ := alternating_turns hrk.pos hrk.strictMono hrk.period i
    have hn : ∀ j, (r k).τ i ∉ Ioo ((r k).τ j) ((r k).τ (j + 1)) := fun j hj => by
      have := hrk.strictMono.lt_iff_lt.1 hj.1
      have := hrk.strictMono.lt_iff_lt.1 hj.2
      omega
    have hn1 : ¬(r k).InHor ((r k).τ i) := fun ⟨q, hq⟩ =>
      hn (2 * q + 1) (by rwa [show 2 * q + 1 + 1 = 2 * q + 2 by ring])
    have hn2 : ¬∃ q, (r k).τ i ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)) :=
      fun ⟨q, hq⟩ => hn (2 * q) hq
    -- next to a turning time the cuts stay one
    have hev : ∀ᶠ x in 𝓝 ((r k).τ i),
        levelHeight g a δ k (r k).m (r k).τ x = alternating (r k).m (r k).τ x := by
      have hc := (contDiff_re_loopX a k).continuous.continuousAt (x := (r k).τ i)
      have hR : k + 1 < 2 * g →
          (loopX a k ((r k).τ i : ℂ)).re < a (k + 1) - δ := fun hk' => by
        by_contra hge
        refine hn1 (h.window_fst k hk' _ (abs_le.2 ⟨by linarith [not_lt.1 hge], ?_⟩))
        linarith [(re_loopX_mem hr hk ((r k).τ i)).2, hδ.1]
      have hL : 0 < k → a k + δ < (loopX a k ((r k).τ i : ℂ)).re := fun hk' => by
        by_contra hge
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        refine hn2 (h.window_snd j hk _ (abs_le.2 ⟨?_, by linarith [not_lt.1 hge]⟩))
        linarith [(re_loopX_mem hr hk ((r (j + 1)).τ i)).1, hδ.1]
      have hR' : ∀ᶠ x : ℝ in 𝓝 ((r k).τ i), k + 1 < 2 * g → (loopX a k x).re < a (k + 1) - δ := by
        by_cases hk' : k + 1 < 2 * g
        · filter_upwards [hc.eventually_lt continuousAt_const (hR hk')] with x hx using fun _ => hx
        · exact Eventually.of_forall fun x hx => absurd hx hk'
      have hL' : ∀ᶠ x : ℝ in 𝓝 ((r k).τ i), 0 < k → a k + δ < (loopX a k x).re := by
        by_cases hk' : 0 < k
        · filter_upwards [continuousAt_const.eventually_lt hc (hL hk')] with x hx using fun _ => hx
        · exact Eventually.of_forall fun x hx => absurd hx hk'
      filter_upwards [hR', hL'] with x hx hx'
      rw [levelHeight, rightCut_eq_one hδ.1 (fun hk' => by linarith [hx hk']) hk,
        leftCut_eq_one hδ.1 fun hk' => by linarith [hx' hk']]
      ring
    rw [hval _ hn1 hn2, Filter.EventuallyEq.deriv_eq hev]
    exact ⟨e0, e1, e2⟩
  · have hsgn := (alternating_sign hrk.pos hrk.strictMono hrk.period hθ).1 (by omega)
    have hnot : ¬(r k).InHor θ := fun hh =>
      hrk.not_inVert_of_inHor hh ⟨q, Ioo_subset_Icc_self hθ⟩
    rw [levelHeight, (h.cuts_eq_one hδ hk).1 hnot]
    set L := leftCut a δ k (loopX a k θ).re with hLdef
    have hL : L ∈ Icc (0 : ℝ) 1 := by
      rw [hLdef, leftCut]
      split_ifs
      exacts [⟨zero_le_one, le_rfl⟩, ⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.le_one _⟩]
    rcases hL.1.eq_or_lt with h0 | h0
    · have hk0 : 0 < k := Nat.pos_of_ne_zero fun hz => by
        rw [hLdef, leftCut, if_pos hz] at h0
        exact zero_ne_one h0
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [← h0, Nat.add_sub_cancel, squareTerm, squareTerm,
        re_vertexCoord_loop_succ hr hk θ]
      by_cases him : (vertexCoord j (loop g a (j + 1) θ)).im = 0
      · refine Or.inr ⟨by rw [him]; ring, j, rfl, ?_⟩
        have hs := vertexCoord_eq_zero hr hk (θ := θ)
          (Complex.ext (re_vertexCoord_loop_succ hr hk θ) him)
        rw [(loop_pi_and_zero g a j).1]
        refine (loop_eq_of_sin_eq_zero g a (j + 1) hs).resolve_right fun he => ?_
        have hx : (loopX a (j + 1) θ).re = a (j + 1 + 1) := by
          rw [show loopX a (j + 1) θ = _ from congrArg Prod.fst he, ofReal_re]
        rw [hLdef, hx, leftCut, if_neg (by omega),
          Real.smoothTransition.one_of_one_le] at h0
        · exact zero_ne_one h0
        · rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
          linarith [hδ.2 (j + 1) hk, hδ.1]
      · refine Or.inl ?_
        have := mul_self_pos.2 him
        nlinarith
    · refine Or.inl ?_
      have hsq : 0 ≤ (1 - L) * squareTerm g a (k - 1) k θ := by
        rcases k with _ | j
        · rw [hLdef, leftCut, if_pos rfl, sub_self, zero_mul]
        · rw [Nat.add_sub_cancel, squareTerm, re_vertexCoord_loop_succ hr hk θ]
          nlinarith [hL.2, sq_nonneg (vertexCoord j (loop g a (j + 1) θ)).im]
      nlinarith [mul_pos h0 hsgn]
  · have hsgn := (alternating_sign hrk.pos hrk.strictMono hrk.period
      (i := 2 * q + 1) (by rwa [show 2 * q + 1 + 1 = 2 * q + 2 by ring])).2 (by omega)
    have hnot : ¬∃ q', θ ∈ Ioo ((r k).τ (2 * q')) ((r k).τ (2 * q' + 1)) := fun ⟨q', hq'⟩ =>
      hrk.not_inVert_of_inHor ⟨q, hθ⟩ ⟨q', Ioo_subset_Icc_self hq'⟩
    rw [levelHeight, (h.cuts_eq_one hδ hk).2 hnot]
    set R := rightCut g a δ k (loopX a k θ).re with hRdef
    have hR : R ∈ Icc (0 : ℝ) 1 := by
      rw [hRdef, rightCut]
      split_ifs
      exacts [⟨zero_le_one, le_rfl⟩, ⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.le_one _⟩]
    rw [squareTerm, im_vertexCoord_loop hr hk θ]
    rcases hR.1.eq_or_lt with h0 | h0
    · have hk1 : k + 1 < 2 * g := lt_of_le_of_ne hk fun hz => by
        rw [hRdef, rightCut, if_pos hz] at h0
        exact zero_ne_one h0
      rw [← h0]
      by_cases hre : (vertexCoord k (loop g a k θ)).re = 0
      · refine Or.inr ⟨by rw [hre]; ring, hk1, ?_⟩
        have hs := vertexCoord_eq_zero hr hk (θ := θ)
          (Complex.ext hre (im_vertexCoord_loop hr hk θ))
        rw [(loop_pi_and_zero g a k).1]
        refine (loop_eq_of_sin_eq_zero g a k hs).resolve_left fun he => ?_
        have hx : (loopX a k θ).re = a k := by
          rw [show loopX a k θ = _ from congrArg Prod.fst he, ofReal_re]
        rw [hRdef, hx, rightCut, if_neg (by omega),
          Real.smoothTransition.one_of_one_le] at h0
        · exact zero_ne_one h0
        · rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
          linarith [hδ.2 k hk, hδ.1]
      · refine Or.inl ?_
        have := mul_self_pos.2 hre
        nlinarith
    · refine Or.inl ?_
      nlinarith [mul_neg_of_pos_of_neg h0 hsgn,
        mul_nonneg (sub_nonneg.2 hR.2) (sq_nonneg (vertexCoord k (loop g a k θ)).re)]

/-- **Ordered data are joined to levelled data by moving the heights linearly.** -/
theorem exists_levelled_of_ordered (h : IsRectilinear g a δ d r) (hr : IsRoots g a)
    (hδ : IsWindow g a δ) (he : IsEmbedded g a d) (ho : IsOrdered g a d r) :
    ∃ δ' d', IsWindow g a δ' ∧ IsRectilinear g a δ' d' r ∧ IsEmbedded g a d' ∧
      IsLevelled g a d' r ∧ SpineIsotopic g a (realise g a δ d) (realise g a δ' d') := by
  classical
  have hδ' : IsWindow g a (δ / 3) := hδ.mono (by linarith [hδ.1]) (by linarith [hδ.1])
  have hm := h.mono (show δ / 3 ≤ δ by linarith [hδ.1])
  let Z : ℕ → ℝ → ℝ := fun l θ =>
    if l < 2 * g then levelHeight g a δ l (r l).m (r l).τ θ else d.c l θ 2
  let e : SpineData :=
    { c := fun l θ => !₂[d.c l θ 0, d.c l θ 1, Z l θ]
      ν := d.ν
      p := fun l => !₂[d.p l 0, d.p l 1, 0]
      A := d.A
      B := d.B
      D := fun _ => !₂[0, 0, -1] }
  have hZ : ∀ l, ContDiff ℝ ∞ (Z l) := fun l => by
    by_cases hl : l < 2 * g
    · simp only [Z, hl, if_true]
      exact contDiff_levelHeight hr hl _ _
    · simp only [Z, hl, if_false]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (h.data.smooth_c l)
  have hec : ∀ l, ContDiff ℝ ∞ (e.c l) := fun l => by
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun θ => d.c l θ i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (h.data.smooth_c l)
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [hp 0, hp 1, hZ l]
  have hep : ∀ l, Periodic (e.c l) (2 * π) := fun l θ => by
    show !₂[d.c l (θ + 2 * π) 0, d.c l (θ + 2 * π) 1, Z l (θ + 2 * π)] = _
    simp only [Z, h.data.periodic_c l θ, periodic_levelHeight g a δ l _ _ θ]
    rfl
  have hcd : ∀ l θ, deriv (e.c l) θ 0 = deriv (d.c l) θ 0 ∧ deriv (e.c l) θ 1 = deriv (d.c l) θ 1 ∧
      deriv (e.c l) θ 2 = deriv (Z l) θ := fun l θ => by
    have hd' := h.differentiable_c l θ
    have he' := (hec l).differentiable (by simp) θ
    exact ⟨(Rail.hasDerivAt_coord he' 0).unique (Rail.hasDerivAt_coord hd' 0),
      (Rail.hasDerivAt_coord he' 1).unique (Rail.hasDerivAt_coord hd' 1),
      (Rail.hasDerivAt_coord he' 2).unique ((hZ l).differentiable (by simp) θ).hasDerivAt⟩
  -- the new vertex maps on the windows
  have hwin : ∀ k, k + 1 < 2 * g → ∀ l, l = k ∨ l = k + 1 → ∀ θ : ℝ,
      |(loopX a l θ).re - a (k + 1)| ≤ δ / 3 →
      vertexMap (e.p k) (e.A k) (e.B k) (e.D k) k (loop g a l θ) = e.c l θ ∧
      fderiv ℝ (vertexMap (e.p k) (e.A k) (e.B k) (e.D k) k ∘ loop g a l) θ =
        tangentMap (deriv (e.c l) θ) (e.ν l θ) := by
    intro k hk l hl θ hθ
    have hl' : l < 2 * g := by omega
    have hax := And.intro (h.axis_A k hk) (And.intro (h.axis_B k hk) (h.axis_D k hk))
    have hval : ∀ x : ℝ, |(loopX a l x).re - a (k + 1)| < δ / 2 →
        vertexMap (e.p k) (e.A k) (e.B k) (e.D k) k (loop g a l x) = e.c l x := by
      intro x hx
      have hxδ : |(loopX a l x).re - a (k + 1)| ≤ δ := by linarith [hδ.1]
      have hold : vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k (loop g a l x) = d.c l x := by
        rcases hl with rfl | rfl
        exacts [(h.data.compat_fst l hk x hxδ).1, (h.data.compat_snd k hk x hxδ).1]
      obtain ⟨v0, v1, v2⟩ := vertexMap_apply (p := e.p k) hax.1 hax.2.1
        (D := e.D k) (by simp [e]) k (loop g a l x)
      obtain ⟨w0, w1, -⟩ := vertexMap_apply (p := d.p k) hax.1 hax.2.1 hax.2.2 k (loop g a l x)
      have hZx : Z l x = squareTerm g a k l x := by
        simp only [Z, hl', if_true]
        rcases hl with rfl | rfl
        · exact (levelHeight_window hδ hl' _ _ x).1 hk hx
        · exact (levelHeight_window hδ hl' _ _ x).2 (by omega) hx
      ext i
      fin_cases i
      · show vertexMap _ _ _ _ k _ 0 = d.c l x 0
        rw [v0, ← hold, w0]
        simp [e]
      · show vertexMap _ _ _ _ k _ 1 = d.c l x 1
        rw [v1, ← hold, w1]
        simp [e]
      · show vertexMap _ _ _ _ k _ 2 = Z l x
        rw [v2, hZx, squareTerm]
        simp [e]
    have hθ2 : |(loopX a l θ).re - a (k + 1)| < δ / 2 := by linarith [hδ.1]
    refine ⟨hval θ hθ2, tangentMap_eq ?_ ?_⟩
    · have hd := ((differentiableAt_vertexMap_comp_loop hr hl' (e.p k) (e.A k) (e.B k) (e.D k)
        (k := k) θ).hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_id (θ : ℝ)).ofReal_comp))
      have hev : (fun x : ℝ => vertexMap (e.p k) (e.A k) (e.B k) (e.D k) k (loop g a l x))
          =ᶠ[𝓝 θ] e.c l := by
        filter_upwards [(((contDiff_re_loopX a l).continuous.sub continuous_const).abs.continuousAt
          (x := θ)).eventually_lt continuousAt_const hθ2] with x hx using hval x hx
      simpa using ((hd.congr_of_eventuallyEq hev.symm).deriv).symm
    · obtain ⟨Mr, Mi, Mq, h1, h2, h3, hq, -, -⟩ := hasFDerivAt_vertex_terms hr hk hl θ
      have key : ∀ p A B D : EuclideanSpace ℝ (Fin 3),
          fderiv ℝ (vertexMap p A B D k ∘ loop g a l) θ I = Mr I • A + Mi I • B := fun p A B D => by
        have e' : HasFDerivAt (vertexMap p A B D k ∘ loop g a l)
            (Mr.smulRight A + Mi.smulRight B + Mq.smulRight D) (θ : ℂ) :=
          (((h1.smul_const A).const_add p).add (h2.smul_const B)).add (h3.smul_const D)
        rw [e'.fderiv]
        simp [hq]
      have hθδ : |(loopX a l θ).re - a (k + 1)| ≤ δ := by linarith [hδ.1]
      have hold : fderiv ℝ (vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k ∘ loop g a l) θ I =
          d.ν l θ := by
        rcases hl with rfl | rfl
        · rw [(h.data.compat_fst l hk θ hθδ).2]
          simp [tangentMap_apply]
        · rw [(h.data.compat_snd k hk θ hθδ).2]
          simp [tangentMap_apply]
      rw [key]
      exact (key _ _ _ _).symm.trans hold
  have hed : IsData g a (δ / 3) e :=
    { smooth_c := hec
      smooth_ν := h.data.smooth_ν
      periodic_c := hep
      periodic_ν := h.data.periodic_ν
      compat_fst := fun k hk θ hθ => hwin k hk k (Or.inl rfl) θ hθ
      compat_snd := fun k hk θ hθ => hwin k hk (k + 1) (Or.inr rfl) θ hθ }
  -- the new data are levelled and rectilinear
  have hsign := fun l (hl : l < 2 * g) => h.levelHeight_sign hr hδ hl
  have hlev : IsLevelled g a e r :=
    { joint := fun l hl i => by
        show Z l _ = 0
        simp only [Z, hl, if_true]
        exact ((hsign l hl).1 i).1
      vertical := fun l hl q θ hθ => by
        show 0 < Z l θ ∨ Z l θ = 0 ∧ _
        simp only [Z, hl, if_true]
        exact (hsign l hl).2.1 q θ hθ
      horizontal := fun l hl q θ hθ => by
        show Z l θ < 0 ∨ Z l θ = 0 ∧ _
        simp only [Z, hl, if_true]
        exact (hsign l hl).2.2 q θ hθ
      axis := fun k _ => by simp [e] }
  have hrail : ∀ l < 2 * g, (r l).IsRailOf (e.c l) := fun l hl =>
    { h.rail l hl with
      vertical := fun q θ hθ => (h.rail l hl).vertical q θ hθ
      horizontal := fun q θ hθ => (h.rail l hl).horizontal q θ hθ
      deriv_vertical := fun q θ hθ => by
        rw [(hcd l θ).2.1]
        exact (h.rail l hl).deriv_vertical q θ hθ
      deriv_horizontal := fun q θ hθ => by
        rw [(hcd l θ).1]
        exact (h.rail l hl).deriv_horizontal q θ hθ
      up := fun q => by
        rw [(hcd l _).2.2]
        simp only [Z, hl, if_true]
        exact ((hsign l hl).1 _).2.1 (by omega)
      down := fun q => by
        rw [(hcd l _).2.2]
        simp only [Z, hl, if_true]
        exact ((hsign l hl).1 _).2.2 (by omega) }
  -- at a crossing the new heights are ordered
  have hcross : ∀ k θ j φ, IsCrossing g a d r k θ j φ → Z k θ < Z j φ := by
    intro k θ j φ hc
    obtain ⟨q, hq⟩ := hc.hor
    obtain ⟨q', hq'⟩ := h.exists_vert_interior hc
    have hH := hlev.horizontal k hc.lt_fst q θ hq
    have hV := hlev.vertical j hc.lt_snd q' φ hq'
    rcases hH with hH | ⟨hH, hk1, hloop⟩ <;> rcases hV with hV | ⟨hV, i, hi, hloop'⟩
    · exact hH.trans hV
    · exact hH.trans_le hV.ge
    · exact hH.le.trans_lt hV
    · have hi1 : i + 1 < 2 * g := hi ▸ hc.lt_snd
      obtain ⟨n, hn⟩ := loop_eq_loop_self hr hc.lt_fst hloop
      exact absurd hn (((h.crossing_ne_mark hδ hc).1 n).1 hk1)
  have hm' : IsRectilinear g a (δ / 3) e r :=
    { hm with
      data := hed
      rail := hrail
      axis_D := fun k _ => by simp [e]
      crossing := fun k hk j hj q q' θ hθ φ hφ h0 h1 => by
        by_cases hne : loop g a k θ = loop g a j φ
        exacts [Or.inl hne, Or.inr (hcross k θ j φ ⟨hk, hj, ⟨q, hθ⟩, ⟨q', hφ⟩, h0, h1, hne⟩).ne] }
  -- the segment of heights, with carried normals
  set s : ℝ → ℝ := Real.smoothTransition with hsdef
  have hsI : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let v : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun l t θ =>
    (1 - s t) • deriv (d.c l) θ + s t • deriv (e.c l) θ
  have hv : ∀ l < 2 * g, ∀ t θ, deriv (d.c l) θ ≠ 0 ∧ v l t θ ≠ 0 ∧
      0 < ‖deriv (d.c l) θ‖ * ‖v l t θ‖ + ⟪deriv (d.c l) θ, v l t θ⟫ := by
    intro l hl t θ
    obtain ⟨l₀, hl₀, hl₁⟩ : ∃ l₀, 0 < ⟪l₀, deriv (d.c l) θ⟫ ∧ 0 ≤ ⟪l₀, deriv (e.c l) θ⟫ := by
      by_cases hxy : deriv (d.c l) θ 0 = 0 ∧ deriv (d.c l) θ 1 = 0
      · refine ⟨!₂[0, 0, deriv (d.c l) θ 2], ?_, ?_⟩
        · have h2 : deriv (d.c l) θ 2 ≠ 0 := fun h2 =>
            (h.rail l hl).deriv_ne_zero θ (by ext i; fin_cases i <;> simp [hxy.1, hxy.2, h2])
          simp [PiLp.inner_apply, Fin.sum_univ_three, mul_self_pos.2 h2]
        · have hj : ∃ i, θ = (r l).τ i := by
            obtain ⟨q, hq | hq⟩ := (h.rail l hl).exists_mem θ
            · rcases hq.1.eq_or_lt with e1 | e1
              · exact ⟨_, e1.symm⟩
              rcases hq.2.eq_or_lt with e2 | e2
              · exact ⟨_, e2⟩
              simpa [hxy.2] using (h.rail l hl).deriv_vertical q θ ⟨e1, e2⟩
            · rcases hq.1.eq_or_lt with e1 | e1
              · exact ⟨_, e1.symm⟩
              rcases hq.2.eq_or_lt with e2 | e2
              · exact ⟨_, e2⟩
              simpa [hxy.1] using (h.rail l hl).deriv_horizontal q θ ⟨e1, e2⟩
          obtain ⟨i, rfl⟩ := hj
          simp only [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [RCLike.inner_apply, conj_trivial, (hcd l _).2.2, 
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add, Z, hl,
            if_true]
          have ht := (h.rail l hl).turns (h.differentiable_c l)
          obtain ⟨-, hu, hd'⟩ := (hsign l hl).1 i
          rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi
          · exact (mul_pos (hu hi) (ht.up i hi)).le
          · exact (mul_pos_of_neg_of_neg (hd' hi) (ht.down i hi)).le
      · refine ⟨!₂[deriv (d.c l) θ 0, deriv (d.c l) θ 1, 0], ?_, ?_⟩
        all_goals
          simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
            add_zero, (hcd l θ).1, (hcd l θ).2.1]
        · rcases not_and_or.1 hxy with h' | h' <;>
            nlinarith [mul_self_pos.2 h', mul_self_nonneg (deriv (d.c l) θ 0),
              mul_self_nonneg (deriv (d.c l) θ 1)]
        · exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact ⟨(h.rail l hl).deriv_ne_zero θ,
      norm_mul_add_inner_pos (hsI t) ((hrail l hl).deriv_ne_zero θ) hl₀ hl₁⟩
  have hd0 := h.data.mono (show δ / 3 ≤ δ by linarith [hδ.1])
  let N : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun l t θ =>
    if l < 2 * g then carry (deriv (d.c l) θ) (v l t θ) (d.ν l θ) else d.ν l θ
  let F : ℝ → SpineData := fun t => { d.lerp e (s t) with ν := fun l θ => N l t θ }
  have hder : ∀ t l θ, deriv ((F t).c l) θ = v l t θ := fun t l θ =>
    SpineData.deriv_lerp hd0 hed (s t) l θ
  have hkeep : ∀ (l : ℕ) (t θ : ℝ), (l + 1 < 2 * g ∧ |(loopX a l θ).re - a (l + 1)| ≤ δ / 3 ∨
      ∃ j, l = j + 1 ∧ l < 2 * g ∧ |(loopX a l θ).re - a l| ≤ δ / 3) → N l t θ = d.ν l θ := by
    intro l t θ hw
    simp only [N]
    split_ifs with hl
    swap
    · rfl
    obtain ⟨hv0, hv1, -⟩ := hv l hl t θ
    suffices hperp : ∀ x : EuclideanSpace ℝ (Fin 3),
        (x 0 = deriv (d.c l) θ 0 ∧ x 1 = deriv (d.c l) θ 1) → ⟪x, d.ν l θ⟫ = 0 by
      have e1 := hperp _ ⟨rfl, rfl⟩
      have e2 := hperp (v l t θ) (by
        simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hcd l θ).1, (hcd l θ).2.1]
        constructor <;> ring)
      simp only [carry, turn, inner_add_left, real_inner_smul_left, e1, e2, mul_zero, add_zero,
        zero_div, zero_smul, sub_zero]
    intro x hx
    have hzero : ∀ (S : Set ℝ) (i : Fin 3) (c₀ : ℝ), S ∈ 𝓝 θ → (∀ y ∈ S, d.c l y i = c₀) →
        deriv (d.c l) θ i = 0 := fun S i c₀ hS hc =>
      ((Rail.hasDerivAt_coord (h.differentiable_c l θ) i).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hS fun y hy => (hc y hy).symm)).unique (hasDerivAt_const θ c₀)
    rcases hw with ⟨hk, hθ⟩ | ⟨j, rfl, hk, hθ⟩
    · have hθ' : |(loopX a l θ).re - a (l + 1)| ≤ δ := by linarith [hδ.1]
      obtain ⟨n0, n2⟩ := h.normal_fst_window hr hk hθ'
      obtain ⟨q, hq⟩ := h.window_fst l hk θ hθ'
      have hz := hzero _ 1 _ (Ioo_mem_nhds hq.1 hq.2)
        fun y hy => (h.rail l hl).horizontal q y (Ioo_subset_Icc_self hy)
      simp [PiLp.inner_apply, Fin.sum_univ_three, n0, n2, hx.2, hz]
    · have hθ' : |(loopX a (j + 1) θ).re - a (j + 1)| ≤ δ := by linarith [hδ.1]
      obtain ⟨n1, n2⟩ := h.normal_snd_window hr hk hθ'
      obtain ⟨q, hq⟩ := h.window_snd j hk θ hθ'
      have hz := hzero _ 0 _ (Ioo_mem_nhds hq.1 hq.2)
        fun y hy => (h.rail (j + 1) hl).vertical q y (Ioo_subset_Icc_self hy)
      simp [PiLp.inner_apply, Fin.sum_univ_three, n1, n2, hx.1, hz]
  have hlerpν : ∀ t l θ, (d.lerp e t).ν l θ = d.ν l θ := fun t l θ => by
    show (1 - t) • d.ν l θ + t • d.ν l θ = _
    rw [← add_smul, sub_add_cancel, one_smul]
  have hL := isSmoothData_lerp hd0 hed
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hsN : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => N l p.1 p.2 := fun l => by
    have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (d.c l) p.2 :=
      (contDiff_infty_iff_deriv.1 (h.data.smooth_c l)).2.comp contDiff_snd
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => v l p.1 p.2 :=
      ((contDiff_const.sub (hs.comp contDiff_fst)).smul h0).add
        ((hs.comp contDiff_fst).smul ((contDiff_infty_iff_deriv.1 (hec l)).2.comp contDiff_snd))
    by_cases hl : l < 2 * g
    · simp only [N, hl, if_true]
      exact contDiff_carry h0 h1 ((h.data.smooth_ν l).comp contDiff_snd) fun p => hv l hl p.1 p.2
    · simp only [N, hl, if_false]
      exact (h.data.smooth_ν l).comp contDiff_snd
  have hperN : ∀ l t, Periodic (fun θ => N l t θ) (2 * π) := fun l t θ => by
    simp only [N, v, periodic_deriv (h.data.periodic_c l) θ, periodic_deriv (hep l) θ,
      h.data.periodic_ν l θ]
  have hF : IsSmoothData F :=
    { smooth_c := fun l => by
        exact ContDiff.comp (g := fun p : ℝ × ℝ => (d.lerp e p.1).c l p.2)
          (f := fun p : ℝ × ℝ => (s p.1, p.2)) (hL.smooth_c l)
          ((hs.comp contDiff_fst).prodMk contDiff_snd)
      smooth_ν := hsN
      periodic_c := fun l t => hL.periodic_c l (s t)
      periodic_ν := hperN
      smooth_p := fun l => (hL.smooth_p l).comp hs
      smooth_A := fun l => (hL.smooth_A l).comp hs
      smooth_B := fun l => (hL.smooth_B l).comp hs
      smooth_D := fun l => (hL.smooth_D l).comp hs }
  have hdata : ∀ t, IsData g a (δ / 3) (F t) := fun t => by
    have hl' := hd0.lerp hr hed (s t)
    refine { hl' with
      smooth_ν := fun l => ContDiff.comp (g := fun p : ℝ × ℝ => N l p.1 p.2)
        (f := fun θ : ℝ => (t, θ)) (hsN l) (contDiff_const.prodMk contDiff_id)
      periodic_ν := fun l => hperN l t
      compat_fst := fun k hk θ hθ => ?_
      compat_snd := fun k hk θ hθ => ?_ }
    · obtain ⟨e1, e2⟩ := hl'.compat_fst k hk θ hθ
      refine ⟨e1, e2.trans ?_⟩
      show tangentMap (deriv ((d.lerp e (s t)).c k) θ) ((d.lerp e (s t)).ν k θ) =
        tangentMap (deriv ((d.lerp e (s t)).c k) θ) (N k t θ)
      rw [hlerpν, hkeep k t θ (Or.inl ⟨hk, hθ⟩)]
    · obtain ⟨e1, e2⟩ := hl'.compat_snd k hk θ hθ
      refine ⟨e1, e2.trans ?_⟩
      show tangentMap (deriv ((d.lerp e (s t)).c (k + 1)) θ) ((d.lerp e (s t)).ν (k + 1) θ) =
        tangentMap (deriv ((d.lerp e (s t)).c (k + 1)) θ) (N (k + 1) t θ)
      rw [hlerpν, hkeep (k + 1) t θ (Or.inr ⟨k, rfl, hk, hθ⟩)]
  have hemb : ∀ t, IsEmbedded g a (F t) := fun t => by
    refine ⟨fun k hk j hj θ φ heq => ?_, fun k hk θ => ?_⟩
    · by_contra hne
      have hco : ∀ i : Fin 3, (1 - s t) * (d.c k θ i - d.c j φ i) +
          s t * (e.c k θ i - e.c j φ i) = 0 := fun i => by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) heq
        simp only [F, SpineData.lerp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        linarith
      have h0 : d.c k θ 0 = d.c j φ 0 := by
        have := hco 0
        rw [show e.c k θ 0 = d.c k θ 0 from rfl, show e.c j φ 0 = d.c j φ 0 from rfl] at this
        linarith
      have h1 : d.c k θ 1 = d.c j φ 1 := by
        have := hco 1
        rw [show e.c k θ 1 = d.c k θ 1 from rfl, show e.c j φ 1 = d.c j φ 1 from rfl] at this
        linarith
      have h2 := hco 2
      rw [show e.c k θ 2 = Z k θ from rfl, show e.c j φ 2 = Z j φ from rfl] at h2
      have hord := (isOrdered_iff g a d r).1 ho
      have key : ∀ x y : ℝ, x < 0 → y < 0 → (1 - s t) * x + s t * y < 0 := fun x y hx hy => by
        rcases (hsI t).1.eq_or_lt with hz | hz
        · rw [← hz]; linarith
        · nlinarith [mul_neg_of_pos_of_neg hz hy,
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hsI t).2) hx.le]
      rcases (h.planar_cases hk hj h0 h1).resolve_left hne with hc | hc
      · linarith [key _ _ (sub_neg.2 (hord _ _ _ _ hc)) (sub_neg.2 (hcross _ _ _ _ hc))]
      · linarith [key _ _ (sub_neg.2 (hord _ _ _ _ hc)) (sub_neg.2 (hcross _ _ _ _ hc))]
    · rw [hder, show (F t).ν k θ = carry (deriv (d.c k) θ) (v k t θ) (d.ν k θ) from if_pos hk]
      obtain ⟨a0, a1, a2⟩ := hv k hk t θ
      exact injective_tangentMap_carry (he.independent k hk θ) a0 a1 a2
  have hiso := spineIsotopic_realise_of_family hr hδ' hF fun t _ => ⟨hdata t, hemb t⟩
  have hzero : F 0 = d := by
    have hν : (fun l θ => N l 0 θ) = d.ν := funext₂ fun l θ => by
      simp only [N]
      split_ifs with hl
      · have : v l 0 θ = deriv (d.c l) θ := by simp [v, hsdef, Real.smoothTransition.zero]
        rw [this]
        exact carry_self ((h.rail l hl).deriv_ne_zero θ) _
      · rfl
    show { d.lerp e (s 0) with ν := fun l θ => N l 0 θ } = d
    rw [hν, hsdef, Real.smoothTransition.zero, SpineData.lerp_zero]
  have hone : F 1 = { e with ν := fun l θ => N l 1 θ } := by
    show { d.lerp e (s 1) with ν := fun l θ => N l 1 θ } = _
    rw [hsdef, Real.smoothTransition.one, SpineData.lerp_one]
  have h1 := hdata 1
  have h1' := hemb 1
  rw [hone] at h1 h1'
  rw [hzero, hone] at hiso
  exact ⟨δ / 3, { e with ν := fun l θ => N l 1 θ }, hδ', { hm' with data := h1 }, h1',
    { hlev with }, (spineIsotopic_realise_mono hr hδ hδ'.1 (by linarith [hδ.1]) h.data he).trans
      hiso⟩

end IsRectilinear

end Knot.SpineModel

end
