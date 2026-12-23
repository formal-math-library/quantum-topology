/-
The powers of the norms of the curvature tensors which are subsolutions near a puncture.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Bernstein
import Canon.Lemmas.Gauge.RemovableSingularity.KatoAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Subsolutions from the curvature

Let the curvature of a connection on an open set of `ℝ⁴` satisfy the divergence system for a `G`
close to the identity, and be nearly anti-self-dual in the sense that three combinations are
small multiples of it.  By the refined Kato inequality `(|F|² + 1) ^ (3 / 8)` is a subsolution
with potential `C (|F| + 1)`, and where the tensors of order at most `k` are bounded
`(|D^(k+1) F|² + 1) ^ (5 / 8)` is one with a constant potential.

## Main results

* `Gauge.RemovableSingularity.lap_rpow`
* `Gauge.RemovableSingularity.IsNearlyAsd`
* `Gauge.RemovableSingularity.exists_lap_rpow_curvature_ge`
* `Gauge.RemovableSingularity.exists_lap_rpow_covNormSq_ge`
-/

open Set Filter Metric Topology Gauge.CurvatureEstimates
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Gauge.RemovableSingularity

/-- Three combinations of the curvature, vanishing for an anti-self-dual curvature of the
standard metric, are multiples of the curvature by coefficients which are at most `ν`, with
derivatives at most `C`. -/
def IsNearlyAsd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (β : InvariantBracket V) (U : Set (Space 4)) (a : Fin 4 → Space 4 → V) (ν C : ℝ) : Prop :=
  ∃ w : Fin 3 → Fin 4 → Fin 4 → Space 4 → ℝ, (∀ m p q, ContDiffOn ℝ ∞ (w m p q) U) ∧
    (∀ m p q, ∀ x ∈ U, |w m p q x| ≤ ν ∧ ∀ k, |pd k (w m p q) x| ≤ C) ∧
    ∀ m, ∀ x ∈ U, ![curv β a 0 1, curv β a 0 2, curv β a 0 3] m x +
      ![curv β a 2 3, curv β a 3 1, curv β a 1 2] m x =
        ∑ p, ∑ q, w m p q x • curv β a p q x

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The operator `G^il ∂_l ∂_i` on a real power of a positive function. -/
theorem lap_rpow {U : Set (Space n)} (hU : IsOpen U) {f : Space n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hpos : ∀ y ∈ U, 0 < f y) {x : Space n} (hx : x ∈ U) (q : ℝ)
    (G : Fin n → Fin n → Space n → ℝ) :
    lap G (fun y => f y ^ q) x = q * f x ^ (q - 1) * lap G f x +
      q * (q - 1) * f x ^ (q - 2) * ∑ i, ∑ l, G i l x * (pd i f x * pd l f x) := by
  have hd : ∀ {φ : Space n → ℝ}, ContDiffOn ℝ ∞ φ U → ∀ {y}, y ∈ U → DifferentiableAt ℝ φ y :=
    fun hφ _ hy => differentiableAt_of_contDiffOn hU hφ hy
  have h1 : ∀ (p : ℝ) (i : Fin n), ∀ y ∈ U,
      pd i (fun z => f z ^ p) y = p * f y ^ (p - 1) * pd i f y := fun p i y hy => by
    rw [pd, ((hd hf hy).hasFDerivAt.rpow_const (Or.inl (hpos y hy).ne')).fderiv]
    simp [pd]
  simp only [lap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have hp : DifferentiableAt ℝ (fun y => f y ^ (q - 1)) x :=
    ((hd hf hx).hasFDerivAt.rpow_const (Or.inl (hpos x hx).ne')).differentiableAt
  have hp' : DifferentiableAt ℝ (fun y => q * f y ^ (q - 1)) x :=
    (differentiableAt_const q).mul hp
  rw [pd_congr hU (fun y hy => h1 q i y hy) hx, pd_mul hp' (hd (contDiffOn_pd hU hf i) hx),
    pd_mul (differentiableAt_const q) hp, pd_const, h1 (q - 1) l x hx,
    show q - 1 - 1 = q - 2 by ring]
  ring

/-- A matrix field near the identity is nearly the standard quadratic form. -/
theorem abs_sum_mul_sub_le {H : Fin n → Fin n → ℝ} {ν : ℝ}
    (hν : ∀ i l, |H i l - (1 : Matrix (Fin n) (Fin n) ℝ) i l| ≤ ν) (ξ : Fin n → ℝ) :
    |∑ i, ∑ l, H i l * ξ i * ξ l - ∑ i, ξ i ^ 2| ≤ n * ν * ∑ i, ξ i ^ 2 := by
  have e : ∑ i, ∑ l, H i l * ξ i * ξ l - ∑ i, ξ i ^ 2 =
      ∑ i, ∑ l, (H i l - (1 : Matrix (Fin n) (Fin n) ℝ) i l) * (ξ i * ξ l) := by
    simp [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, sq, mul_assoc]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)).trans
      (le_of_eq (?_ : ∑ i : Fin n, ∑ l : Fin n, ν * ((ξ i ^ 2 + ξ l ^ 2) / 2) = _)))
  · rw [abs_mul]
    refine mul_le_mul (hν i l) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hν i l))
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (ξ i + ξ l), sq_nonneg (ξ i - ξ l)]
  · simp only [add_div, mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    ring

/-- The partial derivative of the squared norm of a curvature tensor. -/
theorem pd_covNormSq {β : InvariantBracket V} {a : Fin n → Space n → V} {U : Set (Space n)}
    (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (k : ℕ) {x : Space n} (hx : x ∈ U)
    (l : Fin n) :
    pd l (covNormSq β a k) x =
      2 * ∑ I, ⟪covTensor β a k I x, covD β a l (covTensor β a k I) x⟫ := by
  have hd : ∀ I, DifferentiableAt ℝ (covTensor β a k I) x := fun I =>
    differentiableAt_of_contDiffOn hU (contDiffOn_covTensor hU ha k I) hx
  have e : covNormSq β a k = fun y => ∑ I, ⟪covTensor β a k I y, covTensor β a k I y⟫ := by
    funext y
    simp [covNormSq]
  rw [e, pd_sum _ (fun I _ => (hd I).inner ℝ (hd I)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [pd_inner (β := β) (a := a) (hd I) (hd I), real_inner_comm (covTensor β a k I x)]
  ring

/-- The squared gradient of the squared norm of a tensor. -/
theorem sum_pd_covNormSq_sq_le {β : InvariantBracket V} {a : Fin n → Space n → V}
    {U : Set (Space n)} (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (k : ℕ) {x : Space n}
    (hx : x ∈ U) :
    ∑ l, pd l (covNormSq β a k) x ^ 2 ≤ 4 * covNormSq β a k x * covNormSq β a (k + 1) x := by
  rw [← sum_norm_covD_sq, Finset.sum_comm (f := fun I i => ‖covD β a i (covTensor β a k I) x‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [pd_covNormSq hU ha k hx, mul_pow, mul_assoc]
  norm_num
  rw [covNormSq]
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun I _ => abs_real_inner_le_norm _ _)) 2 |>.trans' (le_of_eq (sq_abs _).symm))
    ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Sums over pairs of indices. -/
theorem sum_pair {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → M) :
    ∑ I : Fin (0 + 2) → Fin 4, f (I 0) (I 1) = ∑ p, ∑ q, f p q := by
  rw [← Fintype.sum_prod_type' (f := f)]
  exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _ _ fun _ => rfl

variable {U : Set (Space 4)} {ι : Type*} {G : ι → Fin 4 → Fin 4 → Space 4 → ℝ}
  {b : ι → Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ} {β : InvariantBracket V}
  {a : ι → Fin 4 → Space 4 → V} {μ : ℝ}

/-- The squared norm of the curvature, over pairs. -/
theorem covNormSq_zero (a : Fin 4 → Space 4 → V) (x : Space 4) :
    covNormSq β a 0 x = normSq₂ fun p q => curv β a p q x :=
  sum_pair fun p q => ‖curv β a p q x‖ ^ 2

/-- The squared norm of the first tensor, over triples. -/
theorem covNormSq_one (a : Fin 4 → Space 4 → V) (x : Space 4) :
    covNormSq β a 1 x = ∑ k, normSq₂ fun p q => covD β a k (curv β a p q) x := by
  rw [← sum_norm_covD_sq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    sum_pair fun p q => ‖covD β a k (curv β a p q) x‖ ^ 2

/-- The curvature satisfies a second order equation with at most quadratic right-hand side. -/
theorem exists_norm_covLap_curv_le (hs : IsSystem β U G b a μ) (c : ι) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ U, ∀ p q, ‖covLap β (G c) (a c) (curv β (a c) p q) x‖ ≤
      C * (√(covNormSq β (a c) 1 x) + √(covNormSq β (a c) 0 x) + covNormSq β (a c) 0 x) := by
  have hU := hs.isOpen
  choose Cg hCg0 hCg using fun i l => (hs.unifG i l).exists_bound
  choose Cg' hCg'0 hCg' using fun i l j => ((hs.unifG i l).pd hU j).exists_bound
  choose Cb hCb0 hCb using fun k p q => (hs.unifb k p q).exists_bound
  choose Cb' hCb'0 hCb' using fun k p q j => ((hs.unifb k p q).pd hU j).exists_bound
  set K : ℝ := ‖β.toCLM‖
  set C₁ : Fin 4 → Fin 4 → ℝ := fun j k => (∑ i, ∑ l, (Cg i l * K + Cg' i l j)) +
    ∑ p, ∑ q, (Cb' k p q j + Cb k p q)
  have hC₁ : ∀ j k, 0 ≤ C₁ j k := fun j k =>
    add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      add_nonneg (mul_nonneg (hCg0 i l) β.toCLM.opNorm_nonneg) (hCg'0 i l j))
      (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
        add_nonneg (hCb'0 k p q j) (hCb0 k p q))
  refine ⟨2 * ∑ j, ∑ k, C₁ j k, mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => hC₁ j k), fun x hx p q => ?_⟩
  have hF : ∀ p q, ContDiffOn ℝ ∞ (curv β (a c) p q) U :=
    fun p q => contDiffOn_curv hU (hs.smooth c) p q
  have hD : ∀ l p q, ContDiffOn ℝ ∞ (covD β (a c) l (curv β (a c) p q)) U :=
    fun l p q => contDiffOn_covD hU (hs.smooth c) (hF p q) l
  have hd : ∀ {φ : Space 4 → V}, ContDiffOn ℝ ∞ φ U → DifferentiableAt ℝ φ x :=
    fun hφ => differentiableAt_of_contDiffOn hU hφ hx
  set s₀ := √(covNormSq β (a c) 0 x) with hs₀
  set s₁ := √(covNormSq β (a c) 1 x) with hs₁
  set T := s₁ + s₀ + covNormSq β (a c) 0 x with hT
  have h00 : 0 ≤ s₀ := Real.sqrt_nonneg _
  have h10 : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hS0 := covNormSq_nonneg (β := β) (a := a c) 0 x
  have hFn : ∀ p q, ‖curv β (a c) p q x‖ ≤ s₀ := fun p q => by
    simpa [covTensor] using norm_covTensor_le (β := β) (a := a c) 0 ![p, q] x
  have hDn : ∀ l p q, ‖covD β (a c) l (curv β (a c) p q) x‖ ≤ s₁ := fun l p q => by
    rw [← covTensor_triple]
    exact norm_covTensor_le 1 _ x
  -- the divergence equation differentiated
  have key : ∀ j k, ‖∑ i, ∑ l, G c i l x • covD β (a c) l (covD β (a c) j (curv β (a c) k i)) x‖ ≤
      C₁ j k * T := by
    intro j k
    have hgD : ∀ i l, ContDiffOn ℝ ∞
        (fun y => G c i l y • covD β (a c) l (curv β (a c) k i) y) U :=
      fun i l => ((hs.unifG i l).1 c).smul (hD l k i)
    have hbF : ∀ p q, ContDiffOn ℝ ∞ (fun y => b c k p q y • -curv β (a c) p q y) U :=
      fun p q => ((hs.unifb k p q).1 c).smul (hF p q).neg
    have e : EqOn (fun y => ∑ i, ∑ l, G c i l y • covD β (a c) l (curv β (a c) k i) y)
        (fun y => ∑ p, ∑ q, b c k p q y • -curv β (a c) p q y) U := fun y hy => by
      have hk : ∀ i l, covD β (a c) l (curv β (a c) k i) y =
          -covD β (a c) l (curv β (a c) i k) y := fun i l => by
        rw [← covD_neg]
        exact congrArg (fun f => covD β (a c) l f y) (funext (curv_swap k i))
      simp only [hk, smul_neg, Finset.sum_neg_distrib, hs.divEq c k y hy]
    have e1 := covD_congr (β := β) (a := a c) hU e hx j
    rw [covD_sum _ (fun i _ => hd (ContDiffOn.sum fun l _ => hgD i l)),
      covD_sum _ (fun p _ => hd (ContDiffOn.sum fun q _ => hbF p q))] at e1
    have e2 : ∑ i, ∑ l, G c i l x • covD β (a c) l (covD β (a c) j (curv β (a c) k i)) x =
        ∑ i, ∑ l, (G c i l x • β.toCLM (curv β (a c) l j x) (curv β (a c) k i x) -
          pd j (G c i l) x • covD β (a c) l (curv β (a c) k i) x) +
        ∑ p, ∑ q, (pd j (b c k p q) x • -curv β (a c) p q x +
          b c k p q x • -covD β (a c) j (curv β (a c) p q) x) := by
      have e3 : ∑ p, covD β (a c) j (fun y => ∑ q, b c k p q y • -curv β (a c) p q y) x =
          ∑ p, ∑ q, (pd j (b c k p q) x • -curv β (a c) p q x +
            b c k p q x • -covD β (a c) j (curv β (a c) p q) x) :=
        Finset.sum_congr rfl fun p _ => by
          rw [covD_sum _ fun q _ => hd (hbF p q)]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [covD_smul (f := fun y => -curv β (a c) p q y)
            (differentiableAt_of_contDiffOn hU ((hs.unifb k p q).1 c) hx)
            (hd (hF p q).neg), covD_neg]
      rw [← e3, ← e1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [covD_sum _ fun l _ => hd (hgD i l), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [covD_smul (differentiableAt_of_contDiffOn hU ((hs.unifG i l).1 c) hx) (hd (hD l k i)),
        covD_comm hU (hs.smooth c) (hF k i) hx l j, smul_add]
      abel
    rw [e2, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)))
    · rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, add_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine add_le_add ?_ (mul_le_mul (hCg' i l j c x hx) ((hDn l k i).trans (by linarith))
        (norm_nonneg _) (hCg'0 i l j))
      rw [mul_assoc]
      refine mul_le_mul (hCg i l c x hx) ?_ (norm_nonneg _) (hCg0 i l)
      refine (β.toCLM.le_opNorm₂ _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (((mul_le_mul (hFn l j) (hFn k i) (norm_nonneg _) h00)).trans
        ?_) β.toCLM.opNorm_nonneg
      rw [hs₀, Real.mul_self_sqrt hS0]
      linarith
    · rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, norm_neg, add_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul (hCb' k p q j c x hx) ((hFn p q).trans (by linarith))
          (norm_nonneg _) (hCb'0 k p q j))
        (mul_le_mul (hCb k p q c x hx) ((hDn j p q).trans (by linarith)) (norm_nonneg _)
          (hCb0 k p q))
  -- the Bianchi identity
  have e : ∀ i, EqOn (covD β (a c) i (curv β (a c) p q))
      (fun y => covD β (a c) q (curv β (a c) p i) y - covD β (a c) p (curv β (a c) q i) y) U :=
    fun i y hy => by
      have h := covD_curv_cyclic (β := β) hU (hs.smooth c) hy i p q
      have hswap : covD β (a c) q (curv β (a c) i p) y = -covD β (a c) q (curv β (a c) p i) y := by
        rw [← covD_neg]
        exact congrArg (fun f => covD β (a c) q f y) (funext (curv_swap i p))
      rw [hswap] at h
      show covD β (a c) i (curv β (a c) p q) y = _
      linear_combination (norm := module) h
  have e' : covLap β (G c) (a c) (curv β (a c) p q) x =
      ∑ i, ∑ l, G c i l x • covD β (a c) l (covD β (a c) q (curv β (a c) p i)) x -
      ∑ i, ∑ l, G c i l x • covD β (a c) l (covD β (a c) p (curv β (a c) q i)) x := by
    simp only [covLap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [covD_congr hU (e i) hx, ← smul_sub]
    congr 1
    have hn : DifferentiableAt ℝ (fun y => -covD β (a c) p (curv β (a c) q i) y) x :=
      hd (hD p q i).neg
    have := covD_add (β := β) (a := a c) (hd (hD q p i)) hn l
    simpa only [← sub_eq_add_neg, covD_neg] using this
  have hCle : ∀ j k, C₁ j k ≤ ∑ j, ∑ k, C₁ j k := fun j k =>
    (Finset.single_le_sum (f := C₁ j) (fun k _ => hC₁ j k) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, C₁ j k)
        (fun j _ => Finset.sum_nonneg fun k _ => hC₁ j k) (Finset.mem_univ j))
  have hT0 : 0 ≤ T := by positivity
  rw [e']
  refine (norm_sub_le _ _).trans ((add_le_add (key q p) (key p q)).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_right (hCle q p) hT0)
    (mul_le_mul_of_nonneg_right (hCle p q) hT0)).trans (le_of_eq (by ring))

/-- The balance of the equation against the refined Kato inequality. -/
theorem kato_balance {ν C K z y S S₁ L P : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 100000) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hz0 : 0 ≤ z) (hz : z ^ 2 = S) (hy : y ^ 2 = S₁)
    (hL : 2 * (1 - 4 * ν) * S₁ - C * ((y + z + S) * z) ≤ L)
    (hP : P ≤ (1 + 4 * ν) * (4 * (S * (19 / 25 * S₁ + 10000 * (K * S + 96 * ν ^ 2 * S₁))))) :
    -((25 * C ^ 2 + 2 * C + 3 * 10000 * K + 1) * (z + 1)) * (S + 1) ≤
      L - 5 / 8 * (P / (S + 1)) := by
  have hS0 : 0 ≤ S := hz ▸ sq_nonneg z
  have hS₁0 : 0 ≤ S₁ := hy ▸ sq_nonneg y
  have habs : C * (y * z) ≤ 1 / 100 * S₁ + 25 * C ^ 2 * S := by
    have e : (y / 10 - 5 * C * z) ^ 2 = y ^ 2 / 100 - C * (y * z) + 25 * C ^ 2 * z ^ 2 := by ring
    rw [hy, hz] at e
    linarith [sq_nonneg (y / 10 - 5 * C * z)]
  set Q : ℝ := 19 / 25 * S₁ + 10000 * (K * S + 96 * ν ^ 2 * S₁)
  have hQ0 : 0 ≤ Q := by positivity
  have hS1 : 0 < S + 1 := by linarith
  have hP' : P / (S + 1) ≤ (1 + 4 * ν) * (4 * Q) := by
    rw [div_le_iff₀ hS1]
    refine hP.trans (le_of_eq_of_le (?_ : _ = (1 + 4 * ν) * (4 * Q) * S) ?_)
    · ring
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hν2 : ν ^ 2 * S₁ ≤ 1 / 10000000000 * S₁ :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hν0 hν 2).trans (by norm_num)) hS₁0
  have hQ : Q ≤ 77 / 100 * S₁ + 10000 * (K * S) := by simp only [Q]; linarith
  have hν4 : 1 + 4 * ν ≤ 101 / 100 := by linarith
  have hp : 5 / 8 * (P / (S + 1)) ≤ 195 / 100 * S₁ + 3 * 10000 * (K * S) := by
    have h := hP'.trans (mul_le_mul hν4 (mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 4))
      (by positivity) (by norm_num))
    linarith [mul_nonneg hK hS0]
  have hl : (2 - 8 / 100000 - 1 / 100) * S₁ - (25 * C ^ 2 * S + C * (S + S * z)) ≤ L := by
    have e : C * ((y + z + S) * z) = C * (y * z) + C * (S + S * z) := by rw [← hz]; ring
    linarith [hL, habs, e, mul_le_mul_of_nonneg_right hν hS₁0]
  have hSf : S ≤ (z + 1) * (S + 1) := by nlinarith
  have hz1 : S + S * z ≤ (z + 1) * (S + 1) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hSf (by positivity : (0 : ℝ) ≤ 25 * C ^ 2),
    mul_le_mul_of_nonneg_left hz1 hC,
    mul_le_mul_of_nonneg_left hSf (by positivity : (0 : ℝ) ≤ 3 * 10000 * K),
    mul_nonneg hC (mul_nonneg (add_nonneg hz0 zero_le_one) hS1.le),
    mul_nonneg (add_nonneg hz0 zero_le_one) hS1.le]

variable [FiniteDimensional ℝ V]

/-- **The curvature gives a subsolution.**  For a curvature which is nearly anti-self-dual and
solves the system for a `G` near the identity, `(|F|² + 1) ^ (3 / 8)` is a subsolution with
potential `C (|F| + 1)`. -/
theorem exists_lap_rpow_curvature_ge (hs : IsSystem β U G b a μ) (c : ι) {ν C₀ : ℝ}
    (hν : ν ≤ 1 / 100000) (hG : ∀ x ∈ U, ∀ i l,
      |G c i l x - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν)
    (hasd : IsNearlyAsd β U (a c) ν C₀) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ U,
      -(C * (√(covNormSq β (a c) 0 x) + 1)) * (covNormSq β (a c) 0 x + 1) ^ (3 / 8 : ℝ) ≤
        lap (G c) (fun y => (covNormSq β (a c) 0 y + 1) ^ (3 / 8 : ℝ)) x := by
  have hU := hs.isOpen
  have ha := hs.smooth c
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_covLap_curv_le hs c
  obtain ⟨w, hw, hwb, hwe⟩ := hasd
  -- constants: `C₁'` for the inner product with the equation, `K` for the defect
  set C₁' : ℝ := 2 * (16 * C₁)
  set K : ℝ := 4 * (3 * (2 * (16 * C₀ ^ 2)))
  refine ⟨25 * C₁' ^ 2 + 2 * C₁' + 3 * 10000 * K + 1, by positivity, fun x hx => ?_⟩
  set S : Space 4 → ℝ := covNormSq β (a c) 0
  set S₁ := covNormSq β (a c) 1 x
  have hS0 : ∀ y, 0 ≤ S y := fun y => covNormSq_nonneg 0 y
  have hS₁0 : 0 ≤ S₁ := covNormSq_nonneg 1 x
  have hν0 : 0 ≤ ν := (abs_nonneg _).trans (hG x hx 0 0)
  have hSs : ContDiffOn ℝ ∞ S U := contDiffOn_covNormSq hU ha 0
  have hf : ContDiffOn ℝ ∞ (fun y => S y + 1) U := hSs.add contDiffOn_const
  have hpd : ∀ i, ∀ y ∈ U, pd i (fun z => S z + 1) y = pd i S y := fun i y hy => by
    rw [pd_add (differentiableAt_of_contDiffOn hU hSs hy) (differentiableAt_const _), pd_const,
      add_zero]
  have hlap1 : lap (G c) (fun y => S y + 1) x = lap (G c) S x := by
    simp only [lap]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [pd_congr hU (fun y hy => hpd i y hy) hx]
  rw [lap_rpow hU hf (fun y _ => by linarith [hS0 y]) hx, hlap1]
  simp only [hpd _ x hx]
  set P : ℝ := ∑ i, ∑ l, G c i l x * (pd i S x * pd l S x)
  -- the defect of anti-self-duality of the derivative
  set F : Fin 4 → Fin 4 → V := fun p q => curv β (a c) p q x
  set d : Fin 4 → Fin 4 → Fin 4 → V := fun k p q => covD β (a c) k (curv β (a c) p q) x
  have hSF : S x = normSq₂ F := covNormSq_zero (a c) x
  have hS₁d : S₁ = ∑ k, normSq₂ (d k) := covNormSq_one (a c) x
  have hdef : ∑ k, asdDefect (d k) ≤ K * S x + 96 * ν ^ 2 * S₁ := by
    have hsm : ∀ {p q}, ContDiffOn ℝ ∞ (curv β (a c) p q) U := fun {p q} => contDiffOn_curv hU ha p q
    have hone : ∀ k m, ‖![d k 0 1, d k 0 2, d k 0 3] m + ![d k 2 3, d k 3 1, d k 1 2] m‖ ^ 2 ≤
        2 * (16 * C₀ ^ 2 * S x) + 2 * (16 * ν ^ 2 * normSq₂ (d k)) := by
      intro k m
      have he : EqOn (fun y => ![curv β (a c) 0 1, curv β (a c) 0 2, curv β (a c) 0 3] m y +
          ![curv β (a c) 2 3, curv β (a c) 3 1, curv β (a c) 1 2] m y)
          (fun y => ∑ p, ∑ q, w m p q y • curv β (a c) p q y) U := fun y hy => hwe m y hy
      have h1 := covD_congr (β := β) (a := a c) hU he hx k
      have hdd : ∀ p q, DifferentiableAt ℝ (fun y => w m p q y • curv β (a c) p q y) x :=
        fun p q => differentiableAt_of_contDiffOn hU ((hw m p q).smul hsm) hx
      rw [covD_sum _ (fun p _ => DifferentiableAt.fun_sum fun q _ => hdd p q)] at h1
      simp only [covD_sum (β := β) (a := a c) _ (fun q (_ : q ∈ Finset.univ) => hdd _ q),
        covD_smul (differentiableAt_of_contDiffOn hU (hw m _ _) hx)
          (differentiableAt_of_contDiffOn hU hsm hx)] at h1
      have hlhs : covD β (a c) k (fun y => ![curv β (a c) 0 1, curv β (a c) 0 2,
          curv β (a c) 0 3] m y + ![curv β (a c) 2 3, curv β (a c) 3 1, curv β (a c) 1 2] m y) x =
          ![d k 0 1, d k 0 2, d k 0 3] m + ![d k 2 3, d k 3 1, d k 1 2] m := by
        fin_cases m <;>
          exact covD_add (differentiableAt_of_contDiffOn hU hsm hx)
            (differentiableAt_of_contDiffOn hU hsm hx) k
      rw [← hlhs, h1, show (∑ p, ∑ q, (pd k (w m p q) x • curv β (a c) p q x +
          w m p q x • covD β (a c) k (curv β (a c) p q) x)) =
            (∑ p, ∑ q, pd k (w m p q) x • F p q) + ∑ p, ∑ q, w m p q x • d k p q by
          simp only [Finset.sum_add_distrib, F, d]]
      have hsum : ∀ (z : Fin 4 → Fin 4 → ℝ) (H : Fin 4 → Fin 4 → V) {B : ℝ},
          (∀ p q, |z p q| ≤ B) → ‖∑ p, ∑ q, z p q • H p q‖ ^ 2 ≤ 16 * B ^ 2 * normSq₂ H := by
        intro z H B hB
        simp only [normSq₂, ← Fintype.sum_prod_type']
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
          (sq_sum_le_card_mul_sum_sq.trans ?_)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc]
        norm_num
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, mul_pow, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB _ _) 2) (sq_nonneg _)
      have hA := hsum _ F fun p q => ((hwb m p q x hx).2 k)
      have hB := hsum _ (d k) fun p q => (hwb m p q x hx).1
      rw [hSF]
      have := norm_add_sq_le (t := 1) one_pos (∑ p, ∑ q, pd k (w m p q) x • F p q)
        (∑ p, ∑ q, w m p q x • d k p q)
      norm_num at this
      linarith
    calc ∑ k, asdDefect (d k)
        ≤ ∑ k, 3 * (2 * (16 * C₀ ^ 2 * S x) + 2 * (16 * ν ^ 2 * normSq₂ (d k))) :=
          Finset.sum_le_sum fun k _ => by
            have h0 := hone k 0
            have h1 := hone k 1
            have h2 := hone k 2
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
            simp only [asdDefect]
            linarith
      _ = _ := by
          rw [hS₁d]
          simp only [K, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- the gradient of the squared norm, by Kato
  have hP : P ≤ (1 + 4 * ν) * (4 * (S x * (19 / 25 * S₁ + 10000 * (K * S x + 96 * ν ^ 2 * S₁)))) := by
    have h1 := (abs_le.1 (abs_sum_mul_sub_le (H := fun i l => G c i l x) (hG x hx)
      fun i => pd i S x)).2
    have h2 : ∑ i, pd i S x ^ 2 ≤
        4 * (S x * (19 / 25 * S₁ + 10000 * (K * S x + 96 * ν ^ 2 * S₁))) := by
      have hk : ∀ i, pd i S x = 2 * ∑ p, ∑ q, ⟪F p q, d i p q⟫ := fun i => by
        rw [pd_covNormSq hU ha 0 hx, ← sum_pair fun p q => ⟪F p q, d i p q⟫]
        rfl
      simp only [hk, mul_pow, ← Finset.mul_sum]
      norm_num
      refine (sum_inner_sq_le F (fun k p q => ?_) fun i j k => ?_).trans ?_
      · show covD β (a c) k (curv β (a c) p q) x = -covD β (a c) k (curv β (a c) q p) x
        rw [← covD_neg]
        exact congrArg (fun f => covD β (a c) k f x) (funext (curv_swap p q))
      · exact covD_curv_cyclic hU ha hx i j k
      · rw [← hSF, ← hS₁d]
        refine mul_le_mul_of_nonneg_left ?_ (hS0 x)
        linarith
    have hPe : P = ∑ i, ∑ l, G c i l x * pd i S x * pd l S x := by simp only [P, mul_assoc]
    norm_num at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + 4 * ν)]
  -- the equation
  have hL : 2 * (1 - 4 * ν) * S₁ - C₁' * ((√S₁ + √(S x) + S x) * √(S x)) ≤ lap (G c) S x := by
    rw [lap_covNormSq hU ha 0 hx, Finset.sum_add_distrib, sub_eq_add_neg]
    refine add_le_add ?_ ?_
    · rw [show S₁ = covNormSq β (a c) (0 + 1) x from rfl, ← sum_norm_covD_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_sum_norm_sq_le (fun ξ => ?_) _) zero_le_two
      have := (abs_le.1 (abs_sum_mul_sub_le (H := fun i l => G c i l x) (hG x hx) ξ)).1
      norm_num at this
      linarith
    · have hb : ∀ I : Fin (0 + 2) → Fin 4,
          -(2 * (C₁ * (√S₁ + √(S x) + S x) * √(S x))) ≤
            2 * ⟪covLap β (G c) (a c) (covTensor β (a c) 0 I) x, covTensor β (a c) 0 I x⟫ := by
        intro I
        have h := (abs_real_inner_le_norm (covLap β (G c) (a c) (covTensor β (a c) 0 I) x)
          (covTensor β (a c) 0 I x)).trans (mul_le_mul (hC₁ x hx (I 0) (I 1))
            (norm_covTensor_le 0 I x) (norm_nonneg _)
            (mul_nonneg hC₁0 (by have := hS0 x; positivity)))
        linarith [(abs_le.1 h).1]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun I _ => hb I)
      simp [C₁']
      ring
  -- assemble
  set z : ℝ := √(S x)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz : z ^ 2 = S x := Real.sq_sqrt (hS0 x)
  have hy : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS₁0
  have hC₁'0 : 0 ≤ C₁' := by positivity
  have hK0 : 0 ≤ K := by positivity
  set f : ℝ := S x + 1
  have hf1 : 1 ≤ f := le_add_of_nonneg_left (hS0 x)
  have hfpos : 0 < f := zero_lt_one.trans_le hf1
  have hmain : -((25 * C₁' ^ 2 + 2 * C₁' + 3 * 10000 * K + 1) * (z + 1)) * f ≤
      lap (G c) S x - 5 / 8 * (P / f) :=
    kato_balance hν0 hν hC₁'0 hK0 hz0 hz hy hL hP
  have hp1 : f ^ ((3 / 8 : ℝ) - 1) = f ^ (3 / 8 : ℝ) / f := Real.rpow_sub_one hfpos.ne' _
  have hp2 : f ^ ((3 / 8 : ℝ) - 2) = f ^ (3 / 8 : ℝ) / f / f := by
    rw [show (3 / 8 : ℝ) - 2 = 3 / 8 - 1 - 1 by ring, Real.rpow_sub_one hfpos.ne',
      Real.rpow_sub_one hfpos.ne']
  rw [hp1, hp2]
  set Φ : ℝ := f ^ (3 / 8 : ℝ)
  have hΦ : 0 < Φ := Real.rpow_pos_of_pos hfpos _
  have hmul := mul_le_mul_of_nonneg_left hmain
    (by positivity : (0 : ℝ) ≤ 3 / 8 * (Φ / f))
  have e1 : 3 / 8 * (Φ / f) * (lap (G c) S x - 5 / 8 * (P / f)) =
      3 / 8 * (Φ / f) * lap (G c) S x + 3 / 8 * (3 / 8 - 1) * (Φ / f / f) * P := by ring
  rw [e1] at hmul
  refine le_trans ?_ hmul
  rw [show 3 / 8 * (Φ / f) * (-((25 * C₁' ^ 2 + 2 * C₁' + 3 * 10000 * K + 1) * (z + 1)) * f) =
    3 / 8 * (-((25 * C₁' ^ 2 + 2 * C₁' + 3 * 10000 * K + 1) * (z + 1)) * Φ) by field_simp]
  have hneg : 0 ≤ (25 * C₁' ^ 2 + 2 * C₁' + 3 * 10000 * K + 1) * (z + 1) * Φ := by positivity
  linarith

/-- **The tensors of higher order give subsolutions.**  Where the tensors of order at most `k`
are bounded by `M`, the function `(|D^(k+1) F|² + 1) ^ (5 / 8)` is a subsolution with a constant
potential. -/
theorem exists_lap_rpow_covNormSq_ge (hs : IsSystem β U G b a μ) (c : ι) {ν : ℝ}
    (hν : ν ≤ 1 / 1000) (hμ : 99 / 100 ≤ μ) (hG : ∀ x ∈ U, ∀ i l,
      |G c i l x - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν) (k : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ U, (∀ j ≤ k, covNormSq β (a c) j x ≤ M) →
      -C * (covNormSq β (a c) (k + 1) x + 1) ^ (5 / 8 : ℝ) ≤
        lap (G c) (fun y => (covNormSq β (a c) (k + 1) y + 1) ^ (5 / 8 : ℝ)) x := by
  have hU := hs.isOpen
  have ha := hs.smooth c
  obtain ⟨C₁, hC₁0, hC₁⟩ := hs.exists_lap_covNormSq_ge (k + 1) M
  refine ⟨C₁ ^ 2 + 2 * C₁, by positivity, fun x hx hM => ?_⟩
  set S : Space 4 → ℝ := covNormSq β (a c) (k + 1)
  set S₁ := covNormSq β (a c) (k + 1 + 1) x
  have hS0 : ∀ y, 0 ≤ S y := fun y => covNormSq_nonneg _ y
  have hS₁0 : 0 ≤ S₁ := covNormSq_nonneg _ x
  have hν0 : 0 ≤ ν := (abs_nonneg _).trans (hG x hx 0 0)
  have hSs : ContDiffOn ℝ ∞ S U := contDiffOn_covNormSq hU ha _
  have hpd : ∀ i, ∀ y ∈ U, pd i (fun z => S z + 1) y = pd i S y := fun i y hy => by
    rw [pd_add (differentiableAt_of_contDiffOn hU hSs hy) (differentiableAt_const _), pd_const,
      add_zero]
  have hlap1 : lap (G c) (fun y => S y + 1) x = lap (G c) S x := by
    simp only [lap]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [pd_congr hU (fun y hy => hpd i y hy) hx]
  rw [lap_rpow hU (hSs.add contDiffOn_const) (fun y _ => by linarith [hS0 y]) hx, hlap1]
  simp only [hpd _ x hx]
  set P : ℝ := ∑ i, ∑ l, G c i l x * (pd i S x * pd l S x)
  have hP : P ≤ (1 + 4 * ν) * (4 * S x * S₁) := by
    have h1 := (abs_le.1 (abs_sum_mul_sub_le (H := fun i l => G c i l x) (hG x hx)
      fun i => pd i S x)).2
    have hPe : P = ∑ i, ∑ l, G c i l x * pd i S x * pd l S x := by simp only [P, mul_assoc]
    norm_num at h1
    have h2 : ∑ i, pd i S x ^ 2 ≤ 4 * S x * S₁ := sum_pd_covNormSq_sq_le hU ha (k + 1) hx
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + 4 * ν)]
  have hL := hC₁ c x hx (fun j hj => hM j (Nat.lt_succ_iff.1 hj))
    (fun h => absurd h (Nat.succ_ne_zero k))
  set z : ℝ := √(S x)
  set y : ℝ := √S₁
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hz : z ^ 2 = S x := Real.sq_sqrt (hS0 x)
  have hy : y ^ 2 = S₁ := Real.sq_sqrt hS₁0
  set f : ℝ := S x + 1
  have hfpos : 0 < f := lt_add_of_le_of_pos (hS0 x) zero_lt_one
  have hP' : P / f ≤ (1 + 4 * ν) * (4 * S₁) := by
    rw [div_le_iff₀ hfpos]
    refine hP.trans ?_
    rw [show (1 + 4 * ν) * (4 * S₁) * f = (1 + 4 * ν) * (4 * f * S₁) by ring]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  have hmain : -(C₁ ^ 2 + 2 * C₁) * f ≤ lap (G c) S x - 3 / 8 * (P / f) := by
    have h1 : C₁ * (y * z) ≤ 1 / 4 * S₁ + C₁ ^ 2 * S x := by
      rw [← hy, ← hz]
      nlinarith [sq_nonneg (y / 2 - C₁ * z)]
    have h2 : C₁ * ((z + 1) * z) ≤ C₁ * (2 * f) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z - 1)]) hC₁0
    have h3 : (99 / 50 : ℝ) * S₁ ≤ 2 * μ * S₁ := mul_le_mul_of_nonneg_right (by linarith) hS₁0
    have h4 : 4 * ν * S₁ ≤ 1 / 250 * S₁ := mul_le_mul_of_nonneg_right (by linarith) hS₁0
    nlinarith [hL, hP', sq_nonneg C₁]
  have hp1 : f ^ ((5 / 8 : ℝ) - 1) = f ^ (5 / 8 : ℝ) / f := Real.rpow_sub_one hfpos.ne' _
  have hp2 : f ^ ((5 / 8 : ℝ) - 2) = f ^ (5 / 8 : ℝ) / f / f := by
    rw [show (5 / 8 : ℝ) - 2 = 5 / 8 - 1 - 1 by ring, Real.rpow_sub_one hfpos.ne',
      Real.rpow_sub_one hfpos.ne']
  rw [hp1, hp2]
  set Φ : ℝ := f ^ (5 / 8 : ℝ)
  have hΦ : 0 < Φ := Real.rpow_pos_of_pos hfpos _
  have hmul := mul_le_mul_of_nonneg_left hmain
    (by positivity : (0 : ℝ) ≤ 5 / 8 * (Φ / f))
  have e1 : 5 / 8 * (Φ / f) * (lap (G c) S x - 3 / 8 * (P / f)) =
      5 / 8 * (Φ / f) * lap (G c) S x + 5 / 8 * (5 / 8 - 1) * (Φ / f / f) * P := by ring
  rw [e1] at hmul
  refine le_trans ?_ hmul
  rw [show 5 / 8 * (Φ / f) * (-(C₁ ^ 2 + 2 * C₁) * f) =
    5 / 8 * (-(C₁ ^ 2 + 2 * C₁) * Φ) by field_simp]
  have hneg : 0 ≤ (C₁ ^ 2 + 2 * C₁) * Φ := by positivity
  linarith

end Gauge.RemovableSingularity
