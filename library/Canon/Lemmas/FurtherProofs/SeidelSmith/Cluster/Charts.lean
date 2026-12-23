import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Models
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed

/-!
# Coordinates near a double locus

The points of the slice near those with the double root `e` are given by a point of the smaller
slice and a `2 × 2` matrix.

## Main definitions

* `FurtherProofs.SeidelSmith.linearChart`, `FurtherProofs.SeidelSmith.cubicChart`

## Main results

* `FurtherProofs.SeidelSmith.contDiff_linearChart`
* `FurtherProofs.SeidelSmith.contDiff_cubicChart`
-/

open Matrix Polynomial SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ}

/-- The polynomial of a point of the slice in the variable `x + e / n`. -/
def shifted (e : ℂ) (Q : Slice n) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  (blockPolynomial Q).map (taylor (e / n))

/-- The point of the slice with the polynomial `P`, less the multiple of `(x - e) ^ n` that makes
the trace vanish. -/
def slicePoint (n : ℕ) (e : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ[X]) : Slice (n + 1) :=
  ⟨WithLp.toLp 2 fun p => (if p.2.1 = p.2.2 then (P.trace.coeff n / 2) *
      ((X - C e) ^ n).coeff (n - p.1) else 0) - (P p.2.1 p.2.2).coeff (n - p.1), fun i hi => by
    have h : ((X - C e) ^ n).coeff n = 1 := by
      have h := (monic_X_sub_C e).pow n
      rwa [Monic, leadingCoeff, natDegree_pow, natDegree_X_sub_C, mul_one] at h
    simp only [hi, Matrix.trace_fin_two, coeff_add, if_true, tsub_zero, h]
    ring⟩

/-- The double eigenvalue of a point of the double locus, when the sum of all eigenvalues is zero
and the others have the given differences to it. -/
def place (c : Fin (2 * n) → ℂ) : ℂ := -(∑ k, c k) / (2 * n + 2)

/-- The inverse of the derivative of `∏ (x - c k)` at `c k₀`. -/
def rootWeight (c : Fin (2 * n) → ℂ) (k₀ : Fin (2 * n)) : ℂ :=
  (∏ k ∈ Finset.univ.erase k₀, (c k₀ - c k))⁻¹

/-- Coordinates near the double locus with two moving roots. -/
def linearChart (e d κ t : ℂ) (z : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : Slice (n + 1) :=
  slicePoint n e (linearModel e (d + e) κ t (shifted e z.1) z.2)

/-- Coordinates near the double locus with three moving roots. -/
def cubicChart (e d κ : ℂ) (z : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : Slice (n + 1) :=
  slicePoint n e (cubicModel e (d + e) κ (shifted e z.1) z.2)

section Smooth

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- The coefficients of a family of polynomials are smooth, and their degrees are bounded. -/
structure IsSmoothFamily (p : A → ℂ[X]) : Prop where
  exists_natDegree_le : ∃ N, ∀ x, (p x).natDegree ≤ N
  contDiff : ∀ k, ContDiff ℂ ω fun x => (p x).coeff k

namespace IsSmoothFamily

variable {p q : A → ℂ[X]}

theorem add (hp : IsSmoothFamily p) (hq : IsSmoothFamily q) :
    IsSmoothFamily fun x => p x + q x := by
  obtain ⟨N, hN⟩ := hp.exists_natDegree_le
  obtain ⟨M, hM⟩ := hq.exists_natDegree_le
  refine ⟨⟨max N M, fun x => (natDegree_add_le _ _).trans (max_le_max (hN x) (hM x))⟩, fun k => ?_⟩
  simp only [coeff_add]
  exact (hp.contDiff k).add (hq.contDiff k)

theorem neg (hp : IsSmoothFamily p) : IsSmoothFamily fun x => -p x := by
  obtain ⟨N, hN⟩ := hp.exists_natDegree_le
  refine ⟨⟨N, fun x => (natDegree_neg (p x)).trans_le (hN x)⟩, fun k => ?_⟩
  simp only [coeff_neg]
  exact (hp.contDiff k).neg

theorem sub (hp : IsSmoothFamily p) (hq : IsSmoothFamily q) :
    IsSmoothFamily fun x => p x - q x := by
  simp only [sub_eq_add_neg]
  exact hp.add hq.neg

theorem mul (hp : IsSmoothFamily p) (hq : IsSmoothFamily q) :
    IsSmoothFamily fun x => p x * q x := by
  obtain ⟨N, hN⟩ := hp.exists_natDegree_le
  obtain ⟨M, hM⟩ := hq.exists_natDegree_le
  refine ⟨⟨N + M, fun x => natDegree_mul_le.trans (add_le_add (hN x) (hM x))⟩, fun k => ?_⟩
  simp only [coeff_mul]
  exact ContDiff.sum fun i _ => (hp.contDiff _).mul (hq.contDiff _)

theorem const {f : A → ℂ} (hf : ContDiff ℂ ω f) : IsSmoothFamily fun x => C (f x) := by
  refine ⟨⟨0, fun x => (natDegree_C _).le⟩, fun k => ?_⟩
  simp only [coeff_C]
  split_ifs
  · exact hf
  · exact contDiff_const

theorem of_const (p : ℂ[X]) : IsSmoothFamily fun _ : A => p :=
  ⟨⟨p.natDegree, fun _ => le_rfl⟩, fun _ => contDiff_const⟩

theorem pow (hp : IsSmoothFamily p) (k : ℕ) : IsSmoothFamily fun x => p x ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact .of_const 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hp

theorem eval (hp : IsSmoothFamily p) {f : A → ℂ} (hf : ContDiff ℂ ω f) :
    ContDiff ℂ ω fun x => (p x).eval (f x) := by
  obtain ⟨N, hN⟩ := hp.exists_natDegree_le
  have h : ∀ x, (p x).eval (f x) = ∑ i ∈ Finset.range (N + 1), (p x).coeff i * f x ^ i := fun x =>
    eval_eq_sum_range' (Nat.lt_succ_of_le (hN x)) _
  simp only [h]
  exact ContDiff.sum fun i _ => (hp.contDiff i).mul (hf.pow i)

theorem derivative (hp : IsSmoothFamily p) : IsSmoothFamily fun x => derivative (p x) := by
  obtain ⟨N, hN⟩ := hp.exists_natDegree_le
  refine ⟨⟨N, fun x => (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hN x))⟩,
    fun k => ?_⟩
  simp only [coeff_derivative]
  exact (hp.contDiff _).mul contDiff_const

theorem taylor (hp : IsSmoothFamily p) {f : A → ℂ} (hf : ContDiff ℂ ω f) :
    IsSmoothFamily fun x => taylor (f x) (p x) := by
  obtain ⟨N, hN⟩ := hp.exists_natDegree_le
  refine ⟨⟨N, fun x => (natDegree_taylor _ _).trans_le (hN x)⟩, fun k => ?_⟩
  have h : ∀ x, (Polynomial.taylor (f x) (p x)).coeff k =
      ∑ i ∈ Finset.range (N + 1), (p x).coeff i * (f x ^ (i - k) * (i.choose k : ℂ)) := fun x => by
    conv_lhs => rw [(p x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hN x))]
    rw [map_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylor_mul, taylor_C, taylor_X_pow, coeff_C_mul, coeff_X_add_C_pow]
  simp only [h]
  exact ContDiff.sum fun i _ => (hp.contDiff i).mul ((hf.pow _).mul contDiff_const)

theorem divByMonic (hp : IsSmoothFamily p) {f : A → ℂ} (hf : ContDiff ℂ ω f) :
    IsSmoothFamily fun x => p x /ₘ (X - C (f x)) := by
  obtain ⟨N, hN⟩ := hp.exists_natDegree_le
  have hd : ∀ x, (p x /ₘ (X - C (f x))).natDegree ≤ N := fun x => by
    rw [natDegree_divByMonic _ (monic_X_sub_C _)]
    exact (Nat.sub_le _ _).trans (hN x)
  refine ⟨⟨N, hd⟩, fun k => ?_⟩
  induction k using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨N, fun k hk => ?_⟩
    have h : ∀ x, (p x /ₘ (X - C (f x))).coeff k = 0 := fun x =>
      coeff_eq_zero_of_natDegree_lt ((hd x).trans_lt hk)
    simp only [h]
    exact contDiff_const
  | step k ih =>
    have h : ∀ x, (p x /ₘ (X - C (f x))).coeff k =
        (p x).coeff (k + 1) + f x * (p x /ₘ (X - C (f x))).coeff (k + 1) := fun x =>
      coeff_divByMonic_X_sub_C_rec _ _ _
    simp only [h]
    exact (hp.contDiff _).add (hf.mul (ih _ k.lt_succ_self))

end IsSmoothFamily

variable {F G : A → Matrix (Fin 2) (Fin 2) ℂ[X]}

theorem isSmoothFamily_mul (hF : ∀ a b, IsSmoothFamily fun x => F x a b)
    (hG : ∀ a b, IsSmoothFamily fun x => G x a b) (a b : Fin 2) :
    IsSmoothFamily fun x => (F x * G x) a b := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hF a 0).mul (hG 0 b)).add ((hF a 1).mul (hG 1 b))

variable {e d κ t : A → ℂ} {Q : A → Matrix (Fin 2) (Fin 2) ℂ[X]} {N : A → Matrix (Fin 2) (Fin 2) ℂ}
  (he : ContDiff ℂ ω e) (hd : ContDiff ℂ ω d) (hκ : ContDiff ℂ ω κ) (ht : ContDiff ℂ ω t)
  (hQ : ∀ a b, IsSmoothFamily fun x => Q x a b) (hN : ∀ a b, ContDiff ℂ ω fun x => N x a b)

include hd hκ hQ

theorem contDiff_kernelProjection (a b : Fin 2) :
    ContDiff ℂ ω fun x => kernelProjection (κ x) (d x) (Q x) a b := by
  have h : ∀ i j, ContDiff ℂ ω fun x => (value (d x) (Q x)).adjugate i j := fun i j => by
    have h1 : ∀ i j, ContDiff ℂ ω fun x => value (d x) (Q x) i j := fun i j => (hQ i j).eval hd
    simp only [Matrix.adjugate_fin_two]
    match i, j with
    | 0, 0 => exact h1 1 1
    | 0, 1 => exact (h1 0 1).neg
    | 1, 0 => exact (h1 1 0).neg
    | 1, 1 => exact h1 0 0
  simp only [kernelProjection, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact hκ.mul (ContDiff.sum fun i _ => (h a i).mul ((hQ i b).derivative.eval hd))

theorem isSmoothFamily_reduced (a b : Fin 2) :
    IsSmoothFamily fun x => reduced (κ x) (d x) (Q x) a b :=
  isSmoothFamily_mul (fun i j => (hQ i j).divByMonic hd)
    (fun i j => .const (contDiff_kernelProjection hd hκ hQ i j)) a b

/-- The entries of the other projection. -/
theorem contDiff_one_sub_kernelProjection (a b : Fin 2) :
    ContDiff ℂ ω fun x => (1 - kernelProjection (κ x) (d x) (Q x)) a b :=
  contDiff_const.sub (contDiff_kernelProjection hd hκ hQ a b)

include he hN

theorem isSmoothFamily_cubicModel (a b : Fin 2) :
    IsSmoothFamily fun x => cubicModel (e x) (d x) (κ x) (Q x) (N x) a b := by
  have h := contDiff_one_sub_kernelProjection hd hκ hQ
  have h1 := isSmoothFamily_reduced hd hκ hQ
  have h2 : ContDiff ℂ ω fun x => ((1 - kernelProjection (κ x) (d x) (Q x)) * N x).trace := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply]
    exact (ContDiff.sum fun i _ => (h 0 i).mul (hN i 0)).add
      (ContDiff.sum fun i _ => (h 1 i).mul (hN i 1))
  exact ((((IsSmoothFamily.of_const X).sub (.const he)).mul (hQ a b)).add
    (isSmoothFamily_mul (fun i j => (isSmoothFamily_mul hQ (fun i j => .const (h i j)) i j).add
      (h1 i j)) (fun i j => .const (hN i j)) a b)).sub
    ((((IsSmoothFamily.of_const X).sub (.const hd)).mul (.const h2)).mul (h1 a b))

include ht

theorem isSmoothFamily_linearModel (a b : Fin 2) :
    IsSmoothFamily fun x => linearModel (e x) (d x) (κ x) (t x) (Q x) (N x) a b := by
  have h := contDiff_one_sub_kernelProjection hd hκ hQ
  have h2 : ∀ i j, ContDiff ℂ ω fun x =>
      (t x • (N x * (1 - kernelProjection (κ x) (d x) (Q x)))) i j := fun i j => by
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact ht.mul (ContDiff.sum fun k _ => (hN i k).mul (h k j))
  exact isSmoothFamily_mul (fun i j => (hQ i j).add
    (isSmoothFamily_mul (isSmoothFamily_reduced hd hκ hQ) (fun i j => .const (h2 i j)) i j))
      (fun i j => ((((IsSmoothFamily.of_const X).sub (.const he)).mul (.of_const _)).sub
        (.const (hN i j)))) a b

end Smooth

section Points

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {e : A → ℂ} {Q : A → Slice n}

/-- The coefficients of the polynomials of the slice. -/
theorem isSmoothFamily_blockPolynomial (hQ : ContDiff ℂ ω Q) (a b : Fin 2) :
    IsSmoothFamily fun x => blockPolynomial (Q x) a b := by
  refine ⟨⟨n, fun x => natDegree_blockPolynomial_le _ a b⟩, fun k => ?_⟩
  let f : Slice n →ₗ[ℂ] ℂ := lcoeff ℂ k ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail
  exact contDiff_const.sub ((LinearMap.toContinuousLinearMap f).contDiff.comp hQ)

theorem isSmoothFamily_shifted (he : ContDiff ℂ ω e) (hQ : ContDiff ℂ ω Q) (a b : Fin 2) :
    IsSmoothFamily fun x => shifted (e x) (Q x) a b :=
  (isSmoothFamily_blockPolynomial hQ a b).taylor (he.div_const _)

end Points

/-- The points of a smooth family of polynomials. -/
theorem contDiff_slicePoint {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {e : A → ℂ}
    {P : A → Matrix (Fin 2) (Fin 2) ℂ[X]} (he : ContDiff ℂ ω e)
    (hP : ∀ a b, IsSmoothFamily fun x => P x a b) :
    ContDiff ℂ ω fun x => slicePoint n (e x) (P x) := by
  obtain ⟨π, hπ⟩ := (sliceDirection (n + 1)).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  rw [show (fun x => slicePoint n (e x) (P x)) =
    fun x => π.toContinuousLinearMap (slicePoint n (e x) (P x)).1 from
      funext fun x => (LinearMap.congr_fun hπ _).symm]
  refine π.toContinuousLinearMap.contDiff.comp (contDiff_euclidean.2 fun p => ?_)
  have h1 : IsSmoothFamily fun x => (X - C (e x)) ^ n :=
    ((IsSmoothFamily.of_const X).sub (.const he)).pow n
  change ContDiff ℂ ω fun x => (if p.2.1 = p.2.2 then ((P x).trace.coeff n / 2) *
      ((X - C (e x)) ^ n).coeff (n - p.1) else 0) - (P x p.2.1 p.2.2).coeff (n - p.1)
  refine ContDiff.sub ?_ ((hP _ _).contDiff _)
  split_ifs
  · refine ContDiff.mul (ContDiff.div_const ?_ _) (h1.contDiff _)
    simp only [Matrix.trace_fin_two, coeff_add]
    exact ((hP 0 0).contDiff n).add ((hP 1 1).contDiff n)
  · exact contDiff_const

/-- The entries of a matrix are smooth. -/
theorem contDiff_entry (a b : Fin 2) :
    ContDiff ℂ ω fun m : Matrix (Fin 2) (Fin 2) ℂ => m a b :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)).contDiff

/-- The linear chart is polynomial. -/
theorem contDiff_linearChart : ContDiff ℂ ω
    fun p : (ℂ × ℂ × ℂ × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      linearChart p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
  have he : ContDiff ℂ ω fun p : (ℂ × ℂ × ℂ × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) => p.1.1 :=
    contDiff_fst.comp contDiff_fst
  exact contDiff_slicePoint he (isSmoothFamily_linearModel he
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).add he)
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
    (isSmoothFamily_shifted he (contDiff_fst.comp contDiff_snd))
    fun a b => (contDiff_entry a b).comp (contDiff_snd.comp contDiff_snd))

/-- The cubic chart is polynomial. -/
theorem contDiff_cubicChart : ContDiff ℂ ω
    fun p : (ℂ × ℂ × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      cubicChart p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have he : ContDiff ℂ ω fun p : (ℂ × ℂ × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) => p.1.1 :=
    contDiff_fst.comp contDiff_fst
  exact contDiff_slicePoint he (isSmoothFamily_cubicModel he
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).add he)
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    (isSmoothFamily_shifted he (contDiff_fst.comp contDiff_snd))
    fun a b => (contDiff_entry a b).comp (contDiff_snd.comp contDiff_snd))

end FurtherProofs.SeidelSmith
