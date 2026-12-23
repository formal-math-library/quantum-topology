import Canon.Lemmas.LanglandsSatake.Fibre.FamilyFrame
import Canon.Lemmas.LanglandsSatake.Graph.LoopGraph

/-!
# Frames at the origin are graphs of loops

A matrix of polynomials `B` with `B' B = t ^ (2 N)` is `t ^ N` times an invertible matrix `A` of
Laurent series, and the relation of the frame `B` between the windows of `t ^ (2 a)` and
`t ^ (2 (a + N))` is the graph of `A` between the windows of radius `a` and `a + N`.

## Main definitions

* `LanglandsSatake.scaledFrame`: the matrix `t ^ (-N) B`.

## Main results

* `LanglandsSatake.scaledFrame_mul`: its inverse.
* `LanglandsSatake.frameGraph_pow_X`: the relation of the frame is the graph.
-/

noncomputable section

open Polynomial Matrix LaurentSeries

namespace LanglandsSatake

variable {k : Type*} [Field k] {n : ℕ}

/-- The series of a polynomial times `t ^ m`. -/
def scaledSeries (m : ℤ) : k[X] →ₗ[k] LaurentSeries k where
  toFun q := HahnSeries.single m (1 : k) * HahnSeries.ofPowerSeries ℤ k (q : PowerSeries k)
  map_add' p q := by rw [Polynomial.coe_add, map_add, mul_add]
  map_smul' c q := by
    rw [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C, map_mul,
      HahnSeries.ofPowerSeries_C, mul_left_comm, HahnSeries.C_mul_eq_smul]

theorem scaledSeries_apply (m : ℤ) (q : k[X]) :
    scaledSeries m q = HahnSeries.single m (1 : k) * HahnSeries.ofPowerSeries ℤ k (q : PowerSeries k) :=
  rfl

theorem scaledSeries_coeff (m : ℤ) (q : k[X]) (e : ℤ) :
    (scaledSeries m q).coeff e = if m ≤ e then q.coeff (e - m).toNat else 0 := by
  rw [scaledSeries_apply, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  by_cases h : m ≤ e
  · rw [if_pos h, if_neg (by omega), Polynomial.coeff_coe]
    congr 1
    omega
  · rw [if_neg h, if_pos (by omega)]

/-- The series of a polynomial times `t ^ m` has no terms below `m`. -/
theorem scaledSeries_mem_degreeGE (m : ℤ) (q : k[X]) : scaledSeries m q ∈ degreeGE m :=
  fun e he => by rw [scaledSeries_coeff, if_neg (by omega)]

theorem scaledSeries_mul (m m' : ℤ) (p q : k[X]) :
    scaledSeries (m + m') (p * q) = scaledSeries m p * scaledSeries m' q := by
  rw [scaledSeries_apply, scaledSeries_apply, scaledSeries_apply, Polynomial.coe_mul, map_mul,
    mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul]

theorem scaledSeries_X_pow (m : ℤ) (i : ℕ) :
    scaledSeries m ((X : k[X]) ^ i) = HahnSeries.single (m + i) 1 := by
  refine HahnSeries.ext (funext fun e => ?_)
  rw [scaledSeries_coeff, coeff_X_pow]
  by_cases h : e = m + i
  · rw [h, HahnSeries.coeff_single_same, if_pos (by omega), if_pos (by omega)]
  · rw [HahnSeries.coeff_single_of_ne h]
    split_ifs <;> first | omega | rfl

/-- The matrix `t ^ (-N) B` of a matrix of polynomials. -/
def scaledFrame (N : ℕ) (B : Matrix (Fin n) (Fin n) k[X]) :
    Matrix (Fin n) (Fin n) (LaurentSeries k) :=
  B.map (scaledSeries (-(N : ℤ)))

theorem scaledFrame_mem_degreeGE (N : ℕ) (B : Matrix (Fin n) (Fin n) k[X]) (i j : Fin n) :
    scaledFrame N B i j ∈ degreeGE (-N : ℤ) :=
  scaledSeries_mem_degreeGE _ _

/-- `B' B = t ^ (2 N)` gives inverse matrices. -/
theorem scaledFrame_mul {N : ℕ} {B B' : Matrix (Fin n) (Fin n) k[X]}
    (h : B' * B = (X ^ (2 * N) : k[X]) • 1) : scaledFrame N B' * scaledFrame N B = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, scaledFrame, Matrix.map_apply, ← scaledSeries_mul, ← map_sum]
  rw [← Matrix.mul_apply, h]
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, scaledSeries_X_pow]
    rw [show -(N : ℤ) + -(N : ℤ) + ((2 * N : ℕ) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
  · simp [Matrix.one_apply_ne hij]

/-- A class modulo a power of `t` is a truncation. -/
theorem windowRemainder_pow_X (b : ℕ) (v : Fin n → k[X]) :
    windowRemainder (X ^ (2 * b)) n (2 * b) v =
      truncate b (fun c => scaledSeries (-(b : ℤ)) (v c)) := by
  funext p
  change (v p.1 %ₘ X ^ (2 * b)).coeff p.2 = (scaledSeries _ (v p.1)).coeff _
  rw [scaledSeries_coeff, if_pos (by omega), show ((p.2 : ℤ) - b - -(b : ℤ)).toNat = p.2 by omega]
  conv_rhs => rw [← modByMonic_add_div (v p.1) (X ^ (2 * b))]
  rw [coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- **The relation of a frame at the origin is the graph of its matrix.** -/
theorem frameGraph_pow_X {a N : ℕ} {B B' : Matrix (Fin n) (Fin n) k[X]}
    (h : B' * B = (X ^ (2 * N) : k[X]) • 1) :
    frameGraph (X ^ (2 * a)) (X ^ (2 * N)) (2 * a) (2 * (a + N)) B =
      loopGraph a (a + N) (scaledFrame N B') := by
  have hA' := scaledFrame_mul h
  have hA : scaledFrame N B * scaledFrame N B' = 1 := mul_eq_one_comm.1 hA'
  have hG : (X : k[X]) ^ (2 * N) * X ^ (2 * a) = X ^ (2 * (a + N)) := by
    rw [← pow_add]; congr 1; omega
  have key : ∀ (P : Fin n → k[X]), Sum.elim (windowRemainder (X ^ (2 * a)) n (2 * a) P)
      (windowRemainder (X ^ (2 * N) * X ^ (2 * a)) n (2 * (a + N)) (B *ᵥ P)) =
      truncatePair a (a + N) (scaledFrame N B) fun c => scaledSeries (-(a : ℤ)) (P c) := fun P => by
    rw [truncatePair_apply, windowRemainder_pow_X, hG, windowRemainder_pow_X]
    congr 1
    refine congrArg (truncate (a + N)) (funext fun c => ?_)
    simp only [Matrix.mulVec, dotProduct, scaledFrame, Matrix.map_apply, map_sum,
      ← scaledSeries_mul]
    rw [show -(((a + N : ℕ)) : ℤ) = -(N : ℤ) + -(a : ℤ) by omega]
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨P, h1, h2⟩ := mem_frameGraph_iff.1 hx
    rw [← Sum.elim_comp_inl_inr x, ← h1, ← h2, key]
    exact truncatePair_mem_loopGraph (M := N) rfl hA' (scaledFrame_mem_degreeGE N B)
      (scaledFrame_mem_degreeGE N B') fun c => scaledSeries_mem_degreeGE _ _
  · rw [← span_graphColumn_eq (M := N) rfl hA hA' (scaledFrame_mem_degreeGE N B)
      (scaledFrame_mem_degreeGE N B')]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨c, i⟩, rfl⟩
    have e : graphColumn a (a + N) (scaledFrame N B) (c, i) =
        truncatePair a (a + N) (scaledFrame N B)
          (fun e => scaledSeries (-(a : ℤ)) ((Pi.single c (X ^ i) : Fin n → k[X]) e)) := by
      rw [graphColumn]
      congr 1
      funext e
      rcases eq_or_ne e c with rfl | hec
      · rw [Pi.single_eq_same, Pi.single_eq_same, scaledSeries_X_pow, neg_add_eq_sub]
      · rw [Pi.single_eq_of_ne hec, Pi.single_eq_of_ne hec, map_zero]
    rw [e, ← key, SetLike.mem_coe, mem_frameGraph_iff]
    exact ⟨Pi.single c (X ^ i), (Sum.elim_comp_inl _ _).symm, (Sum.elim_comp_inr _ _).symm⟩

end LanglandsSatake

end
