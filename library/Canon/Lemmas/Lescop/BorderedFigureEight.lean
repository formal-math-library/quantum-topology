/-
Figure-eight linkings of a bordered matrix and of the matrix after surgery.
-/
import Canon.Lemmas.Lescop.FigureEight
import Canon.Lemmas.Lescop.BorderedDet
import Mathlib.Algebra.DualNumber

/-!
# Figure-eight linkings under a blow-down

For variables `y` of square zero the figure-eight linkings of the matrix bordered by `ε` and `l`
and of `e - ε l lᵀ` sum, with weights `y^J`, to expressions in one diagonal `c`, in the solution
`w = l + e (y w)` and in `G = ∑ l y w`: for the bordered matrix the sets with the new index are
found with a second variable of square zero there, in dual numbers.

## Main results

* `Lescop.exists_figureEight_sums`
-/

noncomputable section

namespace Lescop

open Finset TrivSqZeroExt

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
/-- For symmetric `e`, `lᵀ Y H = wᵀ - lᵀ`. -/
theorem sum_mul_solution {e : Matrix ι ι ℤ} (he : e.IsSymm) (l : ι → ℤ) {Y w : ι → R}
    (hw : ∀ i, w i = (l i : R) + ∑ m, (e i m : R) * Y m * w m) {H : Matrix ι ι R}
    (hH : ∀ i j, H i j = (e i j : R) + ∑ m, (e i m : R) * Y m * H m j) (j : ι) :
    ∑ m, (l m : R) * Y m * H m j = w j - (l j : R) := by
  have hsymm : ∀ i j, (e i j : R) = (e j i : R) := fun i j => by rw [he.apply i j]
  have h1 : ∀ m, (l m : R) * Y m * H m j =
      w m * Y m * H m j - ∑ p, (e m p : R) * Y p * w p * (Y m * H m j) := fun m => by
    rw [← Finset.sum_mul]
    linear_combination (-(Y m * H m j)) * hw m
  have h2 : ∑ m, ∑ p, (e m p : R) * Y p * w p * (Y m * H m j) =
      ∑ p, Y p * w p * ∑ m, (e p m : R) * Y m * H m j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [hsymm m p]; ring
  rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_sub_distrib, h2, ← Finset.sum_sub_distrib]
  rw [show w j - (l j : R) = ∑ m, (e j m : R) * Y m * w m by rw [hw j]; ring]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hsymm j m]
  linear_combination w m * Y m * hH m j

/-- The entries of the solution for the bordered matrix, in dual numbers. -/
def borderedSolution (H : Matrix ι ι R) (w : ι → R) (g : R) :
    Matrix (Option ι) (Option ι) (DualNumber R)
  | none, none => inl g + inr (g * g)
  | none, some j => inl (w j) + inr (g * w j)
  | some i, none => inl (w i) + inr (w i * g)
  | some i, some j => inl (H i j) + inr (w i * w j)

/-- The variables of the bordered matrix: the infinitesimal at the new index. -/
def borderedVar (Y : ι → R) : Option ι → DualNumber R :=
  fun o => o.elim DualNumber.eps fun i => inl (Y i)

theorem sum_prod_mul_figureEightOn_bordered {e : Matrix ι ι ℤ} (l : ι → ℤ) (ε : ℤ)
    {Y w : ι → R} (hY : ∀ i, Y i * Y i = 0)
    (hw : ∀ i, w i = (l i : R) + ∑ m, (e i m : R) * Y m * w m) {H : Matrix ι ι R}
    (hH : ∀ i j, H i j = (e i j : R) + ∑ m, (e i m : R) * Y m * H m j)
    (hlH : ∀ j, ∑ m, (l m : R) * Y m * H m j = w j - (l j : R)) :
    (∑ J : Finset ι, (∏ i ∈ J, Y i) *
        (figureEightOn (consMatrix e l ε) (J.map Function.Embedding.some) : R) =
          ∑ i, Y i * H i i ^ 2 + ∑ i, Y i) ∧
      (∑ J : Finset ι, (∏ i ∈ J, Y i) *
        (figureEightOn (consMatrix e l ε) J.insertNone : R) =
          ((ε : R) + ∑ m, (l m : R) * Y m * w m) ^ 2 + 1 + 2 * ∑ i, Y i * H i i * w i ^ 2) := by
  set G := ∑ m, (l m : R) * Y m * w m with hG
  have hZ2 : ∀ o, borderedVar Y o * borderedVar Y o = 0 := by
    rintro (_ | i)
    · exact DualNumber.eps_mul_eps
    · exact (inl_mul_inl R (Y i) (Y i)).trans (by rw [hY, inl_zero])
  have hwY : ∀ (i : ι) (c : R), ∑ m, (e i m : R) * Y m * (w m * c) = (w i - (l i : R)) * c :=
    fun i c => by
      rw [hw i, add_sub_cancel_left, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
  have hlY : ∀ c : R, ∑ m, (l m : R) * Y m * (w m * c) = G * c := fun c => by
    rw [hG, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hwY1 : ∀ i : ι, ∑ m, (e i m : R) * Y m * w m = w i - (l i : R) := fun i => by
    rw [hw i, add_sub_cancel_left]
  have hsol : ∀ a b, borderedSolution H w ((ε : R) + G) a b =
      (consMatrix e l ε a b : DualNumber R) + ∑ m, (consMatrix e l ε a m : DualNumber R) *
        borderedVar Y m * borderedSolution H w ((ε : R) + G) m b := by
    intro a b
    rcases a with _ | i <;> rcases b with _ | j <;> refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp only [borderedSolution, borderedVar, Fintype.sum_option, consMatrix, Option.elim_none,
        Option.elim_some, fst_add, snd_add, fst_sum, snd_sum, fst_mul, DualNumber.snd_mul,
        fst_inl, snd_inl, fst_inr, snd_inr, fst_intCast, snd_intCast, DualNumber.fst_eps,
        DualNumber.snd_eps, mul_zero, zero_mul, add_zero, zero_add, mul_one, hlY, hwY, hwY1,
        hlH, ← hG]
    all_goals first
      | ring
      | linear_combination hH i j
  have hmain := sum_prod_mul_figureEightOn (consMatrix e l ε) (borderedVar Y) hZ2
    (borderedSolution H w ((ε : R) + G)) hsol
  rw [sum_finset_option, Fintype.sum_option, Fintype.sum_option (f := borderedVar Y)] at hmain
  have hsome : ∀ J : Finset ι, (∏ o ∈ J.map Function.Embedding.some, borderedVar Y o) =
      inl (∏ i ∈ J, Y i) := fun J => by
    rw [Finset.prod_map]
    exact (map_prod (inlHom R R) Y J).symm
  have hins : ∀ J : Finset ι, (∏ o ∈ J.insertNone, borderedVar Y o) =
      DualNumber.eps * inl (∏ i ∈ J, Y i) := fun J => by
    rw [Finset.prod_insertNone]
    exact congrArg (DualNumber.eps * ·) (map_prod (inlHom R R) Y J).symm
  simp only [hsome, hins] at hmain
  constructor
  · simpa [borderedSolution, borderedVar, fst_sum, pow_two] using congrArg fst hmain
  · have h := congrArg snd hmain
    simp only [borderedSolution, borderedVar, Option.elim_none, Option.elim_some, snd_add,
      snd_sum, DualNumber.snd_mul, fst_mul, fst_add, fst_inl, snd_inl, fst_inr, snd_inr,
      fst_intCast, snd_intCast, DualNumber.fst_eps, DualNumber.snd_eps, pow_two, mul_zero,
      zero_mul, add_zero, zero_add, one_mul, Finset.sum_const_zero] at h
    rw [h, Finset.mul_sum]
    have hs : ∀ i, Y i * (H i i * (w i * w i) + w i * w i * H i i) =
        2 * (Y i * H i i * (w i * w i)) := fun i => by ring
    simp only [hs, pow_two]
    ring

/-- The three sums of figure-eight linkings. -/
theorem exists_figureEight_sums {e : Matrix ι ι ℤ} (he : e.IsSymm) (l : ι → ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {Y w : ι → R} (hY : ∀ i, Y i * Y i = 0)
    (hw : ∀ i, w i = (l i : R) + ∑ m, (e i m : R) * Y m * w m) {ui : R}
    (hui : (1 + (ε : R) * ∑ m, (l m : R) * Y m * w m) * ui = 1) :
    ∃ c : ι → R,
      (∑ J : Finset ι, (∏ i ∈ J, Y i) *
        (figureEightOn (consMatrix e l ε) (J.map Function.Embedding.some) : R) =
          ∑ i, Y i * c i ^ 2 + ∑ i, Y i) ∧
      (∑ J : Finset ι, (∏ i ∈ J, Y i) *
        (figureEightOn (consMatrix e l ε) J.insertNone : R) =
          ((ε : R) + ∑ m, (l m : R) * Y m * w m) ^ 2 + 1 + 2 * ∑ i, Y i * c i * w i ^ 2) ∧
      ∑ J : Finset ι, (∏ i ∈ J, Y i) * (figureEightOn (blowDownMatrix e l ε) J : R) =
        ∑ i, Y i * (c i - (ε : R) * ui * w i * w i) ^ 2 + ∑ i, Y i := by
  obtain ⟨H, hH⟩ := exists_resolvent hY (e.map (Int.cast : ℤ → R))
  simp only [Matrix.map_apply] at hH
  have hlH := sum_mul_solution he l hw hH
  obtain ⟨h1, h2⟩ := sum_prod_mul_figureEightOn_bordered l ε hY hw hH hlH
  refine ⟨fun i => H i i, h1, h2, sum_prod_mul_figureEightOn _ Y hY
    (fun i j => H i j - (ε : R) * ui * w i * w j) fun i j => ?_⟩
  have hεsq : (ε : R) * (ε : R) = 1 := by rcases hε with rfl | rfl <;> simp
  have hwY : ∑ m, (e i m : R) * Y m * w m = w i - (l i : R) := by
    rw [hw i, add_sub_cancel_left]
  have hsum : ∑ m, (blowDownMatrix e l ε i m : R) * Y m * (H m j - (ε : R) * ui * w m * w j) =
      ∑ m, (e i m : R) * Y m * H m j - (ε : R) * (l i : R) * ∑ m, (l m : R) * Y m * H m j -
      (ε : R) * ui * w j * ∑ m, (e i m : R) * Y m * w m +
      (ε : R) * (ε : R) * ui * w j * (l i : R) * ∑ m, (l m : R) * Y m * w m := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [blowDownMatrix, Int.cast_sub, Int.cast_mul]
    ring
  rw [hsum, hlH, hwY]
  simp only [blowDownMatrix, Int.cast_sub, Int.cast_mul]
  linear_combination hH i j - (ε : R) * (l i : R) * w j * hui

end Lescop
