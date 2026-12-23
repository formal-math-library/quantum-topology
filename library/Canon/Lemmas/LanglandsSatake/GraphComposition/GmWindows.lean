/-
The windows of the loop `t` in the multiplicative group.
-/
import Canon.LanglandsStatement.Satake.SchubertVariety
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts

/-!
# Windows in the multiplicative group

In the standard realisation of the multiplicative group the loop `t` has level one, and its
lattice differs from the standard one in the window of that level.

## Main results

* `LanglandsSatake.GmWindows.loopPoint_loop_ne`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.GmWindows

variable (k : Type) [Field k]

/-- The antipode inverts a power of the coordinate. -/
theorem antipode_T (n : ℤ) :
    HopfAlgebra.antipode k (LaurentPolynomial.T n : LaurentPolynomial k) =
      LaurentPolynomial.T (-n) := by
  simp [LaurentPolynomial.T, AddMonoidAlgebra.antipode_single,
    -LaurentPolynomial.single_eq_C_mul_T]

/-- The multiplicative group in its standard representation. -/
@[reducible]
def realisation : MatrixRealisation k (LaurentPolynomial k) where
  count := 1
  size _ := 1
  coeff _ _ _ := LaurentPolynomial.T 1
  isComatrix _ := by
    constructor <;> intro i j
    · rw [Fin.sum_univ_one]
      simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]
    · simp [LaurentPolynomial.T, Subsingleton.elim i j, -LaurentPolynomial.single_eq_C_mul_T]
  generates := by
    refine eq_top_iff.2 fun f _ => ?_
    set S := Algebra.adjoin k (⋃ _ : Fin 1, ⋃ _ : Fin 1, ⋃ _ : Fin 1,
      ({LaurentPolynomial.T 1, HopfAlgebra.antipode k
        (LaurentPolynomial.T 1 : LaurentPolynomial k)} : Set (LaurentPolynomial k)))
    have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial k) ∈ S :=
      Algebra.subset_adjoin (by simp [Set.mem_iUnion])
    have h2 : (LaurentPolynomial.T (-1) : LaurentPolynomial k) ∈ S :=
      Algebra.subset_adjoin (by simp [Set.mem_iUnion])
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact S.add_mem (hp trivial) (hq trivial)
    | C_mul_T n a =>
      refine S.mul_mem (S.algebraMap_mem a) ?_
      rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
      · simpa using S.pow_mem h1 m
      · simpa using S.pow_mem h2 m

/-- The loop `t`. -/
def loop : LoopGroup k (LaurentPolynomial k) k :=
  AffineGrassmannian.tPow k (LaurentPolynomial k) (BialgHom.id k _)

/-- Its coordinates are the powers of `t`. -/
theorem loop_T (n : ℤ) :
    (loop k).val.ofConv (LaurentPolynomial.T n) = HahnSeries.single n (1 : k) := by
  simp [loop, AffineGrassmannian.tPow, HopfAlgebra.Points.ofAlgHom, HopfAlgebra.universalPoint,
    HopfAlgebra.pointsMap, LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
    -LaurentPolynomial.single_eq_C_mul_T]
  rw [Algebra.smul_def]
  simp

/-- `t` has level one. -/
theorem isBounded_loop : (realisation k).IsBounded 1 (loop k) := by
  intro j a b n hn
  constructor
  · change ((loop k).val.ofConv (LaurentPolynomial.T 1)).coeff n = 0
    rw [loop_T, HahnSeries.coeff_single_of_ne (by omega)]
  · change ((loop k).val.ofConv (HopfAlgebra.antipode k (LaurentPolynomial.T 1))).coeff n = 0
    rw [antipode_T, loop_T, HahnSeries.coeff_single_of_ne (by omega)]

/-- The trivial loop has every level. -/
theorem isBounded_unit (N : ℕ) :
    (realisation k).IsBounded N (1 : LoopGroup k (LaurentPolynomial k) k) := by
  intro j a b n hn
  constructor
  · change ((1 : LoopGroup k (LaurentPolynomial k) k).val.ofConv
      (LaurentPolynomial.T 1)).coeff n = 0
    simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T, HahnSeries.coeff_one,
      show n ≠ 0 by omega]
  · change ((1 : LoopGroup k (LaurentPolynomial k) k).val.ofConv
      (HopfAlgebra.antipode k (LaurentPolynomial.T 1))).coeff n = 0
    rw [antipode_T]
    simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T, HahnSeries.coeff_one,
      show n ≠ 0 by omega]

/-- At level one the lattices of `t` and of `1` are different points. -/
theorem loopPoint_loop_ne :
    (realisation k).loopPoint 1 (loop k) ≠
      (realisation k).loopPoint 1 (1 : LoopGroup k (LaurentPolynomial k) k) := by
  intro h
  have h' : (realisation k).loopClosedPoint 1 (loop k) =
      (realisation k).loopClosedPoint 1 (1 : LoopGroup k (LaurentPolynomial k) k) :=
    congrArg (fun f => f.left.base (IsLocalRing.closedPoint k)) h
  have e := ((realisation k).loopClosedPoint_eq_iff_window_eq.1 h') (0 : Fin 1)
  have e0 : (realisation k).window 1 (loop k) (0 : Fin 1) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨⟨b, i⟩, rfl⟩
    funext p
    change ((loop k).val.ofConv (LaurentPolynomial.T 1)).coeff _ = 0
    rw [loop_T, HahnSeries.coeff_single_of_ne]
    have := p.down.2.2
    omega
  rw [e0] at e
  have hmem : (fun p : (realisation k).Slots (0 : Fin 1) 1 =>
      ((realisation k).matrix (1 : LoopGroup k (LaurentPolynomial k) k) (0 : Fin 1) p.down.1
        (0 : Fin 1)).coeff ((p.down.2.1 : ℤ) - 1 - (0 : ℕ))) ∈
      (realisation k).window 1 (1 : LoopGroup k (LaurentPolynomial k) k) (0 : Fin 1) :=
    Submodule.subset_span ⟨((0 : Fin 1), 0), rfl⟩
  rw [← e, Submodule.mem_bot] at hmem
  have := congr_fun hmem ⟨((0 : Fin 1), (1 : Fin 2))⟩
  rw [show (realisation k).matrix (1 : LoopGroup k (LaurentPolynomial k) k) (0 : Fin 1) = 1 from
    HopfAlgebra.map_comatrix_convOne ((realisation k).isComatrix _)] at this
  simp at this

end LanglandsSatake.GmWindows

end
