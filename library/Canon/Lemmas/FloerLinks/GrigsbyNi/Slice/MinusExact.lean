/-
Exactness of the part outside the axis in one total Alexander grading.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerCount.LevelExact
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.MinusAxis

/-!
# Where the part outside the axis is exact

A matrix over a field that keeps `A` and lowers `M - A` by one is exact on the states of grading
`A = a` exactly if all its homology of Alexander grading `a` vanishes.  So the part outside the
axis is exact in a total Alexander grading exactly outside its interval.

## Main results

* `Grid.isExactOn_level_iff`: exactness and the graded homology.
* `Grid.BraidGrid.exists_axisOuter_exact`: exactness outside one interval.
-/

open Finset Function Matrix Module SubquotientHomology FloerLinks.Detection

namespace Grid

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ]

/-- **Exact in one Alexander grading** means no homology in that grading. -/
theorem isExactOn_level_iff (D : Matrix σ σ K) (M A : σ → ℤ)
    (hdeg : ∀ x y, D x y ≠ 0 → M y - A y = M x - A x - 1 ∧ A y = A x) (a : ℤ) :
    IsExactOn D {x | A x = a} ↔ ∀ h : ℤ, finrank K (homologyIn D.vecMulLinear
      (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) (h, a))
      (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) (h + 1, a))) = 0 := by
  classical
  let deg : σ → ℤ × ℤ := fun x => (M x - A x, A x)
  let pr : ℤ × ℤ → (σ → K) → σ → K := fun q v x => if deg x = q then v x else 0
  have hmem : ∀ q v, pr q v ∈ CochainComplex.coordinatePiece (k := K) deg q := fun q v x hx =>
    by_contra fun h => hx (if_neg h)
  -- taking a graded part commutes with the matrix
  have hpr : ∀ q v y, (pr (q.1 + 1, q.2) v ᵥ* D) y = pr q (v ᵥ* D) y := fun q v y => by
    show ∑ x, pr (q.1 + 1, q.2) v x * D x y = if deg y = q then ∑ x, v x * D x y else 0
    simp only [pr, ite_mul, zero_mul]
    split_ifs with hy
    · refine sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rfl
      · by_contra h
        have := hdeg x y (right_ne_zero_of_mul (Ne.symm h))
        simp only [deg, Prod.ext_iff] at hx hy
        omega
    · refine sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · by_contra h
        have := hdeg x y (right_ne_zero_of_mul h)
        simp only [deg, Prod.ext_iff] at hx hy
        omega
      · rfl
  constructor
  · intro hex h
    refine Module.finrank_zero_iff.2 (Submodule.Quotient.subsingleton_iff.2
      (eq_top_iff.2 fun ⟨z, hz⟩ _ => ?_))
    obtain ⟨hz0, hzp⟩ := mem_cyclesIn.1 hz
    obtain ⟨u, -, huz⟩ := hex z (fun x hx => by
      have h := hzp x hx
      simp only [Prod.ext_iff] at h
      exact h.2) fun y _ => congrFun hz0 y
    refine mem_boundariesIn.2 ⟨pr (h + 1, a) u, hmem _ _, funext fun y => ?_⟩
    show (pr (h + 1, a) u ᵥ* D) y = z y
    rw [hpr (h, a) u y]
    show (if deg y = (h, a) then _ else 0) = z y
    split_ifs with hy
    · simp only [deg, Prod.ext_iff] at hy
      exact huz y hy.2
    · by_contra hne
      exact hy (hzp y (Ne.symm hne))
  · intro hfin z hz hcyc
    have hfull : z ᵥ* D = 0 := funext fun y => by
      by_cases hy : A y = a
      · exact hcyc y hy
      · exact vecMul_eq_zero_of_forall fun x hx => by_contra fun hD =>
          hy ((hdeg x y hD).2.trans (hz hx))
    have hb : ∀ h, ∃ u ∈ CochainComplex.coordinatePiece (k := K) deg (h + 1, a),
        u ᵥ* D = pr (h, a) z := fun h => by
      have hcy : pr (h, a) z ∈ cyclesIn D.vecMulLinear
          (CochainComplex.coordinatePiece (k := K) deg (h, a)) := by
        refine mem_cyclesIn.2 ⟨funext fun y => ?_, hmem _ _⟩
        show (pr (h, a) z ᵥ* D) y = 0
        have := hpr (h - 1, a) z y
        simp only [sub_add_cancel] at this
        rw [this, hfull]
        show (if deg y = (h - 1, a) then (0 : K) else 0) = 0
        exact ite_self _
      have := Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 (hfin h))
      exact mem_boundariesIn.1 (this.ge (Submodule.mem_top (x := ⟨_, hcy⟩)))
    choose u hu huz using hb
    refine ⟨∑ h ∈ univ.image (fun x => M x - A x), u h, fun x hx => ?_, fun y hy => ?_⟩
    · rw [Function.mem_support, Finset.sum_apply] at hx
      obtain ⟨h, -, hne⟩ := exists_ne_zero_of_sum_ne_zero hx
      exact (Prod.ext_iff.1 (hu h x hne)).2
    · rw [Matrix.sum_vecMul, Finset.sum_apply]
      simp only [huz, pr, deg, Prod.ext_iff]
      rw [sum_eq_single (M y - A y) (fun h _ hne => if_neg fun e => hne e.1.symm)
        (fun hn => absurd (mem_image_of_mem _ (mem_univ y)) hn)]
      exact if_pos ⟨rfl, hy⟩

namespace BraidGrid

open MvPolynomial

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hnm : n ≤ m) (hn : 0 < n)
  (r : Fin w.length → Bool) (e : Bool) (x₀ : Equiv.Perm (Fin (n + 1)))

include hn

/-- With the marks forbidden the part outside keeps `A` and lowers `M - A` by one. -/
theorem grading_axisOuter (T : SignAssignment (size w - n + 1))
    {v v' : Equiv.Perm (Fin (size w - n + 1))}
    (h : weightedMatrix T (forbidWeight (axisOuterCells w hnm hn r) (1 : _ × _ → ℚ)) v v' ≠ 0) :
    (axisDiagram w hnm r e).maslov ((axisSplit w hnm).lift x₀ v') -
        (axisDiagram w hnm r e).totalAlexander ((axisSplit w hnm).lift x₀ v') =
      (axisDiagram w hnm r e).maslov ((axisSplit w hnm).lift x₀ v) -
        (axisDiagram w hnm r e).totalAlexander ((axisSplit w hnm).lift x₀ v) - 1 ∧
    (axisDiagram w hnm r e).totalAlexander ((axisSplit w hnm).lift x₀ v') =
      (axisDiagram w hnm r e).totalAlexander ((axisSplit w hnm).lift x₀ v) := by
  set S := axisSplit w hnm
  obtain ⟨h1, h2⟩ := (axisDiagram w hnm r e).isShift_fused (ν := axisCutVar w hnm) (K := ℚ)
    S.col' S.row' (S.base_left x₀) (fixedBlocksVanish_axis w hnm hn r e x₀) T
  rw [← constantCoeff_comp_minusWeight_axis w hnm hn r e, ← weightedMatrix_map,
    Matrix.map_apply] at h
  have e1 := h1 v v' 0 h
  have e2 := h2 v v' 0 h
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, sum_const_zero, sub_zero,
    ← S.lift_eq'] at e1 e2
  omega

/-- **Exact outside one interval.**  Under the hypotheses of `exists_axisOuter_interval` the part
outside the axis is exact in the total Alexander grading `a` exactly if `a` is off the interval
from `s₀ - (size w - n)` to `s₀`. -/
theorem exists_axisOuter_exact
    (hcut : ∀ i, ∃ k : Fin m, (k : ℕ) < n ∧
      (diagram w r).comp i = (diagram w r).comp (colIdx w (.left k)))
    (T : SignAssignment (size w - n + 1))
    (D : Matrix (Equiv.Perm (Fin (size w - n + 1))) (Equiv.Perm (Fin (size w - n + 1)))
      (MvPolynomial (CutVar w n) ℚ))
    (hDD : D * D = 0)
    (hD : D.map constantCoeff =
      weightedMatrix T (forbidWeight (axisOuterCells w hnm hn r) (1 : _ × _ → ℚ)))
    [Module.Finite ℚ (↥(LinearMap.ker (D.vecMulLinear.restrictScalars ℚ)) ⧸
      (LinearMap.range (D.vecMulLinear.restrictScalars ℚ)).comap
        (LinearMap.ker (D.vecMulLinear.restrictScalars ℚ)).subtype)]
    (hone : finrank ℚ (↥(LinearMap.ker (D.vecMulLinear.restrictScalars ℚ)) ⧸
      (LinearMap.range (D.vecMulLinear.restrictScalars ℚ)).comap
        (LinearMap.ker (D.vecMulLinear.restrictScalars ℚ)).subtype) ≤ 1)
    (hne : ∑ v, (((axisDiagram w hnm r e).maslov
        ((axisSplit w hnm).lift x₀ v)).negOnePow : ℤ) •
      (LaurentPolynomial.T ((axisDiagram w hnm r e).totalAlexander
        ((axisSplit w hnm).lift x₀ v)) : LaurentPolynomial ℤ) ≠ 0) :
    ∃ s₀ : ℤ,
      (∀ a, IsExactOn (weightedMatrix T
          (forbidWeight (axisOuterCells w hnm hn r) (1 : _ × _ → ℚ)))
          {v | (axisDiagram w hnm r e).totalAlexander ((axisSplit w hnm).lift x₀ v) = a} ↔
        a < s₀ - (size w - n : ℕ) ∨ s₀ < a) ∧
      ∃ u : ℤˣ, ∑ v, (((axisDiagram w hnm r e).maslov
          ((axisSplit w hnm).lift x₀ v)).negOnePow : ℤ) •
        (LaurentPolynomial.T ((axisDiagram w hnm r e).totalAlexander
          ((axisSplit w hnm).lift x₀ v)) : LaurentPolynomial ℤ) =
        (u : ℤ) • (LaurentPolynomial.T s₀ * (1 - LaurentPolynomial.T (-1)) ^ (size w - n)) := by
  obtain ⟨h₀, s₀, hfin, hchi⟩ :=
    exists_axisOuter_interval w hnm hn r e x₀ hcut T D hDD hD hone hne
  refine ⟨s₀, fun a => ?_, _, hchi⟩
  rw [isExactOn_level_iff _ (fun v => (axisDiagram w hnm r e).maslov ((axisSplit w hnm).lift x₀ v))
    _ (fun v v' => grading_axisOuter w hnm hn r e x₀ T) a]
  constructor
  · intro h
    by_contra hc
    have h' := hfin (h₀, a)
    rw [h h₀, if_pos ⟨rfl, by simp only; omega⟩] at h'
    exact (Nat.choose_pos (by simp only; omega)).ne h'
  · intro hc h
    rw [hfin (h, a)]
    split_ifs with hcase
    · exact Nat.choose_eq_zero_of_lt (by simp only at hcase ⊢; omega)
    · rfl

end BraidGrid

end Grid
