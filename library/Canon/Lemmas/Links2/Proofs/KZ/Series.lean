import Canon.KZ.DrinfeldAssociator
import Canon.Lemmas.Checks.KZCoefficients.Formula
import Canon.Lemmas.KZAssociator.Rescale
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Regularisation
import Canon.Other.Proofs.FiniteType.Associator.Series

/-!
# The associator of the Knizhnik–Zamolodchikov equation

The theorems on the Kontsevich integral and on quantisation define the associator of Knizhnik and
Zamolodchikov by the formula of Le and Murakami, which gives its coefficients through multiple zeta
values, in the variables `a = 2 π i A` and `b = 2 π i B`. The official associator is the ratio of
the two normalised solutions of the reduced equation, in the variables `A` and `B`. The two series
agree after this change of variables.

## Main results

* `Published2.Links.KZ.kzSeries_eq`: the series are the same, in the algebra of power series over
  the free algebra in which both parts of the library write them.
* `Published2.Links.KZ.coeff_eq`: the formula of Le and Murakami gives the coefficients of the
  official associator.
* `Published2.Links.KZ.multipleZeta_eq`: multiple zeta values.
-/

open Canon.FiniteType (kzSeries)

noncomputable section

namespace Published2.Links.KZ

/-- The two definitions of multiple zeta values agree for every list of exponents: strictly
increasing tuples are order embeddings. -/
theorem multipleZeta_eq (a : List ℕ) : Canon.FiniteType.multipleZeta a = _root_.multipleZeta a := by
  let e : Canon.FiniteType.IncreasingTuple a.length ≃ (Fin a.length ↪o ℕ+) :=
    { toFun := fun k => OrderEmbedding.ofStrictMono k.1 k.2
      invFun := fun k => ⟨k, k.strictMono⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.tsum_eq fun n => ∏ i : Fin a.length, (((n i : ℕ) : ℝ) ^ a[i])⁻¹

open Checks.KZCoefficients Canon.FiniteType.KZ

/-- The exponents read off from a product of blocks. -/
theorem zetaArgs_blockWord {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) :
    zetaArgs (blockWord L) = blockIndex L := by
  have hB : ∀ (q : ℕ) (w : List (Fin 2)), zetaArgsAux 0 (List.replicate q 1 ++ w) =
      List.replicate q 1 ++ zetaArgsAux 0 w := fun q w => by
    induction q with
    | zero => rfl
    | succ q ih => simp [List.replicate_succ, zetaArgsAux, ih]
  have hA : ∀ (p k : ℕ) (w : List (Fin 2)), zetaArgsAux k (List.replicate p 0 ++ 1 :: w) =
      (k + p + 1) :: zetaArgsAux 0 w := fun p => by
    induction p with
    | zero => simp [zetaArgsAux]
    | succ p ih =>
      intro k w
      simp [List.replicate_succ, zetaArgsAux, ih, add_comm, add_left_comm]
  have key : zetaArgsAux 0 (blockWord L) =
      (L.map fun x => (x.1 + 1) :: List.replicate (x.2 - 1) 1).flatten := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hL x (List.mem_cons_self ..)).2.ne'
      rw [blockWord_cons, hk, List.replicate_succ, List.cons_append, hA, hB,
        ih fun y hy => hL y (List.mem_cons_of_mem x hy)]
      simp [hk]
  rw [zetaArgs, key, blockIndex, List.reverse_flatten, List.map_map]
  exact congrArg (fun l => (List.reverse l).flatten) (List.map_congr_left fun x _ => by simp)

/-- The official associator as a series in the sense of the theorems: both are sequences of
homogeneous elements of the free algebra on two letters. -/
def phiSeries : Canon.FreeSeries ℂ (Fin 2) :=
  ⟨_root_.KZ.drinfeldAssociator, _root_.KZ.drinfeldAssociator.2⟩

/-- The two ways to read off the coefficient of a word agree. -/
theorem coeff_phiSeries (v : List (Fin 2)) : Canon.FreeSeries.coeff v phiSeries =
    _root_.KZ.wordCoeff (FreeMonoid.ofList v) _root_.KZ.drinfeldAssociator := rfl

/-- The coefficient of the official associator at a word that begins with `A` and ends with `B`. -/
theorem coeff_phiSeries_of_isConvergent {v : List (Fin 2)} (hv : IsConvergent v) :
    Canon.FreeSeries.coeff v phiSeries =
      (-1) ^ v.count 1 * (Canon.FiniteType.multipleZeta (zetaArgs v) : ℂ) := by
  obtain ⟨L, hL, rfl⟩ : ∃ L : List (ℕ × ℕ), (∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) ∧ blockWord L = v := by
    rcases v with _ | ⟨x, v⟩
    · exact ⟨[], by simp, rfl⟩
    · have hcases : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
      refine exists_blockWord_eq ?_ ?_
      · exact congrArg some ((hcases x).resolve_right fun hx => hv.1 (by rw [hx]; rfl))
      · have h1 := List.getLast?_eq_some_getLast (List.cons_ne_nil x v)
        rw [h1]
        exact congrArg some ((hcases _).resolve_left fun hx => hv.2 (by rw [h1, hx]))
  rw [coeff_phiSeries, zetaArgs_blockWord hL, multipleZeta_eq, count_blockWord]
  exact (congrArg (_root_.KZ.wordCoeff _) KZAssociator.phi_eq_kzPhi).trans
    (repr_kzPhi_blockWord hL)

/-- The official associator is group-like in the sense of the theorems. -/
theorem isGroupLike_phiSeries : Canon.FreeSeries.IsGroupLike phiSeries := by
  have h : Associator.IsGroupLike _root_.KZ.phi := by
    rw [KZAssociator.phi_eq_kzPhi]
    exact KZAssociator.isGroupLike_kzPhi_letter 0 1
  exact ⟨h.1, h.2⟩

/-- The coefficient that the formula of Le and Murakami gives to a word in `A` and `B` is the
coefficient of this word in the official associator. -/
theorem coeff_eq (v : List (Fin 2)) : coeff v =
    _root_.KZ.wordCoeff (FreeMonoid.ofList v) _root_.KZ.drinfeldAssociator := by
  refine Eq.symm ((coeff_eq_sum_regularised isGroupLike_phiSeries (fun i => ?_) v).trans ?_)
  · have h : GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 _root_.KZ.phi = 0 := by
      rw [KZAssociator.phi_eq_kzPhi, KZAssociator.component_one_kzPhi]
    rw [coeff_phiSeries]
    simp [_root_.KZ.wordCoeff, show _root_.KZ.drinfeldAssociator = _root_.KZ.phi from rfl, h]
  · refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [coeff_phiSeries_of_isConvergent hu]
    · rfl

/-- Multiplying the variables by a scalar multiplies a word by a power of it. -/
theorem scaleVars_wordProd (c : ℂ) (w : List (Fin 2)) :
    Associator.scaleVars c (Fin 2) (Canon.FreeSeries.wordProd w) =
      c ^ w.length • Canon.FreeSeries.wordProd w := by
  have h : ∀ i : Fin 2, Associator.scaleVars c (Fin 2) (FreeAlgebra.ι ℂ i) =
      c • FreeAlgebra.ι ℂ i := fun i => FreeAlgebra.lift_ι_apply _ _
  induction w with
  | nil => simp [Canon.FreeSeries.wordProd]
  | cons i w ih =>
    simp only [Canon.FreeSeries.wordProd, List.map_cons, List.prod_cons, map_mul, h,
      List.length_cons] at ih ⊢
    rw [ih, smul_mul_smul_comm, pow_succ']

/-- **The series of the theorems is the official associator** `Φ(a / 2πi, b / 2πi)`: the power
series over the free algebra on two letters by which the two parts of the library record them are equal once
the letters of the official one are divided by `2πi`. -/
theorem kzSeries_eq : (kzSeries : PowerSeries (FreeAlgebra ℂ (Fin 2))) =
    Associator.rescale (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (Fin 2) _root_.KZ.drinfeldAssociator := by
  refine PowerSeries.ext fun n => ?_
  have h1 := Canon.FreeSeries.component_eq_sum n kzSeries
  have h2 := Canon.FreeSeries.component_eq_sum n phiSeries
  refine h1.trans (Eq.trans ?_ (congrArg (Associator.scaleVars
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (Fin 2)) h2).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [kzSeries, Canon.FreeSeries.coeff_ofCoeff, coeff_eq, map_smul, scaleVars_wordProd, smul_smul,
    coeff_phiSeries, List.length_ofFn, inv_pow, div_eq_mul_inv]

end Published2.Links.KZ
