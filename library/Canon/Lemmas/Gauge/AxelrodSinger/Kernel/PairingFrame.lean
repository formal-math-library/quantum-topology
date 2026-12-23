/-
The pairing of the two-forms of operators read in arbitrary frames.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Pairing

/-!
# The pairing in arbitrary frames and with vector coefficients

A kernel whose components are the two-forms of operators read in frames of the two tangent spaces
pairs with a form as the sum over the components of inner products of coefficients in these
frames.

## Main results

* `Gauge.kernelPairing_eq_sum_inner`;
* `FormCoeff.inner_vecProd_degreeCoeff`: the product of covectors evaluates forms;
* `FormCoeff.vecProd_apply_of_card_ne`: it lies in one degree;
* `FormCoeff.degreeCoeff_eq_formCoeff`.
-/

open Module
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FormCoeff

/-- The coefficients of a form of one degree are those of the family with only that degree. -/
theorem degreeCoeff_eq_formCoeff {k : ℕ} (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) :
    degreeCoeff a = formCoeff (Pi.single k a) := by
  ext S
  rw [degreeCoeff_apply]
  by_cases h : S.card = k
  · rw [dif_pos h, formCoeff_apply h, Pi.single_eq_same]
  · rw [dif_neg h, formCoeff_apply (k := S.card) rfl, Pi.single_eq_of_ne
      (M := fun q => EuclideanSpace ℝ (Fin 3) [⋀^Fin q]→L[ℝ] ℝ) h]
    rfl

/-- The product of covectors with one more factor. -/
theorem vecProd_succ {k : ℕ} (v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)) :
    vecProd v = vecWedge (v 0) (vecProd fun j => v j.succ) := by
  simp [vecProd, List.ofFn_succ]

/-- The product of `k` covectors has only coefficients of degree `k`. -/
theorem vecProd_apply_of_card_ne {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3))
    {S : Finset (Fin 3)} (h : S.card ≠ k) : vecProd v S = 0 := by
  induction k generalizing S with
  | zero =>
    rw [show vecProd v = oneCoeff by simp [vecProd]]
    simp [oneCoeff, Finset.card_ne_zero.1 h |>.ne_empty]
  | succ k ih =>
    rw [vecProd_succ, vecWedge_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [PiLp.smul_apply, wedge_apply]
    split_ifs with hi
    · rw [ih _ (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.2 ⟨i, hi⟩; omega),
        mul_zero, smul_zero]
    · rw [smul_zero]

/-- The coefficient of a product of covectors is a minor. -/
theorem vecProd_apply {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3)) {S : Finset (Fin 3)}
    (h : S.card = k) :
    vecProd v S = Matrix.det (Matrix.of fun i j => v i (S.orderEmbOfFin h j)) := by
  induction k generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 h
    simp [vecProd, oneCoeff]
  | succ k ih =>
    rw [vecProd_succ, vecWedge_apply, WithLp.ofLp_sum, Finset.sum_apply, Matrix.det_succ_row_zero]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
      rw [PiLp.smul_apply, wedge_apply, if_neg hi, smul_zero]]
    set e := S.orderEmbOfFin h with he
    refine Eq.trans (Finset.sum_congr (Finset.map_orderEmbOfFin_univ S h).symm fun _ _ => rfl) ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : e j ∈ S := Finset.orderEmbOfFin_mem S h j
    have hcard : (S.erase (e j)).card = k := by
      rw [Finset.card_erase_of_mem hj, h]
      omega
    have hemb : ((S.erase (e j)).orderEmbOfFin hcard : Fin k → Fin 3) = e ∘ j.succAbove :=
      (Finset.orderEmbOfFin_unique hcard
        (fun i => Finset.mem_erase.2 ⟨fun hne => Fin.succAbove_ne j i (e.injective hne),
          Finset.orderEmbOfFin_mem S h _⟩)
        (e.strictMono.comp (Fin.strictMono_succAbove j))).symm
    have hlt : S.filter (· < e j) = (Finset.univ.filter (· < j)).map e.toEmbedding := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S h, Finset.filter_map]
      refine congrArg (Finset.map e.toEmbedding) (Finset.filter_congr fun i _ => ?_)
      exact e.lt_iff_lt
    rw [PiLp.smul_apply, show (e.toEmbedding j : Fin 3) = e j from rfl, wedge_apply, if_pos hj,
      ih _ hcard, hemb, posSign_eq, hlt, Finset.card_map,
      show (Finset.univ.filter (· < j)).card = (j : ℕ) by
        rw [← Fin.card_Iio j]; exact congrArg Finset.card (by ext i; simp), smul_eq_mul]
    simp only [Matrix.of_apply]
    rw [← mul_assoc, mul_comm (v 0 (e j))]
    rfl

/-- **The product of covectors evaluates a form on the vectors.** -/
theorem inner_vecProd_degreeCoeff {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) : ⟪vecProd v, degreeCoeff a⟫ = a v := by
  conv_rhs => rw [Gauge.eq_sum_coordWedge a]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Gauge.coordWedge_apply, LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply,
    Real.inner_apply, degreeCoeff_apply, mul_dite, mul_zero]
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij' (fun S _ => ⟨S.1, (Finset.mem_filter.1 S.2).2⟩)
    (fun S _ => ⟨S.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, S.2⟩⟩) (by simp) (by simp) (by simp)
    (by simp) fun S _ => ?_
  rw [vecProd_apply v (Finset.mem_filter.1 S.2).2, mul_comm]
  congr 2

end FormCoeff

namespace Gauge

open FormCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {M : Type*} [TopologicalSpace M]
  {P : PrincipalBundle G M}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **The pairing in arbitrary frames and with vector coefficients is a sum of inner
products.** -/
theorem kernelPairing_eq_sum_inner {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (S₁ S₂ T₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hST : S₂.comp T₂ = ContinuousLinearMap.id ℝ _) (A : ι → Coeff 3 →L[ℝ] Coeff 3) {k : ℕ}
    (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (p q : P.E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (hA : ∀ i u, L p q u ξ (b i) = pairForm (A i) fun j => (S₁ (u j).1, S₂ (u j).2)) :
    kernelPairing L ψ p q ξ v (fun j => T₂ (EuclideanSpace.single j 1)) =
      ∑ i, ⟪A i (vecProd fun j => S₁ (v j)), degreeCoeff
        ((LinearMap.toContinuousLinearMap (b.coord i)).compContinuousAlternatingMap
          ((ψ q).compContinuousLinearMap T₂))⟫ := by
  set a : ι → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] ℝ := fun i =>
    (LinearMap.toContinuousLinearMap (b.coord i)).compContinuousAlternatingMap
      ((ψ q).compContinuousLinearMap T₂)
  -- the same pairing for scalar coefficients on the standard frame
  let L' : ι → P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := fun i _ _ =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (ContinuousLinearMap.mul ℝ ℝ)).compContinuousAlternatingMap (pairForm (A i))
  have hA' : ∀ i u, L' i p q u 1 1 = pairForm (A i) u := fun i u => by simp [L']
  calc kernelPairing L ψ p q ξ v (fun j => T₂ (EuclideanSpace.single j 1))
      = ∑ i, kernelPairing (L' i) (fun _ => scalarTimes (a i) (1 : ℝ)) p q 1 (fun j => S₁ (v j))
          (FormCoeff.stdBasis 3) := ?_
    _ = _ := Finset.sum_congr rfl fun i _ =>
        kernelPairing_eq_inner (A i) _ _ (a i) p q 1 1 (hA' i) rfl
  simp only [kernelPairing, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine congrArg _ (congrArg _ ?_)
  have hT : ∀ x, S₂ (T₂ x) = x := fun x => DFunLike.congr_fun hST x
  set u : Fin (2 + (k + 1)) → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun i =>
    Fin.append (fun j => (0, T₂ (EuclideanSpace.single j 1))) (fun j => (v j, 0))
      (Fin.cast (by omega) i) with hu
  set u' : Fin (2 + (k + 1)) → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun i =>
    Fin.append (fun j => (0, FormCoeff.stdBasis 3 j)) (fun j => (S₁ (v j), 0))
      (Fin.cast (by omega) i) with hu'
  have huu : ∀ i, (S₁ (u i).1, S₂ (u i).2) = u' i ∧ (u i).2 = T₂ (u' i).2 := fun i => by
    simp only [hu, hu']
    induction Fin.cast (by omega : 2 + (k + 1) = 3 + k) i using Fin.addCases with
    | left e => simp [Fin.append_left, hT, FormCoeff.stdBasis]
    | right e => simp [Fin.append_right]
  have hsum : (ψ q fun j => (u (σ (Fin.natAdd 2 j))).2) =
      ∑ i, a i (fun j => (u' (σ (Fin.natAdd 2 j))).2) • b i := by
    rw [show (fun j => (u (σ (Fin.natAdd 2 j))).2) = fun j => T₂ (u' (σ (Fin.natAdd 2 j))).2 from
      funext fun j => (huu _).2]
    exact (b.sum_repr _).symm
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, hA i, scalarTimes_apply]
  simp only [smul_eq_mul, mul_one]
  rw [show L' i p q ![u' (σ (Fin.castAdd (k + 1) 0)), u' (σ (Fin.castAdd (k + 1) 1))] 1 (a i
      fun j => (u' (σ (Fin.natAdd 2 j))).2) = pairForm (A i)
        ![u' (σ (Fin.castAdd (k + 1) 0)), u' (σ (Fin.castAdd (k + 1) 1))] *
          a i (fun j => (u' (σ (Fin.natAdd 2 j))).2) by simp [L'], mul_comm]
  refine congrArg (· * _) (congrArg (pairForm (A i)) (funext fun j => ?_))
  fin_cases j <;> exact (huu _).1

end Gauge

end
