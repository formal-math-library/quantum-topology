/-
The geometric action on the K-theory of the Hilbert schemes is the polynomial representation.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.GeometricOperator
import Canon.Lemmas.FurtherTheory.EllipticHall.SmallFixedPoints
import Canon.Lemmas.FurtherNotions.HilbertAction.Characters
import Canon.Lemmas.FurtherNotions.HilbertAction.Correspondence
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagAction
import Canon.Lemmas.FurtherNotions.HilbertAction.Relations

/-!
# The fixed points and the modified Macdonald functions

By the Pieri rule the polynomial representation of the elliptic Hall algebra is the geometric action
on the localised K-theory of the Hilbert schemes of the plane, and every isomorphism of the two
takes the classes of the fixed points to the modified Macdonald functions.

## Main results

* `FurtherNotions.HilbertAction.repr_correspondence`: the operators of the vectors `(1, m)`.
* `FurtherNotions.HilbertAction.exists_intertwiner`: the isomorphism of the two actions.
* `FurtherNotions.HilbertAction.existsUnique_isGeometricAction`: there is one geometric action.
* `FurtherNotions.HilbertAction.isGeometricAction_iff_forall_slopeGenerator`: the geometric action is
  that of the operators of all slopes.
* `FurtherNotions.HilbertAction.isModifiedMacdonald_of_isomorphism`: the classes of the fixed points.
* `FurtherNotions.HilbertAction.existsUnique_isomorphism`: the isomorphism is unique.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open EllipticHall EllipticHall.HallAlgebra FurtherTheory Supplements MvPolynomial
  SkeinStructure SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

omit [CharZero K] in
/-- The coefficients of the operator of `P_(0,k)` and those of `u_(0,k)`. -/
theorem apply_slopeGenerator_vertical (A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K))
    {k : ℤ} {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hxk : (x : ℤ × ℤ) = (0, k)) (ν μ : YoungDiagram) :
    A (slopeGenerator q t x hx) (Finsupp.single ν 1) μ =
        matrixCoefficient q t ((x : ℤ × ℤ).1, (x : ℤ × ℤ).2 - (x : ℤ × ℤ).1) ν μ ↔
      A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ =
        Finsupp.single ν (Int.sign k * ∑ b ∈ ν.cells, (q ^ b.2 * t ^ b.1) ^ k) μ := by
  have hk : (Int.sign k : K) * Int.sign k = 1 := by
    have h0 : k ≠ 0 := fun e => x.2 (by rw [hxk, e]; rfl)
    rw [← Int.cast_mul, ← Int.sign_mul, Int.sign_eq_one_of_pos (mul_self_pos.2 h0), Int.cast_one]
  have e1 : A (slopeGenerator q t x hx) (Finsupp.single ν 1) μ =
      Int.sign k * A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ +
        Finsupp.single ν ((q * t) ^ k / ((q ^ k - 1) * (t ^ k - 1))) μ := by
    simp [slopeGenerator, hxk, map_add, AlgHom.commutes, Module.algebraMap_end_apply]
  have e2 : matrixCoefficient q t ((x : ℤ × ℤ).1, (x : ℤ × ℤ).2 - (x : ℤ × ℤ).1) ν μ =
      Int.sign k * Finsupp.single ν (Int.sign k * ∑ b ∈ ν.cells, (q ^ b.2 * t ^ b.1) ^ k) μ +
        Finsupp.single ν ((q * t) ^ k / ((q ^ k - 1) * (t ^ k - 1))) μ := by
    classical
    rw [matrixCoefficient, hxk, if_pos rfl, sub_zero, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h, ← mul_assoc, hk, one_mul, verticalCoefficient, add_comm]
      rfl
    · rw [mul_zero, add_zero]
  rw [e1, e2, add_left_inj, mul_right_inj' (left_ne_zero_of_mul_eq_one hk)]

/-- The coefficients of the operator of `P_(N,M)` and those of `u_(N,M)`, for `N > 0`. -/
theorem apply_slopeGenerator (hqt : AlgebraicIndependent ℚ ![q, t])
    (A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)) {N : ℕ} (hN : 0 < N) {M : ℤ}
    {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hxN : (x : ℤ × ℤ) = (↑N, M)) (ν μ : YoungDiagram) :
    A (slopeGenerator q t x hx) (Finsupp.single ν 1) μ =
        matrixCoefficient q t ((x : ℤ × ℤ).1, (x : ℤ × ℤ).2 - (x : ℤ × ℤ).1) ν μ ↔
      A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ =
        (-t) ^ N / ((q - 1) * (1 - t)) * flagCoefficient q t N (M - N) ν μ := by
  have e1 : A (slopeGenerator q t x hx) (Finsupp.single ν 1) μ =
      (q - 1) * (1 - t) / (-t) ^ (N : ℤ) *
        A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ := by
    simp [slopeGenerator, hxN, hN.ne']
  have e2 : matrixCoefficient q t ((x : ℤ × ℤ).1, (x : ℤ × ℤ).2 - (x : ℤ × ℤ).1) ν μ =
      flagCoefficient q t N (M - N) ν μ := by
    simp [matrixCoefficient, hxN, hN.ne']
  rw [e1, e2, slope_mul_eq_iff hqt, zpow_natCast]

variable {b : Module.Basis YoungDiagram K (HilbertKTheory q t)}
  {A A' : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}

omit [CharZero K] in
/-- The coefficients of the products with the classes of the tautological bundle. -/
theorem isTautologicalProduct_conj_iff (hb : ⇑b = fixedPointClass q t) {k : ℤ} (hk : k ≠ 0)
    (T : Module.End K (YoungDiagram →₀ K)) :
    IsTautologicalProduct q t k (k.sign • b.repr.symm.conj T) ↔ ∀ μ, T (Finsupp.single μ 1) =
      Finsupp.single μ (Int.sign k * ∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ k) := by
  have hk' : k.sign * k.sign = 1 := by
    rw [← Int.sign_mul, Int.sign_eq_one_of_pos (mul_self_pos.2 hk)]
  refine isTautologicalProduct_iff.trans (forall_congr' fun μ => ?_)
  rw [← hb, ← b.repr.injective.eq_iff]
  simp only [LinearMap.smul_apply, LinearEquiv.conj_apply_apply, map_zsmul, map_smul, b.repr_self,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, Finsupp.smul_single_one]
  rw [← zsmul_eq_mul, ← Finsupp.smul_single]
  exact ⟨fun h => by rw [← h, smul_smul, hk', one_smul],
    fun h => by rw [h, smul_smul, hk', one_smul]⟩

/-- The vertical generators are the power sums of the tautological bundle. -/
theorem IsGeometricAction.tautological (h : IsGeometricAction q t A) (k : ℤ) (x : Index)
    (hx : 0 ≤ (x : ℤ × ℤ).1) (hxk : (x : ℤ × ℤ) = (0, k)) (μ : YoungDiagram) :
    A (nonnegativeU q⁻¹ t x hx) (Finsupp.single μ 1) =
      Finsupp.single μ (Int.sign k * ∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ k) := by
  obtain ⟨b, hb, hu⟩ := h.exists_basis
  have e := (hu x hx).1 (congrArg Prod.fst hxk)
  rw [hxk] at e
  exact (isTautologicalProduct_conj_iff hb (fun h0 => x.2 (hxk.trans (congrArg _ h0))) _).1 e μ

/-- The new box of a cover. -/
theorem exists_sdiff_eq {ν μ : YoungDiagram} (h : ν ⋖ μ) : ∃ b, μ.cells \ ν.cells = {b} := by
  obtain ⟨i, hi, e, -⟩ := exists_row_of_covBy h
  exact ⟨(i, ν.rowLen i), by rw [e, Finset.insert_sdiff_cancel hi]⟩

/-- The matrix coefficients of the correspondence of the nested Hilbert scheme. -/
theorem isNestedCorrespondence_conj_iff (hqt : AlgebraicIndependent ℚ ![q, t])
    (hb : ⇑b = fixedPointClass q t) (T : Module.End K (YoungDiagram →₀ K)) (m : ℤ) :
    IsNestedCorrespondence q t (-m) (q • b.repr.symm.conj T) ↔
      ∀ ν μ, (ν ⋖ μ → T (Finsupp.single ν 1) μ =
        q⁻¹ * (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
          (tangentClass q t ν / nestedTangentClass q t ν μ)) ∧
      (¬ ν ⋖ μ → T (Finsupp.single ν 1) μ = 0) := by
  have h : (q • b.repr.symm.conj T) ∘ₗ b.repr.symm.toLinearMap =
        b.repr.symm.toLinearMap ∘ₗ HilbertKTheory.nestedOperator q t m ↔
      ∀ ν μ, q * T (Finsupp.single ν 1) μ =
        HilbertKTheory.nestedOperator q t m (Finsupp.single ν 1) μ := by
    rw [show (q • b.repr.symm.conj T) ∘ₗ b.repr.symm.toLinearMap =
      b.repr.symm.toLinearMap ∘ₗ (q • T) from LinearMap.ext fun v => by simp [LinearEquiv.conj_apply],
      LinearMap.cancel_left b.repr.symm.injective]
    exact ⟨fun h ν μ => by rw [← h]; rfl, fun h =>
      Finsupp.lhom_ext' fun ν => LinearMap.ext_ring (Finsupp.ext fun μ => h ν μ)⟩
  rw [isNestedCorrespondence_iff hqt, neg_neg, ← hb, ← b.coe_repr_symm]
  refine h.trans (forall₂_congr fun ν μ => ?_)
  rw [← eq_inv_mul_iff_mul_eq₀ (show q ≠ 0 from hqt.ne_zero 0)]
  obtain ⟨h, h'⟩ := HilbertKTheory.nestedOperator_apply (q := q) (t := t) m ν μ
  by_cases hc : ν ⋖ μ
  · obtain ⟨b, hb⟩ := exists_sdiff_eq hc
    rw [h hc, hb, Finset.sum_singleton, Finset.prod_singleton]
    simp [hc, mul_assoc]
  · simp [h' hc, hc]

/-- The generators `u_(1,m)` are the correspondence of the nested Hilbert scheme. -/
theorem IsGeometricAction.correspondence (h : IsGeometricAction q t A)
    (m : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) (hxm : (x : ℤ × ℤ) = (1, m))
    (ν μ : YoungDiagram) :
    (ν ⋖ μ → A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ =
      q⁻¹ * (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
        (tangentClass q t ν / nestedTangentClass q t ν μ)) ∧
    (¬ ν ⋖ μ → A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ = 0) := by
  obtain ⟨b, hb, hu⟩ := h.exists_basis
  have e := (hu x hx).2 (congrArg Prod.fst hxm)
  rw [hxm] at e
  exact (isNestedCorrespondence_conj_iff h.independent hb _ m).1 e ν μ

/-- The generators `u_(N,M)` with `N > 0` are multiples of the operators of the flags of ideals. -/
theorem IsGeometricAction.apply_nonnegativeU (h : IsGeometricAction q t A) {N : ℕ} (hN : 0 < N) (M : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) (hxN : (x : ℤ × ℤ) = (↑N, M))
    (ν μ : YoungDiagram) : A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ =
      (-t) ^ N / ((q - 1) * (1 - t)) * flagCoefficient q t N (M - N) ν μ :=
  HilbertAction.apply_nonnegativeU h.independent h.correspondence hN M x hx hxN ν μ

/-- **The matrix coefficients** of the elements `P_x` are those of the flags of ideals. -/
theorem IsGeometricAction.coefficient (h : IsGeometricAction q t A) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) (ν μ : YoungDiagram) :
    A (slopeGenerator q t x hx) (Finsupp.single ν 1) μ =
      matrixCoefficient q t ((x : ℤ × ℤ).1, (x : ℤ × ℤ).2 - (x : ℤ × ℤ).1) ν μ := by
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hx
  obtain rfl | hN' := N.eq_zero_or_pos
  · rw [apply_slopeGenerator_vertical A hx (Prod.ext hN rfl),
      h.tautological _ x hx (Prod.ext hN rfl)]
  · exact (apply_slopeGenerator h.independent A hN' hx (Prod.ext hN rfl) ν μ).2
      (h.apply_nonnegativeU hN' _ x hx (Prod.ext hN rfl) ν μ)

variable {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
  {B : Module.Basis YoungDiagram K (MvPolynomial ℕ K)}

/-- The vertical operators multiply the coefficients. -/
theorem repr_vertical (hqt : AlgebraicIndependent ℚ ![q, t]) (h : IsMacdonaldRepresentation q⁻¹ t ρ)
    (hB : ∀ μ F, IsModifiedMacdonald q t μ F ↔ F = B μ) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) {k : ℤ}
    (hxk : (x : ℤ × ℤ) = (0, k)) (f : MvPolynomial ℕ K) (μ : YoungDiagram) :
    B.repr (geometricOperator ρ x hx f) μ =
      (Int.sign k * ∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ k) * B.repr f μ := by
  have key : B.coord μ ∘ₗ geometricOperator ρ x hx =
      ((Int.sign k : K) * ∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ k) • B.coord μ := by
    refine B.ext fun ν => ?_
    rw [LinearMap.comp_apply, geometricOperator_vertical hqt h hx hxk ((hB ν _).2 rfl), map_smul,
      LinearMap.smul_apply, Module.Basis.coord_apply, B.repr_self]
    by_cases e : ν = μ
    · rw [e]
    · rw [Finsupp.single_eq_of_ne (Ne.symm e), smul_zero, smul_zero]
  exact LinearMap.congr_fun key f

/-- The horizontal operator. -/
theorem repr_horizontal (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (hB : ∀ μ F, IsModifiedMacdonald q t μ F ↔ F = B μ)
    {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hx1 : (x : ℤ × ℤ) = (1, 0)) (ν μ : YoungDiagram) :
    (ν ⋖ μ → B.repr (geometricOperator ρ x hx (B ν)) μ =
      q⁻¹ * (tangentClass q t ν / nestedTangentClass q t ν μ)) ∧
    (¬ ν ⋖ μ → B.repr (geometricOperator ρ x hx (B ν)) μ = 0) := by
  classical
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  obtain ⟨h1, h2⟩ := one_sub_inv_ne_zero hqt
  have hc : (q - 1) * (1 - t⁻¹) ≠ 0 :=
    mul_ne_zero (fun e => h1 (by rw [sub_eq_zero.1 e, inv_one, sub_self])) h2
  have e := congrArg (fun f => B.repr f μ) (geometricOperator_horizontal hqt h hx hx1 (B ν))
  simp only [pieri_modified hqt (fun μ => (hB μ _).2 rfl) ν, map_sum, map_smul, B.repr_self,
    Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, Finsupp.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq'] at e
  refine ⟨fun hc' => ?_, fun hc' => ?_⟩
  · rw [if_pos (YoungDiagram.mem_upperCovers.2 (YoungDiagram.covBy_iff.1 hc')), pieriRatio_eq] at e
    refine mul_left_cancel₀ hc (e.trans ?_)
    have h3 := cotangentFactor_ne_zero hqt ν μ
    have h4 : q - 1 = q * (1 - q⁻¹) := by rw [mul_sub, mul_inv_cancel₀ hq0, mul_one]
    rw [tangentClass_eq, nestedTangentClass, h4]
    generalize 1 - q⁻¹ = r at *
    generalize 1 - t⁻¹ = s at *
    field
  · rw [if_neg fun h' => hc' (YoungDiagram.covBy_iff.2 (YoungDiagram.mem_upperCovers.1 h'))] at e
    exact (mul_eq_zero.1 e).resolve_left hc

omit [CharZero K] in
/-- The weights of the boxes of a cover differ by that of the new box. -/
theorem sum_sub_sum_eq {ν μ : YoungDiagram} (h : ν ≤ μ) (f : ℕ × ℕ → K) :
    ∑ b ∈ μ.cells, f b - ∑ b ∈ ν.cells, f b = ∑ b ∈ μ.cells \ ν.cells, f b := by
  rw [← Finset.sum_sdiff (YoungDiagram.cells_subset_iff.2 h), add_sub_cancel_right]

/-- The operator of `(1, m ± 1)` is a commutator with a vertical operator. -/
theorem geometricOperator_step (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {e m : ℤ} (he : e = 1 ∨ e = -1) {x y z : Index}
    (hx : 0 ≤ (x : ℤ × ℤ).1) (hy : 0 ≤ (y : ℤ × ℤ).1) (hz : 0 ≤ (z : ℤ × ℤ).1)
    (hxm : (x : ℤ × ℤ) = (1, m)) (hye : (y : ℤ × ℤ) = (0, e)) (hze : (z : ℤ × ℤ) = (1, m + e))
    (f : MvPolynomial ℕ K) :
    geometricOperator ρ z hz f = (e : K) • (geometricOperator ρ y hy (geometricOperator ρ x hx f) -
      geometricOperator ρ x hx (geometricOperator ρ y hy f)) := by
  obtain rfl | rfl := he
  · rw [geometricOperator_add hqt h hx hy hz (by rw [hxm, hye]; simp [det])
      (by rw [hxm, hye, hze]; rfl), Int.cast_one, one_smul]
    rfl
  · rw [geometricOperator_add hqt h hy hx hz (by rw [hxm, hye]; simp [det])
      (by rw [hxm, hye, hze, add_comm]; rfl), Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]
    rfl

/-- The operators of the vectors `(1, m)`. -/
theorem repr_correspondence (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (hB : ∀ μ F, IsModifiedMacdonald q t μ F ↔ F = B μ)
    (m : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) (hxm : (x : ℤ × ℤ) = (1, m))
    (ν μ : YoungDiagram) :
    (ν ⋖ μ → B.repr (geometricOperator ρ x hx (B ν)) μ =
      q⁻¹ * (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
        (tangentClass q t ν / nestedTangentClass q t ν μ)) ∧
    (¬ ν ⋖ μ → B.repr (geometricOperator ρ x hx (B ν)) μ = 0) := by
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have hχ : ∀ b : ℕ × ℕ, q ^ b.2 * t ^ b.1 ≠ 0 := fun b =>
    mul_ne_zero (pow_ne_zero _ hq0) (pow_ne_zero _ ht0)
  -- the commutator with a vertical operator
  have step : ∀ (e m : ℤ), e = 1 ∨ e = -1 →
      (∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (1, m) →
        (ν ⋖ μ → B.repr (geometricOperator ρ x hx (B ν)) μ =
          q⁻¹ * (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
            (tangentClass q t ν / nestedTangentClass q t ν μ)) ∧
        (¬ ν ⋖ μ → B.repr (geometricOperator ρ x hx (B ν)) μ = 0)) →
      ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (1, m + e) →
        (ν ⋖ μ → B.repr (geometricOperator ρ x hx (B ν)) μ =
          q⁻¹ * (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ (m + e)) *
            (tangentClass q t ν / nestedTangentClass q t ν μ)) ∧
        (¬ ν ⋖ μ → B.repr (geometricOperator ρ x hx (B ν)) μ = 0) := by
    intro e m he ih z hz hze
    have hx0 : ((1, m) : ℤ × ℤ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    have hy0 : ((0, e) : ℤ × ℤ) ≠ 0 := fun h => by
      have : e = 0 := congrArg Prod.snd h
      omega
    have ih := ih ⟨(1, m), hx0⟩ zero_le_one rfl
    have hee : (e : K) * e = 1 := by obtain rfl | rfl := he <;> norm_num
    have hs : (Int.sign e : K) = e := by obtain rfl | rfl := he <;> simp
    have key : B.repr (geometricOperator ρ z hz (B ν)) μ =
        (∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ e - ∑ b ∈ ν.cells, (q ^ b.2 * t ^ b.1) ^ e) *
          B.repr (geometricOperator ρ ⟨(1, m), hx0⟩ zero_le_one (B ν)) μ := by
      have hop := geometricOperator_step hqt h he (x := ⟨(1, m), hx0⟩) (y := ⟨(0, e), hy0⟩)
        zero_le_one le_rfl hz rfl rfl hze (B ν)
      rw [hop, geometricOperator_vertical hqt h (x := ⟨(0, e), hy0⟩) le_rfl rfl ((hB ν _).2 rfl),
        map_smul, map_smul, map_sub, map_smul, Finsupp.smul_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, repr_vertical hqt h hB (x := ⟨(0, e), hy0⟩) le_rfl rfl, hs, smul_eq_mul,
        smul_eq_mul]
      linear_combination (∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ e -
        ∑ b ∈ ν.cells, (q ^ b.2 * t ^ b.1) ^ e) *
          B.repr (geometricOperator ρ ⟨(1, m), hx0⟩ zero_le_one (B ν)) μ * hee
    refine ⟨fun hc => ?_, fun hc => by rw [key, ih.2 hc, mul_zero]⟩
    obtain ⟨b, hb⟩ := exists_sdiff_eq hc
    rw [key, ih.1 hc, sum_sub_sum_eq hc.le, hb, Finset.sum_singleton, Finset.prod_singleton,
      Finset.prod_singleton, zpow_add₀ (hχ b)]
    ring
  induction m using Int.induction_on generalizing x with
  | zero => simpa using repr_horizontal hqt h hB hx hxm ν μ
  | succ m ih => exact step 1 m (Or.inl rfl) (fun x hx hxm => ih x hx hxm) x hx hxm
  | pred m ih => exact step (-1) (-m) (Or.inr rfl) (fun x hx hxm => ih x hx hxm) x hx hxm

/-- The class of the nested Hilbert scheme does not vanish. -/
theorem tangentClass_div_ne_zero (hqt : AlgebraicIndependent ℚ ![q, t]) (ν μ : YoungDiagram) :
    tangentClass q t ν / nestedTangentClass q t ν μ ≠ 0 :=
  div_ne_zero (cotangentFactor_ne_zero hqt ν ν) (mul_ne_zero (mul_ne_zero
    (one_sub_inv_ne_zero hqt).1 (one_sub_inv_ne_zero hqt).2) (cotangentFactor_ne_zero hqt ν μ))

/-- There is at most one geometric action. -/
theorem IsGeometricAction.unique (h : IsGeometricAction q t A) (h' : IsGeometricAction q t A') :
    A = A' := by
  refine algHom_nonnegative_ext (alpha_ne_zero (algebraicIndependent_inv_left h.independent))
    fun x hx hx' => ?_
  rcases hx' with h0 | h1
  · exact Finsupp.lhom_ext' fun ν => LinearMap.ext_ring ((h.tautological _ x hx (Prod.ext h0 rfl)
      ν).trans (h'.tautological _ x hx (Prod.ext h0 rfl) ν).symm)
  · refine Finsupp.lhom_ext' fun ν => LinearMap.ext_ring (Finsupp.ext fun μ => ?_)
    obtain ⟨e, e'⟩ := h.correspondence _ x hx h1 ν μ
    obtain ⟨f, f'⟩ := h'.correspondence _ x hx h1 ν μ
    by_cases hc : ν ⋖ μ
    · exact (e hc).trans (f hc).symm
    · exact (e' hc).trans (f' hc).symm

/-- **The action on symmetric functions is geometric**: the isomorphism that takes the class of the
fixed point of `μ` to the modified Macdonald function of `μ` carries one action to the other. -/
theorem isGeometricAction_of_intertwiner (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (hB : ∀ μ F, IsModifiedMacdonald q t μ F ↔ F = B μ)
    {Ψ : (YoungDiagram →₀ K) → MvPolynomial ℕ K}
    (hΨ : ∀ c, powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (Ψ c) = B.repr.symm c)
    {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (hA : ∀ a c, Ψ (A a c) = ρ a (Ψ c)) : IsGeometricAction q t A := by
  have key : ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) c, A (nonnegativeU q⁻¹ t x hx) c =
      B.repr (geometricOperator ρ x hx (B.repr.symm c)) := fun x hx c => by
    rw [← hΨ, geometricOperator_apply hqt, ← hA, hΨ, LinearEquiv.apply_symm_apply]
  obtain ⟨b, hb⟩ := exists_basis_fixedPointClass hqt
  refine ⟨hqt, b, hb, fun x hx => ⟨fun h0 => (isTautologicalProduct_conj_iff hb (fun h1 => x.2
    (Prod.ext h0 h1)) _).2 fun μ => ?_, fun h1 => (isNestedCorrespondence_conj_iff hqt hb _ _).2
      fun ν μ => ?_⟩⟩
  · rw [key, B.repr_symm_single_one, geometricOperator_vertical hqt h hx (Prod.ext h0 rfl)
      ((hB μ _).2 rfl), map_smul, B.repr_self, Finsupp.smul_single_one]
  · rw [key, B.repr_symm_single_one]
    exact repr_correspondence hqt h hB _ x hx (Prod.ext h1 rfl) ν μ

/-- The isomorphism of the geometric action with the polynomial representation. -/
theorem exists_intertwiner (hqt : AlgebraicIndependent ℚ ![q, t])
    (hB : ∀ μ F, IsModifiedMacdonald q t μ F ↔ F = B μ) :
    ∃ (A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K))
      (ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K))
      (Ψ : (YoungDiagram →₀ K) ≃ₗ[K] MvPolynomial ℕ K),
      IsGeometricAction q t A ∧ IsMacdonaldRepresentation q⁻¹ t ρ ∧
        (∀ a c, Ψ (A a c) = ρ a (Ψ c)) ∧
        ∀ c, powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (Ψ c) = B.repr.symm c := by
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isMacdonaldRepresentation (algebraicIndependent_inv_left hqt)
  set E := LinearEquiv.ofBijective (powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹).toLinearMap
    (powerSumScaling_bijective hqt)
  have hE : ∀ c, powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (B.repr.symm.trans E.symm c) =
      B.repr.symm c := fun c => E.apply_symm_apply _
  have hA : ∀ a c, (B.repr.symm.trans E.symm)
      ((((B.repr.symm.trans E.symm).symm.conjAlgEquiv K :
        Module.End K (MvPolynomial ℕ K) →ₐ[K] Module.End K (YoungDiagram →₀ K)).comp ρ) a c) =
      ρ a (B.repr.symm.trans E.symm c) := fun a c => by simp
  exact ⟨_, ρ, _, isGeometricAction_of_intertwiner hqt hρ hB hE hA, hρ, hA, hE⟩

/-- For independent characters there is exactly one geometric action. -/
theorem existsUnique_isGeometricAction (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃! A, IsGeometricAction q t A := by
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  obtain ⟨A, -, -, hA, -⟩ := exists_intertwiner hqt hB
  exact ⟨A, hA, fun A' h => h.unique hA⟩

/-- **The geometric action by the operators of all slopes**: an action on the span of the classes of
the fixed points is the geometric one exactly if every generator `P_x` of half of the elliptic Hall
algebra has the matrix coefficients of the schemes of flags of ideals. -/
theorem isGeometricAction_iff_forall_slopeGenerator :
    IsGeometricAction q t A ↔ AlgebraicIndependent ℚ ![q, t] ∧
      ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) (ν μ : YoungDiagram),
        A (slopeGenerator q t x hx) (Finsupp.single ν 1) μ =
          matrixCoefficient q t ((x : ℤ × ℤ).1, (x : ℤ × ℤ).2 - (x : ℤ × ℤ).1) ν μ := by
  refine ⟨fun h => ⟨h.independent, h.coefficient⟩, fun ⟨hqt, h⟩ => ?_⟩
  obtain ⟨B, hB, -⟩ := existsUnique_isGeometricAction hqt
  suffices A = B from this ▸ hB
  refine algHom_nonnegative_ext (alpha_ne_zero (algebraicIndependent_inv_left hqt))
    fun x hx hx' => Finsupp.lhom_ext' fun ν => LinearMap.ext_ring (Finsupp.ext fun μ => ?_)
  rcases hx' with h0 | h1
  · exact ((apply_slopeGenerator_vertical A hx (Prod.ext h0 rfl) ν μ).1 (h x hx ν μ)).trans
      ((apply_slopeGenerator_vertical B hx (Prod.ext h0 rfl) ν μ).1 (hB.coefficient x hx ν μ)).symm
  · exact ((apply_slopeGenerator hqt A one_pos hx h1 ν μ).1 (h x hx ν μ)).trans
      ((apply_slopeGenerator hqt B one_pos hx h1 ν μ).1 (hB.coefficient x hx ν μ)).symm

/-- The modified Macdonald function of the empty diagram. -/
theorem eq_one_of_isModifiedMacdonald_bot {H : MvPolynomial ℕ K} (h : IsModifiedMacdonald q t ⊥ H) :
    H = 1 := by
  obtain ⟨P, hP, rfl⟩ := h
  rw [eq_schur_of_isMacdonaldFunction (fun ν hν => YoungDiagram.eq_bot_of_card_eq_zero
    (hν.1.trans YoungDiagram.card_bot)) hP, SmallDiagrams.schur_bot, map_one]
  simp [integralFormFactor]

/-- A diagram with boxes covers one with one box less. -/
theorem exists_covBy {μ : YoungDiagram} (h : μ ≠ ⊥) : ∃ ν, ν ⋖ μ := by
  obtain ⟨ν, hν, hm⟩ := ((YoungDiagram.finite_setOf_cells_subset μ.cells).subset fun ν hν =>
    YoungDiagram.cells_subset_iff.2 (le_of_lt hν)).exists_maximal (s := {ν | ν < μ})
      ⟨⊥, bot_lt_iff_ne_bot.2 h⟩
  exact ⟨ν, hν, fun κ h1 h2 => h1.not_ge (hm h2 h1.le)⟩

/-- The weights of the boxes determine the diagram. -/
theorem eq_of_sum_zpow_eq (hqt : AlgebraicIndependent ℚ ![q, t]) {μ ν : YoungDiagram}
    (h : ∑ b ∈ μ.cells, q ^ b.2 * t ^ b.1 = ∑ b ∈ ν.cells, q ^ b.2 * t ^ b.1) : μ = ν :=
  eq_of_sum_weights_eq (q := q⁻¹) (t := t⁻¹)
    (algebraicIndependent_inv_left (algebraicIndependent_inv_right hqt)) (by simpa using h)

variable {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}

/-- **The fixed points are the modified Macdonald functions**: an isomorphism `Φ` of the geometric
action with the polynomial representation, up to the plethysm, that takes the class of the empty
subscheme to `1` takes the class of every fixed point to its modified Macdonald function. -/
theorem isModifiedMacdonald_of_isomorphism (h : IsMacdonaldRepresentation q⁻¹ t ρ)
    (hA : IsGeometricAction q t A) {Φ : (YoungDiagram →₀ K) →ₗ[K] MvPolynomial ℕ K}
    (hΦ : ∀ a c, Φ (A a c) = powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹)
      (ρ a (powerSumScaling (fun k => 1 - t⁻¹ ^ k) (Φ c))))
    (h1 : Φ (Finsupp.single ⊥ 1) = 1) (μ : YoungDiagram) :
    IsModifiedMacdonald q t μ (Φ (Finsupp.single μ 1)) := by
  have hqt := hA.independent
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  set L : (YoungDiagram →₀ K) →ₗ[K] YoungDiagram →₀ K := B.repr.toLinearMap ∘ₗ Φ with hL
  have hLB : ∀ c, Φ c = B.repr.symm (L c) := fun c => (B.repr.symm_apply_apply _).symm
  have key : ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) c, L (A (nonnegativeU q⁻¹ t x hx) c) =
      B.repr (geometricOperator ρ x hx (B.repr.symm (L c))) := fun x hx c => by
    rw [← hLB]
    exact congrArg B.repr (hΦ _ c)
  have h01 : ((0, 1) : ℤ × ℤ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have h10 : ((1, 0) : ℤ × ℤ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  -- the classes of the fixed points are eigenvectors of one vertical operator
  have hdiag : ∀ ν, L (Finsupp.single ν 1) = Finsupp.single ν (L (Finsupp.single ν 1) ν) := by
    intro ν
    refine Finsupp.ext fun μ => ?_
    by_cases e : ν = μ
    · rw [e, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne (Ne.symm e)]
    have e1 := DFunLike.congr_fun (key ⟨(0, 1), h01⟩ le_rfl (Finsupp.single ν 1)) μ
    rw [hA.tautological 1 _ _ rfl, repr_vertical hqt h hB le_rfl rfl, LinearEquiv.apply_symm_apply,
      ← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul, ← sub_eq_zero,
      ← sub_mul] at e1
    refine (mul_eq_zero.1 e1).resolve_left fun e2 => e (eq_of_sum_zpow_eq hqt ?_)
    simpa [sub_eq_zero] using e2
  have hsymm : ∀ ν, B.repr.symm (L (Finsupp.single ν 1)) = L (Finsupp.single ν 1) ν • B ν := by
    intro ν
    rw [← B.repr_symm_single_one, ← map_smul, Finsupp.smul_single_one, ← hdiag]
  have hval : ∀ c μ, L c μ = L (Finsupp.single μ 1) μ * c μ := fun c μ => by
    refine LinearMap.congr_fun (f := Finsupp.lapply μ ∘ₗ L)
      (g := L (Finsupp.single μ 1) μ • Finsupp.lapply μ)
      (Finsupp.lhom_ext' fun ν => LinearMap.ext_ring ?_) c
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lapply_apply,
      LinearMap.smul_apply, smul_eq_mul]
    by_cases e : ν = μ
    · rw [e, Finsupp.single_eq_same, mul_one]
    · rw [hdiag, Finsupp.single_eq_of_ne (Ne.symm e), Finsupp.single_eq_of_ne (Ne.symm e), mul_zero]
  -- adding a point does not change the factor
  have hcov : ∀ ν μ, ν ⋖ μ → L (Finsupp.single μ 1) μ = L (Finsupp.single ν 1) ν := fun ν μ hc => by
    have e1 := DFunLike.congr_fun (key ⟨(1, 0), h10⟩ zero_le_one (Finsupp.single ν 1)) μ
    rw [hval, (hA.correspondence 0 _ _ rfl ν μ).1 hc, hsymm, map_smul, map_smul, Finsupp.smul_apply,
      smul_eq_mul, (repr_correspondence hqt h hB 0 _ _ rfl ν μ).1 hc] at e1
    refine mul_right_cancel₀ ?_ e1
    exact mul_ne_zero (by simpa using hqt.ne_zero 0) (tangentClass_div_ne_zero hqt ν μ)
  have hone : ∀ n : ℕ, ∀ μ : YoungDiagram, μ.card = n → L (Finsupp.single μ 1) μ = 1 := fun n => by
    induction n with
    | zero =>
      intro μ hμ
      obtain rfl := YoungDiagram.eq_bot_of_card_eq_zero hμ
      have e := hLB (Finsupp.single ⊥ 1)
      rw [h1, hsymm, eq_one_of_isModifiedMacdonald_bot ((hB ⊥ _).2 rfl),
        ← sub_eq_zero, ← one_smul K (1 : MvPolynomial ℕ K), smul_smul, ← sub_smul] at e
      have := (smul_eq_zero.1 e).resolve_right one_ne_zero
      linear_combination -this
    | succ n ih =>
      intro μ hμ
      obtain ⟨ν, hν⟩ := exists_covBy (μ := μ) fun e => by simp [e] at hμ
      have := (YoungDiagram.covBy_iff.1 hν).2
      rw [hcov ν μ hν, ih ν (by omega)]
  rw [hB, hLB, hsymm, hone _ μ rfl, one_smul]

/-- **There is one such isomorphism** of the geometric action with the polynomial representation. -/
theorem existsUnique_isomorphism (hA : IsGeometricAction q t A)
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) :
    ∃! Φ : (YoungDiagram →₀ K) ≃ₗ[K] MvPolynomial ℕ K,
      (∀ a c, Φ (A a c) = powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹)
        (ρ a (powerSumScaling (fun k => 1 - t⁻¹ ^ k) (Φ c)))) ∧ Φ (Finsupp.single ⊥ 1) = 1 := by
  have hqt := hA.independent
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  obtain ⟨A', ρ', Ψ, hA', hρ', hΨ, e⟩ := exists_intertwiner hqt hB
  obtain rfl := hA.unique hA'
  obtain rfl := (existsUnique_isMacdonaldRepresentation
    (algebraicIndependent_inv_left hqt)).unique h hρ'
  refine ⟨B.repr.symm, ⟨fun a c => ?_, ?_⟩, fun Φ hΦ => LinearEquiv.toLinearMap_injective
    (Finsupp.lhom_ext' fun μ => LinearMap.ext_ring ?_)⟩
  · rw [← e, ← e, hΨ, powerSumScaling_inverse fun k hk =>
      mul_inv_cancel₀ (one_sub_inv_pow_ne_zero hqt k hk)]
  · rw [B.repr_symm_single_one]
    exact eq_one_of_isModifiedMacdonald_bot ((hB ⊥ _).2 rfl)
  · refine Eq.trans ?_ (B.repr_symm_single_one μ).symm
    exact (hB μ _).1 (isModifiedMacdonald_of_isomorphism h hA (Φ := Φ.toLinearMap) hΦ.1 hΦ.2 μ)

end FurtherNotions.HilbertAction

end
