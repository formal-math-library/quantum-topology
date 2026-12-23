import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ArcDensity
import Canon.Lemmas.LanglandsSatake.InvariantAlong.AmbientSubobjects
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The product of the jets

Two jets of a group have a product, computed coefficientwise from the comultiplication. So two
families of jets of order `2N` have a product whose matrices on the slots are the products of the
matrices of the two, and trivial jets multiply to the trivial jet. For the two families over the
pairs of jets this is the product map of the jets.

## Main results

* `LanglandsSatake.exists_jet_product`: two jets have a product.
* `LanglandsSatake.exists_product_of_unit`: the product with its matrices and the unit.
-/

noncomputable section

universe u

open AlgebraicGeometry TensorProduct LanglandsStatement

namespace LanglandsSatake

section Series

variable {k H : Type u} [CommRing k] [CommRing H] [Bialgebra k H] {m : ℕ} {C : Type u}
  [CommRing C] [Algebra k C]

/-- The series of coefficients of a jet. -/
def jetSeries (φ : JetAlgebra k H m →ₐ[k] C) : H →ₗ[k] PowerSeries C where
  toFun a := PowerSeries.mk fun n => φ (JetAlgebra.coordinate a n)
  map_add' a b := by
    ext n
    simp [JetAlgebra.coordinate_add]
  map_smul' c a := by
    ext n
    simp [JetAlgebra.coordinate_smul]

/-- The product of the series of two jets. -/
def jetSeriesProduct (φ₁ φ₂ : JetAlgebra k H m →ₐ[k] C) : H ⊗[k] H →ₗ[k] PowerSeries C :=
  LinearMap.mul' k (PowerSeries C) ∘ₗ TensorProduct.map (jetSeries φ₁) (jetSeries φ₂)

omit [Algebra k C] in
/-- The coefficient of a product depends on the lower coefficients only. -/
theorem coeff_mul_congr {f f' g g' : PowerSeries C} {n : ℕ}
    (hf : ∀ p ≤ n, PowerSeries.coeff p f = PowerSeries.coeff p f')
    (hg : ∀ p ≤ n, PowerSeries.coeff p g = PowerSeries.coeff p g') :
    PowerSeries.coeff n (f * g) = PowerSeries.coeff n (f' * g') := by
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [hf _ (by omega), hg _ (by omega)]

/-- The series of a product of functions is the product of the series below the order. -/
theorem coeff_jetSeries_mul (φ : JetAlgebra k H m →ₐ[k] C) (a b : H) {n : ℕ} (hn : n < m) :
    PowerSeries.coeff n (jetSeries φ (a * b)) =
      PowerSeries.coeff n (jetSeries φ a * jetSeries φ b) := by
  simp [jetSeries, PowerSeries.coeff_mul, JetAlgebra.coordinate_mul a b hn]

/-- The products of the series of two jets multiply below the order. -/
theorem coeff_jetSeriesProduct_mul (φ₁ φ₂ : JetAlgebra k H m →ₐ[k] C) (u v : H ⊗[k] H) :
    ∀ n < m, PowerSeries.coeff n (jetSeriesProduct φ₁ φ₂ (u * v)) =
      PowerSeries.coeff n (jetSeriesProduct φ₁ φ₂ u * jetSeriesProduct φ₁ φ₂ v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => intro n hn; simp [add_mul, hu n hn, hu' n hn]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => intro n hn; simp [mul_add, hv n hn, hv' n hn]
    | tmul a' b' =>
      intro n hn
      simp only [Algebra.TensorProduct.tmul_mul_tmul, jetSeriesProduct, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.mul'_apply]
      rw [mul_mul_mul_comm (jetSeries φ₁ a)]
      exact coeff_mul_congr (fun p hp => coeff_jetSeries_mul φ₁ a a' (by omega))
        fun p hp => coeff_jetSeries_mul φ₂ b b' (by omega)

/-- **Two jets have a product.** -/
theorem exists_jet_product (φ₁ φ₂ : JetAlgebra k H m →ₐ[k] C) :
    ∃ φ : JetAlgebra k H m →ₐ[k] C, ∀ a, ∀ n < m, φ (JetAlgebra.coordinate a n) =
      PowerSeries.coeff n (jetSeriesProduct φ₁ φ₂ (Coalgebra.comul (R := k) a)) := by
  refine JetAlgebra.exists_of_truncated
    (fun a => jetSeriesProduct φ₁ φ₂ (Coalgebra.comul (R := k) a))
    (fun a b n _ => by simp only [map_add]) (fun c a n _ => by simp [map_smul])
    (fun n hn => ?_) fun a b n hn => ?_
  · rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, jetSeriesProduct,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
    refine (coeff_mul_congr (f' := 1) (g' := 1) (fun p hp => ?_) fun p hp => ?_).trans
      (by rw [one_mul]) <;>
    · simp only [jetSeries, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
        JetAlgebra.coordinate_one (show p < m by omega), PowerSeries.coeff_one]
      split <;> simp
  · rw [Bialgebra.comul_mul]
    exact coeff_jetSeriesProduct_mul φ₁ φ₂ _ _ n hn

end Series

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) {C : Type u} [CommRing C] [Algebra k C]

/-- The matrices of a product of two jets. -/
theorem jetMatrix_map_product (φ₁ φ₂ φ : JetAlgebra k H (2 * N) →ₐ[k] C)
    (h : ∀ a, ∀ n < 2 * N, φ (JetAlgebra.coordinate a n) =
      PowerSeries.coeff n (jetSeriesProduct φ₁ φ₂ (Coalgebra.comul (R := k) a)))
    (j : Fin ρ.count) :
    (ρ.jetMatrix j N).map φ = (ρ.jetMatrix j N).map φ₂ * (ρ.jetMatrix j N).map φ₁ := by
  ext ⟨b, s'⟩ ⟨c, u⟩
  simp only [Matrix.mul_apply, Matrix.map_apply, MatrixRealisation.jetMatrix, Matrix.of_apply]
  rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.ulift_symm_apply, apply_ite φ₁, apply_ite φ₂, apply_ite φ, map_zero]
  by_cases hle : s' ≤ u
  swap
  · rw [if_neg hle]
    refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun s _ => ?_).symm
    by_cases h1 : s' ≤ s
    · rw [if_neg (fun h2 => hle (h1.trans h2)), mul_zero]
    · rw [if_neg h1, zero_mul]
  have hlt : u.1 - s'.1 < 2 * N := by omega
  rw [if_pos hle, h _ _ hlt, (ρ.isComatrix j).1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [jetSeriesProduct, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply, PowerSeries.coeff_mul, jetSeries, LinearMap.coe_mk, AddHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => s' ≤ s ∧ s ≤ u)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun s => ¬(s' ≤ s ∧ s ≤ u)) fun s hs => ?_,
    add_zero]
  swap
  · rw [Finset.mem_filter] at hs
    by_cases h1 : s' ≤ s
    · rw [if_neg (fun h2 => hs.2 ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, zero_mul]
  refine (Finset.sum_bij' (fun s _ => (u.1 - s.1, s.1 - s'.1))
    (fun q hq => ⟨s'.1 + q.2, by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq; omega⟩)
    (fun s hs => ?_) (fun q hq => ?_) (fun s hs => ?_) (fun q hq => ?_) (fun s hs => ?_)).symm
  · rw [Finset.mem_filter, Fin.le_def, Fin.le_def] at hs
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  · rw [Finset.mem_filter, Fin.le_def, Fin.le_def] at hs
    ext; simp only; omega
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    ext <;> simp only <;> omega
  · rw [Finset.mem_filter] at hs
    rw [if_pos hs.2.1, if_pos hs.2.2, mul_comm]

omit ρ in
/-- A product of two trivial jets is trivial. -/
theorem eq_jetPoint_one_of_product (φ : JetAlgebra k H (2 * N) →ₐ[k] k)
    (h : ∀ a, ∀ n < 2 * N, φ (JetAlgebra.coordinate a n) =
      PowerSeries.coeff n (jetSeriesProduct (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
        (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N)) (Coalgebra.comul (R := k) a))) :
    φ = ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N) := by
  refine JetAlgebra.algHom_ext fun a n hn => ?_
  let ε := ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N)
  have hε (x : H) (p : ℕ) (hp : p < 2 * N) : ε (JetAlgebra.coordinate x p) =
      if p = 0 then Coalgebra.counit (R := k) x else 0 := by
    rw [ArcGroup.jetPoint_coordinate _ hp]
    change PowerSeries.coeff p ((1 : WithConv (H →ₐ[k] PowerSeries k)).ofConv x) = _
    simp [AlgHom.convOne_def, PowerSeries.coeff_C]
  rw [h a n hn, hε a n hn]
  suffices ∀ u : H ⊗[k] H, PowerSeries.coeff n (jetSeriesProduct ε ε u) =
      if n = 0 then LinearMap.mul' k k (TensorProduct.map (Coalgebra.counit (R := k))
        (Coalgebra.counit (R := k)) u) else 0 by
    rw [this]
    refine if_congr Iff.rfl ?_ rfl
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
    simp
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]; split <;> simp
  | tmul x y =>
    simp only [jetSeriesProduct, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply, PowerSeries.coeff_mul, jetSeries, LinearMap.coe_mk, AddHom.coe_mk,
      PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [hε x 0 hn, hε y 0 hn]
    · rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [hε x q.1 (by omega), hε y q.2 (by omega)]
      by_cases h1 : q.1 = 0
      · rw [if_neg (show q.2 ≠ 0 by omega), mul_zero]
      · rw [if_neg h1, zero_mul]

omit ρ in
/-- Products of jets are natural in the coefficients. -/
theorem map_coeff_jetSeriesProduct {C' : Type u} [CommRing C'] [Algebra k C']
    (φ₁ φ₂ : JetAlgebra k H (2 * N) →ₐ[k] C) (ψ : C →ₐ[k] C') (u : H ⊗[k] H) (n : ℕ) :
    ψ (PowerSeries.coeff n (jetSeriesProduct φ₁ φ₂ u)) =
      PowerSeries.coeff n (jetSeriesProduct (ψ.comp φ₁) (ψ.comp φ₂) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y => simp [jetSeriesProduct, jetSeries, PowerSeries.coeff_mul]

/-- **The product of two families of jets**, with its matrices; if both are trivial at a point, so
is the product. -/
theorem exists_product_of_unit (φ₁ φ₂ : JetAlgebra k H (2 * N) →ₐ[k] C) (ψ : C →ₐ[k] k)
    (h₁ : ψ.comp φ₁ = ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
    (h₂ : ψ.comp φ₂ = ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N)) :
    ∃ φ : JetAlgebra k H (2 * N) →ₐ[k] C,
      (∀ j, (ρ.jetMatrix j N).map φ = (ρ.jetMatrix j N).map φ₂ * (ρ.jetMatrix j N).map φ₁) ∧
      ψ.comp φ = ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N) := by
  obtain ⟨φ, hφ⟩ := exists_jet_product φ₁ φ₂
  refine ⟨φ, fun j => jetMatrix_map_product ρ N φ₁ φ₂ φ hφ j,
    eq_jetPoint_one_of_product N _ fun a n hn => ?_⟩
  rw [AlgHom.comp_apply, hφ a n hn, map_coeff_jetSeriesProduct, h₁, h₂]

end LanglandsSatake

end
