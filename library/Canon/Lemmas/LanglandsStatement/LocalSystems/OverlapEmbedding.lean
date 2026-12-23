import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TwoChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionOnChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionUnimodular

/-!
# The functions on the overlap in the function field

For a two-chart curve the functions on the overlap, written `k ⊗ A`, embed in the function field.
The images of the two charts are the elements regular where the coordinate, respectively its
inverse, is finite, and a vector field of the field that is regular on one chart is regular on the
overlap.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.overlapEmbedding`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.overlapEmbedding_res₀_range`,
  `ClassicalLanglands.Picard.TwoChartCurve.overlapEmbedding_res₁_range`.
* `ClassicalLanglands.Picard.TwoChartCurve.exists_derivation_overlap`.
-/

noncomputable section

universe u

open AlgebraicSet CurveField Function
open scoped TensorProduct

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {η : Ω[K⁄k]} {δ : Derivation k K K} {c : Place k K →₀ ℤ}

/-- If the order of `h` is at least that of the differential, `h δ` preserves regular functions. -/
theorem isRegularAway_mul_derivation [CharZero k]
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h) {t h f : K}
    (hh : ∀ y : Place k K, t ∈ y.ring → h ∈ ordGE y (c y)) (hf : IsRegularAway k t f) :
    IsRegularAway k t (h * δ f) := fun x hx => by
  rw [← nonneg_placeOrd_iff, (placeOrd x).map_mul]
  refine le_trans (le_of_eq ?_) (add_le_add ((le_placeOrd_iff x _ _).2 (hh x hx))
    (neg_le_formDerivation hδ hc x f ((nonneg_placeOrd_iff x f).2 (hf x hx))))
  rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

end CurveField

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
  [Algebra C.A K] [IsScalarTower k C.A K]

/-- The functions on the overlap in the function field. -/
def overlapEmbedding : k ⊗[k] C.A →ₐ[k] K :=
  (IsScalarTower.toAlgHom k C.A K).comp (Algebra.TensorProduct.lid k C.A).toAlgHom

/-- The value on a pure tensor. -/
@[simp]
theorem overlapEmbedding_tmul (r : k) (a : C.A) :
    C.overlapEmbedding K (r ⊗ₜ a) = algebraMap k K r * algebraMap C.A K a := by
  simp [overlapEmbedding, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k C.A K]

/-- The coordinate. -/
theorem overlapEmbedding_coord_zpow (m : ℤ) :
    C.overlapEmbedding K (↑(C.coord k ^ m) : k ⊗[k] C.A) = C.coordField K ^ m := by
  have h : C.overlapEmbedding K (C.coord k : k ⊗[k] C.A) = C.coordField K := by
    rw [← C.res₀_tmul_t k]
    simp [res₀]
  rw [← h]
  exact (congrArg Units.val (map_zpow (Units.map (C.overlapEmbedding K : k ⊗[k] C.A →* K))
    (C.coord k) m)).trans (Units.val_zpow_eq_zpow_val _ m)

variable [IsFractionRing C.A K]

/-- The embedding is injective. -/
theorem overlapEmbedding_injective : Injective (C.overlapEmbedding K) :=
  (IsFractionRing.injective C.A K).comp (Algebra.TensorProduct.lid k C.A).injective

/-- The field consists of fractions of functions on the overlap. -/
theorem exists_overlapEmbedding_div (z : K) : ∃ a b : k ⊗[k] C.A,
    C.overlapEmbedding K b ≠ 0 ∧ z = C.overlapEmbedding K a / C.overlapEmbedding K b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective C.A z
  refine ⟨1 ⊗ₜ a, 1 ⊗ₜ b, ?_, by simp⟩
  rw [overlapEmbedding_tmul, map_one, one_mul]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

variable [IsAlgClosed k] [IsCurveField k K]

/-- The image of the first chart. -/
theorem overlapEmbedding_res₀_range (z : K) :
    z ∈ Set.range (fun b ↦ C.overlapEmbedding K ((C.res₀ k).restrictScalars k b)) ↔
      IsRegularAway k (C.coordField K) z := by
  have h : ∀ b, C.overlapEmbedding K ((C.res₀ k).restrictScalars k b) =
      algebraMap C.A K (C.i₀ (Algebra.TensorProduct.lid k C.A₀ b)) := fun b ↦ by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [overlapEmbedding, res₀, Algebra.smul_def]
  simp_rw [h]
  rw [← C.mem_range_iff₀ K, Set.mem_range, Set.mem_range]
  exact (Algebra.TensorProduct.lid k C.A₀).surjective.exists
    (p := fun a ↦ algebraMap C.A K (C.i₀ a) = z) |>.symm

/-- The image of the second chart. -/
theorem overlapEmbedding_res₁_range (z : K) :
    z ∈ Set.range (fun b ↦ C.overlapEmbedding K ((C.res₁ k).restrictScalars k b)) ↔
      IsRegularAway k (C.coordField K)⁻¹ z := by
  have h : ∀ b, C.overlapEmbedding K ((C.res₁ k).restrictScalars k b) =
      algebraMap C.A K (C.i₁ (Algebra.TensorProduct.lid k C.A₁ b)) := fun b ↦ by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [overlapEmbedding, res₁, Algebra.smul_def]
  simp_rw [h]
  rw [← C.mem_range_iff₁ K, Set.mem_range, Set.mem_range]
  exact (Algebra.TensorProduct.lid k C.A₁).surjective.exists
    (p := fun a ↦ algebraMap C.A K (C.i₁ a) = z) |>.symm

/-- A function on the overlap becomes one on the first chart after a power of the coordinate. -/
theorem exists_pow_mul_overlapEmbedding₀ (a : k ⊗[k] C.A) :
    ∃ N : ℕ, IsRegularAway k (C.coordField K) (C.coordField K ^ N * C.overlapEmbedding K a) :=
  C.exists_isRegularAway_pow_mul₀ K _

/-- A function on the overlap becomes one on the second chart after a power of the inverse. -/
theorem exists_pow_mul_overlapEmbedding₁ (a : k ⊗[k] C.A) :
    ∃ N : ℕ,
      IsRegularAway k (C.coordField K)⁻¹ ((C.coordField K)⁻¹ ^ N * C.overlapEmbedding K a) :=
  C.exists_isRegularAway_pow_mul₁ K _

variable [CharZero k] {η : Ω[K⁄k]} {δ : Derivation k K K} {c : Place k K →₀ ℤ}

/-- **A vector field on the overlap**: if `g δ` preserves the functions on the second chart it
preserves those on the overlap. -/
theorem exists_derivation_overlap (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h) {g : K}
    (hg : ∀ y : Place k K, (C.coordField K)⁻¹ ∈ y.ring → g ∈ ordGE y (c y)) :
    ∃ d : Derivation k (k ⊗[k] C.A) (k ⊗[k] C.A),
      ∀ b, C.overlapEmbedding K (d b) = g * δ (C.overlapEmbedding K b) := by
  set ψ := C.overlapEmbedding K
  set t := C.coordField K with ht_def
  have ht : t ≠ 0 := C.coordField_ne_zero K
  let R : Subalgebra k K := ψ.range
  have ht' : t ∈ R := ⟨1 ⊗ₜ C.i₀ C.t, by simp [ψ, ht_def]⟩
  have hchart : ∀ z, IsRegularAway k t⁻¹ z → z ∈ R := fun z hz => by
    obtain ⟨b, hb⟩ := (C.overlapEmbedding_res₁_range K z).2 hz
    exact ⟨_, hb⟩
  have hD : ∀ z, IsRegularAway k t⁻¹ z → g * δ z ∈ R := fun z hz =>
    hchart _ (isRegularAway_mul_derivation hδ hc hg hz)
  have hDt : g * δ t ∈ R := by
    rw [show g * δ t = -(t ^ 2) * (g * δ t⁻¹) by
      rw [δ.leibniz_inv, smul_eq_mul]; field_simp]
    exact mul_mem (neg_mem (pow_mem ht' 2)) (hD _ fun x hx => hx)
  refine Derivation.exists_comp_eq (g • δ) ψ (C.overlapEmbedding_injective K) fun a => ?_
  obtain ⟨N, hN⟩ := C.exists_pow_mul_overlapEmbedding₁ K a
  change g * δ (ψ a) ∈ R
  rw [show ψ a = t ^ N * (t⁻¹ ^ N * ψ a) by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul],
    δ.leibniz, δ.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, mul_add,
    mul_left_comm g (t ^ N), show g * (t⁻¹ ^ N * ψ a * ((N : K) * (t ^ (N - 1) * δ t))) =
      t⁻¹ ^ N * ψ a * ((N : K) * t ^ (N - 1)) * (g * δ t) by ring]
  exact add_mem (mul_mem (pow_mem ht' N) (hD _ hN))
    (mul_mem (mul_mem (hchart _ hN) (mul_mem (natCast_mem R N) (pow_mem ht' _))) hDt)

end ClassicalLanglands.Picard.TwoChartCurve
