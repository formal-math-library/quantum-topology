/-
The towers of the categories with labels of type D.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Determined
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.TypeD

/-!
# The towers of the categories with labels of type D

The eigenvalues of the braiding determine the parameters, and the tensor powers of the vector
object form a power tower over them.

* `TubaWenzl.IsVectorLabelling.exists_parameters`: the parameters and the tower.
* `TubaWenzl.IsVectorLabelling.exists_powerTower`: the tower over given parameters.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe v u

namespace TubaWenzl

/-- The eigenvalues determine the loop value, away from `q = ±1`. -/
theorem Param.sq_mul_loop_eq {k : Type*} [Field k] {P P' : Param k} {γ γ' : k} (hγ : γ ≠ 0)
    (hη : P.eta ≠ 0) (hq : γ' * P'.q = γ * P.q) (hq' : -γ' * (P'.q : k)⁻¹ = -γ * (P.q : k)⁻¹)
    (hr : γ' * (P'.r : k)⁻¹ = γ * (P.r : k)⁻¹) : γ' ^ 2 * P'.d = γ ^ 2 * P.d := by
  have h1 := P.q.ne_zero
  have h1' := P'.q.ne_zero
  have hr0 := P.r.ne_zero
  have hr0' := P'.r.ne_zero
  have hγ2 : γ' ^ 2 = γ ^ 2 := by
    have := congrArg₂ (· * ·) hq hq'
    field_simp at this
    linear_combination -this
  suffices h : P.eta * (P'.d - 1) = P.eta * (P.d - 1) by
    rw [hγ2, sub_left_injective (mul_left_cancel₀ hη h)]
  have hs := P.skein
  have hs' := P'.skein
  rw [Param.eta]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hγ2 with rfl | rfl
  · rw [mul_left_cancel₀ hγ hq, inv_injective (mul_left_cancel₀ hγ hr)] at hs'
    exact hs'.symm.trans hs
  · have e1 : (P'.q : k) = -P.q := mul_left_cancel₀ hγ (by linear_combination -hq)
    have e2 : (P'.r : k) = -P.r := by
      field_simp at hr
      linear_combination -hr
    rw [e1, e2, inv_neg, inv_neg] at hs'
    linear_combination hs + hs'

/-- The weight of two boxes in a row. -/
theorem single_two (m : ℕ) (h : 0 < m + 3) :
    (Pi.single ⟨0, h⟩ 2 : Fin (m + 3) → ℤ) = rowWeight (m + 3) 2 := by
  rw [← colWeight_one_add, colWeight_succ (by omega), colWeight_zero, zero_add]
  exact (Pi.single_add (f := fun _ => ℤ) (0 : Fin (m + 3)) 1 1)

/-- The weight of two boxes in a column. -/
theorem single_add_single (m : ℕ) (h : 0 < m + 3) (h' : 1 < m + 3) :
    (Pi.single ⟨0, h⟩ 1 + Pi.single ⟨1, h'⟩ 1 : Fin (m + 3) → ℤ) = colWeight (m + 3) 2 := by
  rw [colWeight_succ h', colWeight_succ h, colWeight_zero, zero_add]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] [BraidedCategory C] {n M : ℕ} {L : (Fin n → ℤ) → C} {X Y Z : C}

/-- **The parameters of a category with labels of type D**, from the eigenvalues of the braiding:
those of the orthogonal group of `2 n` variables at a root of unity. The tensor powers form a power
tower over them. -/
theorem IsVectorLabelling.exists_parameters (h : IsVectorLabelling (weightsD n M) ∅ L X)
    (hn : 3 ≤ n) (hM : 3 ≤ M) (hY : Nonempty (Y ≅ L (Pi.single ⟨0, by omega⟩ 2)))
    (hZ : Nonempty (Z ≅ L (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1)))
    {a b c : ℂ} (he : HasEigenvalues X Y Z a b c) :
    ∃ (P : Param ℂ) (γ : ℂ) (p : ExactPairing X X) (T : Tower P fun n => End (lpow X n)),
      γ ^ 4 = 1 ∧ T.IsPowerTower p γ ∧ Function.Bijective (algebraMap ℂ (End (lpow X 0))) ∧
        (∀ n (x : End (lpow X n)), (∀ y, T.trace n (x * y) = 0) → x = 0) ∧
        IsSelfDualityScalar ℂ X (γ ^ 2 * P.d) ∧
        a = γ * P.q ∧ b = -γ * (P.q : ℂ)⁻¹ ∧ c = γ * (P.r : ℂ)⁻¹ ∧
        (P.r : ℂ) = (P.q : ℂ) ^ (2 * n - 1) ∧
        IsPrimitiveRoot ((P.q : ℂ) ^ 2) (2 * n + M - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨y⟩ := hY
  obtain ⟨z⟩ := hZ
  rw [single_two] at y
  rw [single_add_single] at z
  have he' := he.of_iso (Iso.refl X) y z
  obtain ⟨P, γ, p, T, h4, hq, hT, hb, ht, hE, hd⟩ :=
    (h.hasThreeSummandSquare (by omega)).exists_parameters he' (h.eigenvalue_ne hM he')
  have hγ : γ ≠ 0 := fun h0 => by simp [h0] at h4
  obtain ⟨ha, hb', hc⟩ := he'.unique hE
  obtain ⟨hr, hP⟩ :=
    h.parameters_of_eta_ne_zero hM hT hγ hq hE (h.eta_ne_zero hM hT hγ hE)
  refine ⟨P, γ, p, T, h4, hT, hb, ht, hd, ha, hb', hc, hr, ?_⟩
  rwa [show 2 * (m + 3) + M - 2 = 2 * (m + 2) + M by omega]

/-- **The tower over given parameters.** A category with labels of type D and the eigenvalues that
belong to parameters `P` and `γ` has a power tower over them. -/
theorem IsVectorLabelling.exists_powerTower (h : IsVectorLabelling (weightsD n M) ∅ L X)
    (hn : 3 ≤ n) (hM : 3 ≤ M) (hY : Nonempty (Y ≅ L (Pi.single ⟨0, by omega⟩ 2)))
    (hZ : Nonempty (Z ≅ L (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1)))
    {P : Param ℂ} {γ : ℂ} (hγ : γ ^ 4 = 1)
    (he : HasEigenvalues X Y Z (γ * P.q) (-γ * (P.q : ℂ)⁻¹) (γ * (P.r : ℂ)⁻¹)) :
    ∃ (p : ExactPairing X X) (T : Tower P fun n => End (lpow X n)),
      T.IsPowerTower p γ ∧ Function.Bijective (algebraMap ℂ (End (lpow X 0))) ∧
        ∀ n (x : End (lpow X n)), (∀ y, T.trace n (x * y) = 0) → x = 0 := by
  obtain ⟨P', γ', -, -, h4', -, -, -, hd, ha, hb, hc, -, hP'⟩ := h.exists_parameters hn hM hY hZ he
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨y⟩ := hY
  obtain ⟨z⟩ := hZ
  rw [single_two] at y
  rw [single_add_single] at z
  have he' := he.of_iso (Iso.refl X) y z
  refine exists_powerTower_of_eigenvalues (h.hasThreeSummandSquare (by omega)) P hγ
    (fun h0 => h.eigenvalue_ne hM he' ?_) he' ?_
  · have := P.q.ne_zero
    field_simp
    linear_combination γ * h0
  · have hγ' : γ' ≠ 0 := fun h0 => by simp [h0] at h4'
    rwa [Param.sq_mul_loop_eq hγ' (fun h0 => hP'.ne_one (by omega) ?_) ha hb hc]
    rw [sq, mul_eq_one_iff_eq_inv₀ P'.q.ne_zero]
    exact sub_eq_zero.1 h0

end TubaWenzl
