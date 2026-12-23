/-
Bases in which a real symmetric bilinear form is diagonal with given signs.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Bases with given signs

By Sylvester's law a symmetric bilinear form on a real vector space is diagonal in a suitable basis,
with the values `-1`, `0` and `1`.  These may come in any order.

## Main results

* `exists_perm_of_ncard_eq`: sign functions with as many values `-1` and `0` differ by a
  permutation.
* `LinearMap.BilinForm.exists_basis_signs`: **Sylvester's law**, with the signs in a given order.
-/

open QuadraticMap Module Set

/-- Sign functions with as many values `-1` and `0` differ by a permutation. -/
theorem exists_perm_of_ncard_eq {α : Type*} [Finite α] {f g : α → SignType}
    (hneg : {a | f a = -1}.ncard = {a | g a = -1}.ncard)
    (hzero : {a | f a = 0}.ncard = {a | g a = 0}.ncard) :
    ∃ e : Equiv.Perm α, ∀ a, g (e a) = f a := by
  have hsum : ∀ h : α → SignType, {a | h a = 1}.ncard =
      Nat.card α - ({a | h a = -1}.ncard + {a | h a = 0}.ncard) := fun h => by
    rw [← ncard_union_eq (disjoint_left.2 fun a h1 h2 => by
      simp only [mem_ofPred_eq] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)), ← ncard_compl]
    congr 1
    ext a
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union]
    generalize h a = s
    revert s
    decide
  have key : ∀ c : SignType, Nonempty ({a // f a = c} ≃ {a // g a = c}) := fun c =>
    Finite.card_eq.1 (show {a | f a = c}.ncard = {a | g a = c}.ncard by
      rcases c with _ | _ | _
      · exact hzero
      · exact hneg
      · exact (hsum f).trans (by rw [hneg, hzero, ← hsum g]; rfl))
  exact ⟨Equiv.ofFiberEquiv fun c => (key c).some, fun a => Equiv.ofFiberEquiv_map _ a⟩

namespace LinearMap.BilinForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Sylvester's law, with the signs in a given order.** -/
theorem exists_basis_signs {B : LinearMap.BilinForm ℝ E} (hB : B.IsSymm)
    {t : Fin (finrank ℝ E) → SignType} (hneg : {i | t i = -1}.ncard = sigNeg B.toQuadraticMap)
    (hzero : {i | t i = 0}.ncard = finrank ℝ (LinearMap.ker B)) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i j, B (b i) (b j) = if i = j then (t i : ℝ) else 0 := by
  obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_signType_weighted_sum_squared B.toQuadraticMap
  have hassoc : QuadraticMap.associated B.toQuadraticMap = B :=
    QuadraticMap.associated_left_inverse ℝ hB.eq
  have hwneg : {i | w i = -1}.ncard = sigNeg B.toQuadraticMap := by
    rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩]
    congr 1
    ext i
    simp only [mem_ofPred_eq]
    rcases w i with _ | _ | _ <;> simp
  have hwzero : {i | w i = 0}.ncard = finrank ℝ (LinearMap.ker B) := by
    rw [← hassoc, ← QuadraticMap.radical_eq_ker_associated,
      QuadraticMap.Equivalent.rank_radical_eq ⟨e⟩, QuadraticForm.radical_weightedSumSquares,
      Pi.dim_spanSubset]
    congr 1
    ext i
    simp only [mem_ofPred_eq]
    rcases w i with _ | _ | _ <;> simp
  obtain ⟨σ, hσ⟩ := exists_perm_of_ncard_eq (hneg.trans hwneg.symm) (hzero.trans hwzero.symm)
  let b : Basis (Fin (finrank ℝ E)) ℝ E :=
    ((Pi.basisFun ℝ _).map e.symm.toLinearEquiv).reindex σ.symm
  have hb : ∀ i, e (b i) = Pi.single (σ i) 1 := fun i => by
    simp [b]
  have hQ : ∀ x, B x x = ∑ i, (w i : ℝ) * (e x i * e x i) := fun x => by
    have h := e.map_app x
    rw [weightedSumSquares_apply] at h
    simpa using h.symm
  have hB' : ∀ x y, B x y = ∑ i, (w i : ℝ) * (e x i * e y i) := fun x y => by
    have h := hQ (x + y)
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hQ x, hQ y,
      show B y x = B x y from (hB.eq x y).symm] at h
    have h2 : ∑ i, (w i : ℝ) * ((e x + e y) i * (e x + e y) i) = ∑ i, (w i : ℝ) * (e x i * e x i) +
        2 * ∑ i, (w i : ℝ) * (e x i * e y i) + ∑ i, (w i : ℝ) * (e y i * e y i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
    linarith
  refine ⟨b, fun i j => ?_⟩
  rw [hB', hb, hb]
  by_cases h : i = j
  · subst h
    simp [hσ, Pi.single_apply]
  · have h' : σ j ≠ σ i := fun h' => h (σ.injective h').symm
    simp [Pi.single_apply, h, h']

end LinearMap.BilinForm
