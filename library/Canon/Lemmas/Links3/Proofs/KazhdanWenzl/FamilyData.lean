import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Classical
import Canon.Lemmas.Links3.Proofs.KazhdanWenzl.BraidingParameters
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The eigenvalues and the loop value of a family of braided categories

A category labelled by Young diagrams belongs to the family `r = ε q ^ n` with the root `γ` exactly
when the object of one box has the official parameters `q` and `r` with the root `γ⁻¹`, and the
scalar of its self-duality is `γ² (1 + ε [n])`.
-/

open CategoryTheory TubaWenzl TensorCat

namespace Published3.Links.FamilyData

universe v u

/-- The two quantum integers agree. -/
theorem qInt_eq {k : Type u} [Field k] (q : kˣ) (n : ℕ) :
    TubaWenzl.qInt q n = QuantumGroup.qInt q n := by
  induction n with
  | zero => simp [TubaWenzl.qInt]
  | succ n ih =>
    rw [TubaWenzl.qInt, ih, Nat.cast_succ, QuantumGroup.qInt_add_one', add_comm]
    simp

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- **The data of the family are the official parameters**, for every fourth root of unity `γ`. -/
theorem hasFamilyData_iff (ε : ℂ) (n : ℕ) (X : YoungDiagram → C) (q : ℂˣ) {γ : ℂ}
    (hγ : γ ^ 4 = 1) :
    TubaWenzl.HasFamilyData ε n X q γ ↔
      Published3.TubaWenzl.HasParameters (X oneBox) (X twoRow) (X twoCol) (q : ℂ)
          (ε * (q : ℂ) ^ n) γ⁻¹ ∧
        IsSelfDualityScalar ℂ (X oneBox) (γ ^ 2 * (1 + ε * QuantumGroup.qInt q n)) := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    norm_num at hγ
  have h1 : γ⁻¹ ^ 4 = 1 := by rw [inv_pow, hγ, inv_one]
  rw [TubaWenzl.HasFamilyData, HasEigenvalues, Published3.TubaWenzl.HasParameters, neg_mul_comm,
    BraidingParameters.eq_smul_iff h0, BraidingParameters.eq_smul_iff h0,
    BraidingParameters.eq_smul_iff h0, qInt_eq]
  exact and_congr_left' (and_iff_right h1).symm

end Published3.Links.FamilyData
