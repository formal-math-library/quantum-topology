/-
The Cartan data of the types B, C and D are those of simple Lie algebras.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumInvariant.WeightForm

/-!
# The simple Lie algebras of the types `B`, `C` and `D`

* `ClassicalSeries.exists_isSimple`: there is a normalised Cartan datum with the Cartan matrix of
  `𝔰𝔬_{2n+1}`, `𝔰𝔭_{2n}`, or `𝔰𝔬_{2n}` with `n ≥ 3`.
-/

open Matrix QuantumGroup

namespace ClassicalSeries

variable {S : ClassicalSeries} {n : ℕ}

private theorem joined_B {n : ℕ} (j : Fin n) (hj : 0 < j.val) :
    ∃ i < j, CartanMatrix.B n i j ≠ 0 ∧ CartanMatrix.B n j i ≠ 0 := by
  refine ⟨⟨j.val - 1, by omega⟩, Fin.lt_def.2 (by simp only; omega), ?_, ?_⟩ <;>
  · rw [CartanMatrix.B, Matrix.of_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega

private theorem joined_C {n : ℕ} (j : Fin n) (hj : 0 < j.val) :
    ∃ i < j, CartanMatrix.C n i j ≠ 0 ∧ CartanMatrix.C n j i ≠ 0 := by
  refine ⟨⟨j.val - 1, by omega⟩, Fin.lt_def.2 (by simp only; omega), ?_, ?_⟩ <;>
  · rw [CartanMatrix.C, Matrix.of_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega

private theorem joined_D {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (hj : 0 < j.val) :
    ∃ i < j, CartanMatrix.D n i j ≠ 0 ∧ CartanMatrix.D n j i ≠ 0 := by
  refine ⟨⟨if j.val + 1 = n then j.val - 2 else j.val - 1, by split_ifs <;> omega⟩,
    Fin.lt_def.2 (by simp only; split_ifs <;> omega), ?_, ?_⟩ <;>
  · rw [CartanMatrix.D, Matrix.of_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega

/-- Every node but the first is joined to an earlier one. -/
private theorem exists_lt_joined (hS : S ≠ A) (hD : S = D → 3 ≤ n) (j : Fin (S.rank n))
    (hj : 0 < j.val) :
    ∃ i < j, (S.cartanDatum n).cartan i j ≠ 0 ∧ (S.cartanDatum n).cartan j i ≠ 0 := by
  rcases S with _ | _ | _
  · exact absurd rfl hS
  · rename_i o
    cases o
    · exact joined_D (hD rfl) j hj
    · obtain ⟨i, hi, h, h'⟩ := joined_B j hj
      exact ⟨i, hi, h', h⟩
  · obtain ⟨i, hi, h, h'⟩ := joined_C j hj
    exact ⟨i, hi, h', h⟩

/-- The Cartan data of the types `B`, `C` and `D` are indecomposable. -/
theorem isIndecomposable_cartanDatum (hS : S ≠ A) (hn : S.minParam ≤ n) (hD : S = D → 3 ≤ n) :
    (S.cartanDatum n).IsIndecomposable := by
  have h0 : 0 < S.rank n := by
    rcases S with _ | _ | _
    · exact absurd rfl hS
    · rename_i o
      cases o <;> simp only [minParam, rank] at * <;> omega
    · exact hn
  refine ⟨⟨⟨0, h0⟩⟩, fun T ⟨i, hi⟩ hT => Finset.eq_univ_of_forall fun j => ?_⟩
  have hstep : ∀ i ∈ T, ∀ j, (S.cartanDatum n).cartan i j ≠ 0 → j ∈ T := fun i hi j hij => by
    by_contra hj
    exact hij (hT i hi j hj)
  have hdown : ∀ m (i : Fin (S.rank n)), i.val = m → i ∈ T → (⟨0, h0⟩ : Fin (S.rank n)) ∈ T := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i him hi
      rcases Nat.eq_zero_or_pos i.val with h | h
      · rwa [show i = ⟨0, h0⟩ from Fin.ext h] at hi
      · obtain ⟨i', hlt, -, h'⟩ := exists_lt_joined hS hD i h
        exact ih i'.val (him ▸ hlt) i' rfl (hstep i hi i' h')
  have h0T := hdown _ i rfl hi
  have hup : ∀ m (i : Fin (S.rank n)), i.val = m → i ∈ T := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i him
      rcases Nat.eq_zero_or_pos i.val with h | h
      · rwa [show i = ⟨0, h0⟩ from Fin.ext h]
      · obtain ⟨i', hlt, h', -⟩ := exists_lt_joined hS hD i h
        exact hstep i' (ih i'.val (him ▸ hlt) i' rfl) i h'
  exact hup _ j rfl

/-- **The simple Lie algebras of the types `B`, `C` and `D`** have normalised Cartan data. -/
theorem exists_isSimple (hS : S ≠ A) (hn : S.minParam ≤ n) (hD : S = D → 3 ≤ n) :
    ∃ C : CartanDatum (Fin (S.rank n)), C.IsSimple ∧ C.cartan = (S.cartanDatum n).cartan := by
  have hI := isIndecomposable_cartanDatum hS hn hD
  rcases S with _ | _ | _
  · exact absurd rfl hS
  · rename_i o
    cases o
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := hD rfl; omega⟩
      exact ⟨_, ⟨CartanDatum.FiniteTypes.isFiniteType_typeD m, hI,
        ⟨0, by change 0 < m + 2; omega⟩, rfl⟩, rfl⟩
    · refine ⟨_, ⟨CartanDatum.FiniteTypes.isFiniteType_typeB n, hI,
        ⟨n - 1, Nat.sub_lt hn one_pos⟩, ?_⟩, rfl⟩
      exact if_pos (Nat.sub_add_cancel hn)
  · obtain rfl | h2 := eq_or_lt_of_le (show 1 ≤ n from hn)
    · have e : CartanMatrix.A 1 = (CartanMatrix.C 1).transpose := by decide
      exact ⟨CartanDatum.typeA 1, ⟨CartanDatum.isFiniteType_typeA 1,
        ⟨hI.1, fun T hT h => hI.2 T hT fun i hi j hj => (congrFun₂ e i j).symm.trans (h i hi j hj)⟩,
        ⟨0, one_pos⟩, rfl⟩, e⟩
    · refine ⟨_, ⟨CartanDatum.FiniteTypes.isFiniteType_typeC n, hI,
        ⟨0, by change 0 < n; omega⟩, ?_⟩, rfl⟩
      exact if_neg (by simp only; omega)

end ClassicalSeries
