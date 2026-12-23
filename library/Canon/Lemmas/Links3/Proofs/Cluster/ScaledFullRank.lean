import Canon.Bridge.Proofs.Cluster.ThetaBases.Step
import Canon.Lemmas.Cluster.HomogeneousLaurent
import Canon.Published3.Cluster.InjectiveFixedData
import Canon.Published3.Cluster.PrincipalWeight

/-!
# Exchange matrices of full rank and weights of Laurent monomials

The proofs ask the conditions on the fixed data of a seed of its matrix in the coordinates of the
walls, and write the weight of a Laurent monomial with principal coefficients as a sum.

## Main results

* `Published3.Links.isScaledFullRank_iff`
* `Published3.Links.exponentWeight_eq`
-/

namespace Published3.Links

open _root_.Cluster

/-- The condition in the coordinates of the walls is the condition on the exchange matrix. -/
theorem isScaledFullRank_iff {ι : Type*} [Fintype ι] {ex : Finset ι} (d : ι → ℕ+)
    (b : Matrix ι ex ℤ) : IsScaledFullRank d b ↔ Cluster.IsInjectiveExchangeMatrix d b := by
  obtain ⟨L, hL⟩ : ∃ L : ι → ℤ, ∀ i, L i = (multiplierLcm d / d i : ℕ) := ⟨_, fun _ => rfl⟩
  have hD (i : ι) : (d i : ℕ) * L i = (multiplierLcm d : ℤ) := by
    have h : (d i : ℕ) ∣ multiplierLcm d := Finset.dvd_lcm (Finset.mem_univ i)
    rw [hL, ← Nat.cast_mul, Nat.mul_div_cancel' h]
  have hD0 : (multiplierLcm d : ℤ) ≠ 0 := by simp [multiplierLcm, Finset.lcm_eq_zero_iff]
  have hL0 (i : ι) : L i ≠ 0 := fun h => hD0 (by rw [← hD i, h, mul_zero])
  have hd0 (i : ι) : ((d i : ℕ) : ℤ) ≠ 0 := by simp
  have hb (i : ι) (j : ex) : scaledMatrix d b i j = L i * b i j := (hL i).symm ▸ rfl
  have hskew (i j : ex) : scaledMatrix d b i j = -scaledMatrix d b j i ↔
      (d j : ℕ) * b i j = -((d i : ℕ) * b j i) := by
    rw [hb, hb]
    constructor <;> intro h
    · refine mul_left_cancel₀ hD0 ?_
      linear_combination (d i * d j : ℤ) * h - (d j * b i j) * hD i - (d i * b j i) * hD j
    · refine mul_left_cancel₀ (mul_ne_zero (hd0 i) (hd0 j)) ?_
      linear_combination (multiplierLcm d : ℤ) * h + (d j * b i j) * hD i + (d i * b j i) * hD j
  have hmul (i : ι) (j : ex) : (multiplierLcm d : ℤ) ∣ (d j : ℕ) * scaledMatrix d b i j ↔
      ((d i : ℕ) : ℤ) ∣ (d j : ℕ) * b i j := by
    rw [← hD i, hb, mul_left_comm, mul_comm ((d i : ℕ) : ℤ), mul_dvd_mul_iff_left (hL0 i)]
  have hinj : Function.Injective (scaledMatrix d b).mulVec ↔ Function.Injective b.mulVec := by
    refine forall₂_congr fun v w => ?_
    simp only [funext_iff, scaledMatrix_mulVec, dualBasisPoint, ← hL, mul_right_inj' (hL0 _)]
  exact ⟨fun h => ⟨fun i j => (hskew i j).1 (h.skew i j),
      fun i j => (hmul i j).1 (h.multipliers i j).2, hinj.1 h.injective⟩,
    fun h => ⟨fun i j => (hskew i j).2 (h.skew i j), fun i j =>
      ⟨⟨b i j, by rw [hb, ← mul_assoc, hD]⟩, (hmul i j).2 (h.integral i j)⟩, hinj.2 h.injective⟩⟩

/-- The degree of a Laurent monomial is its weight. -/
theorem exponentWeight_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (ε : Matrix κ κ ℤ)
    (p : κ ⊕ κ → ℤ) : exponentWeight ε p = Cluster.principalMonomialWeight ε p :=
  (Fintype.linearCombination_apply ℤ (principalWeight ε) p).symm

end Published3.Links
