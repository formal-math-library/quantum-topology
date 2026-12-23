/-
The power sums of the branch points near a fixed map, for all vectors.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.BranchProduct
import Canon.Lemmas.GromovWitten.VirtualClass.SidesThom

/-!
# Power sums of branch points on all vectors

The vectors at the vertices of a fixed map belong to stable maps when their residues are zero.  The
power sums of the branch points of these maps extend to all vectors.

## Main results

* `GromovWitten.VertexChart.exists_extension_sidePowerSum`
-/

open Set Topology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.VertexChart

attribute [local instance] nonzeroSeqAction

variable {a b m : ℕ} {g n r : Fin a ⊕ Fin b → ℕ}
  (X : ∀ v, VertexChart (g v) (n v) m (r v)) (hg : ∀ v, 2 < 2 * g v + n v) (hm : 0 < m)
  {q : ℕ} (hq : ∑ v, r v = q + 1)

/-- A power of a scalar with an integral exponent. -/
private theorem pow_mul_eq_zpow_smul {t : ℂˣ} {e : ℕ} {k : ℤ} (h : (e : ℤ) = k) (z : ℂ) :
    (t : ℂ) ^ e * z = t ^ k • z := by
  rw [← h, zpow_natCast, Units.smul_def, Units.val_pow_eq_pow_val, smul_eq_mul]

/-- **The power sums of the branch points extend to all vectors**, so that they move with the
weights. -/
theorem exists_extension_sidePowerSum :
    ∃ Q : C((∀ i, ((X (.inl i)).bundle.small (X _).weight_pos (hg _)).Total) ×
        (∀ i, ((X (.inr i)).bundle.small (X _).weight_pos (hg _)).Total),
          WeightVector fun i => m * FormSpace.chartWeight (leftNumber hq) i),
      (∀ y : SideZeros X hg hm, Q (fun i => y.1 (.inl i), fun i => y.1 (.inr i)) =
        sidePowerSum X hg hm hq y) ∧
      ∀ (t : Unit → ℂˣ) x, Q (fun i => Orbibundle.scale _ (t () : ℂ) (x.1 i),
        fun i => Orbibundle.scale _ (t () : ℂ)⁻¹ (x.2 i)) = t • Q x := by
  have : ∀ v, Nonempty (SmallModuli (g v) (n v)) := fun v => nonempty_smallModuli (hg v)
  obtain ⟨q₀, hq₀, hs₀⟩ := (Orbibundle.IsBranchDivisor.pi fun i =>
    (X (.inl i)).isBranchDivisor (hg _) hm).exists_extension hm
  obtain ⟨q₁, hq₁, hs₁⟩ := (Orbibundle.IsBranchDivisor.pi fun i =>
    (X (.inr i)).isBranchDivisor (hg _) hm).exists_extension hm
  let j := leftNumber hq
  have hr : ∑ i, r (.inl i) + ∑ i, r (.inr i) = q + 1 := (Fintype.sum_sum_type r).symm.trans hq
  have hj : (j : ℕ) = ∑ i, r (.inl i) := rfl
  have hl (i : Fin (q + 1)) (h : j.succAbove i < j) :
      (j : ℕ) - j.succAbove i - 1 < ∑ i, r (.inl i) := by omega
  have hr' (i : Fin (q + 1)) (h : ¬ j.succAbove i < j) :
      (j.succAbove i : ℕ) - j - 1 < ∑ i, r (.inr i) := by
    have h1 := Fin.succAbove_ne j i
    omega
  let Q : C((∀ i, ((X (.inl i)).bundle.small (X _).weight_pos (hg _)).Total) ×
      (∀ i, ((X (.inr i)).bundle.small (X _).weight_pos (hg _)).Total),
        WeightVector fun i => m * FormSpace.chartWeight j i) :=
    ⟨fun x i => if h : j.succAbove i < j then q₀ x.1 ⟨_, hl i h⟩ else q₁ x.2 ⟨_, hr' i h⟩, by
      refine continuous_pi fun i => ?_
      split_ifs
      · exact (continuous_apply _).comp (q₀.continuous.comp continuous_fst)
      · exact (continuous_apply _).comp (q₁.continuous.comp continuous_snd)⟩
  have hQ₀ (x i) (h : j.succAbove i < j) : Q x i = q₀ x.1 ⟨_, hl i h⟩ := dif_pos h
  have hQ₁ (x i) (h : ¬ j.succAbove i < j) : Q x i = q₁ x.2 ⟨_, hr' i h⟩ := dif_neg h
  have hlt (i) (h : ¬ j.succAbove i < j) : j < j.succAbove i :=
    lt_of_le_of_ne (not_lt.1 h) (Fin.succAbove_ne j i).symm
  refine ⟨Q, fun y => funext fun i => ?_, fun t x => funext fun i => ?_⟩
  · by_cases h : j.succAbove i < j
    · refine (hQ₀ _ i h).trans ((hq₀ _ (mem_zeros_pi .inl y) _).trans (Eq.trans ?_
        (if_pos h).symm))
      exact congrArg (powerSum · _) (Nat.sub_add_cancel (Nat.sub_pos_of_lt h))
    · refine (hQ₁ _ i h).trans ((hq₁ _ (mem_zeros_pi .inr y) _).trans (Eq.trans ?_
        (if_neg h).symm))
      exact congrArg (powerSum · _) (Nat.sub_add_cancel (Nat.sub_pos_of_lt (hlt i h)))
  · rw [WeightVector.smul_apply, FormSpace.chartWeight]
    by_cases h : j.succAbove i < j
    · refine (hQ₀ _ i h).trans ((congrFun (hs₀ (t ()) x.1) _).trans ?_)
      rw [hQ₀ _ i h]
      refine pow_mul_eq_zpow_smul ?_ _
      rw [Orbibundle.branchWeight, Nat.sub_add_cancel (Nat.sub_pos_of_lt h), Nat.cast_mul,
        Nat.cast_sub (Fin.lt_def.1 h).le]
    · refine (hQ₁ _ i h).trans ((congrFun (hs₁ (t ())⁻¹ x.2) _).trans ?_)
      rw [hQ₁ _ i h]
      refine (congrArg (· ^ _ * _) (Units.val_inv_eq_inv_val _).symm).trans
        ((pow_mul_eq_zpow_smul rfl _).trans ?_)
      rw [inv_zpow', Orbibundle.branchWeight, Nat.sub_add_cancel (Nat.sub_pos_of_lt (hlt i h)),
        Nat.cast_mul, Nat.cast_sub (Fin.lt_def.1 (hlt i h)).le, ← mul_neg, neg_sub]

end GromovWitten.VertexChart
