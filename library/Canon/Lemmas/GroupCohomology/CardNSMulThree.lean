/-
The order of a finite group kills its third cohomology.
-/
import Canon.Lemmas.CategoricalGroup.ObstructionClass

/-!
# The order of a finite group kills its third cohomology

* `groupCohomology.card_nsmul_three_eq_zero`: `|G| • x = 0` for `x ∈ H³(G, A)`.
* `groupCohomology.three_eq_zero_of_coprime`: if also `m` kills `A` and is coprime to `|G|`,
  then `H³(G, A) = 0`.
-/

noncomputable section

universe u

namespace groupCohomology

open CategoryTheory

variable {G : Type u} [Group G] {A : Rep.{u} (ULift.{u} ℤ) G}

section Contract

variable (a b c d : G)

private theorem contractNth_zero :
    Fin.contractNth (0 : Fin 4) (· * ·) ![a, b, c, d] = ![a * b, c, d] :=
  funext fun i => by fin_cases i <;> rfl

private theorem contractNth_one :
    Fin.contractNth (1 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b * c, d] :=
  funext fun i => by fin_cases i <;> rfl

private theorem contractNth_two :
    Fin.contractNth (2 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c * d] :=
  funext fun i => by fin_cases i <;> rfl

private theorem contractNth_three :
    Fin.contractNth (3 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c] :=
  funext fun i => by fin_cases i <;> rfl

variable (p : Fin 3 → G)

private theorem contract₀ : Fin.contractNth (0 : Fin 3) (· * ·) p = ![p 0 * p 1, p 2] :=
  funext fun i => by fin_cases i <;> rfl

private theorem contract₁ : Fin.contractNth (1 : Fin 3) (· * ·) p = ![p 0, p 1 * p 2] :=
  funext fun i => by fin_cases i <;> rfl

private theorem contract₂ : Fin.contractNth (2 : Fin 3) (· * ·) p = ![p 0, p 1] :=
  funext fun i => by fin_cases i <;> rfl

end Contract

/-- **The order of the group kills `H³`**: a cocycle multiplied by the order is the coboundary
of minus its sum over the last variable. -/
theorem card_nsmul_three_eq_zero [Fintype G] (x : groupCohomology A 3) :
    Fintype.card G • x = 0 := by
  induction x using groupCohomology_induction_on with | _ z => ?_
  have hd : inhomogeneousCochains.d A 3 (iCocycles A 3 z) = 0 := by
    have h := ConcreteCategory.congr_hom ((inhomogeneousCochains A).iCycles_d 3 4) z
    rw [inhomogeneousCochains.d_def] at h
    exact h
  have hz : cocyclesMk (iCocycles A 3 z) hd = z :=
    (ModuleCat.mono_iff_injective (iCocycles A 3)).1 inferInstance (iCocycles_mk _ _)
  let f : (Fin 3 → G) → A := iCocycles A 3 z
  have hf : inhomogeneousCochains.d A 3 (Fintype.card G • f) = 0 := by
    rw [map_nsmul, hd, smul_zero]
  have hz' : Fintype.card G • z = cocyclesMk (Fintype.card G • f) hf :=
    (ModuleCat.mono_iff_injective (iCocycles A 3)).1 inferInstance (by
      rw [map_nsmul, iCocycles_mk])
  have h0 : (0 : cocycles A 3) = cocyclesMk 0 (map_zero _) :=
    (ModuleCat.mono_iff_injective (iCocycles A 3)).1 inferInstance (by
      rw [map_zero, iCocycles_mk])
  rw [← map_nsmul, hz', ← map_zero (π A 3).hom]
  change π A 3 _ = π A 3 0
  rw [h0, IsCategoricalGroup.π_cocyclesMk_eq hf (map_zero _), sub_zero]
  refine ⟨-fun p => ∑ l : G, f ![p 0, p 1, l], funext fun p => ?_⟩
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three]
  have key : ∀ l : G, A.ρ (p 0) (f ![p 1, p 2, l]) + (-f ![p 0 * p 1, p 2, l] +
      f ![p 0, p 1 * p 2, l] + -f ![p 0, p 1, p 2 * l] + f ![p 0, p 1, p 2]) = 0 := fun l => by
    have h := congrFun hd ![p 0, p 1, p 2, l]
    rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_four] at h
    simp only [contractNth_zero, contractNth_one, contractNth_two, contractNth_three,
      Fin.val_zero, Fin.val_one, Fin.val_two] at h
    change A.ρ (p 0) (f fun i => ![p 1, p 2, l] i) + _ = (0 : A) at h
    norm_num at h
    erw [one_smul, one_smul, one_smul, one_smul] at h
    exact h
  have sumkey := Finset.sum_eq_zero (s := Finset.univ) fun l _ => key l
  have reidx : ∑ l, f ![p 0, p 1, p 2 * l] = ∑ l, f ![p 0, p 1, l] :=
    Fintype.sum_equiv (Equiv.mulLeft (p 2)) _ _ fun _ => rfl
  simp only [Finset.sum_add_distrib, ← map_sum, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, reidx] at sumkey
  have hp : p = ![p 0, p 1, p 2] := funext fun i => by fin_cases i <;> rfl
  rw [contract₀, contract₁, contract₂]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  erw [one_smul, one_smul, one_smul]
  rw [hp, ← sub_eq_zero, ← neg_eq_zero]
  refine Eq.trans ?_ sumkey
  rw [map_sum]
  simp
  abel

/-- **A coprime pair kills `H³`.** -/
theorem three_eq_zero_of_coprime [Fintype G] {m : ℕ} (hA : ∀ a : A, m • a = 0)
    (hm : (Fintype.card G).Coprime m) (x : groupCohomology A 3) : x = 0 := by
  have h₁ : m • x = 0 := by
    induction x using groupCohomology_induction_on with | _ z => ?_
    have hz : m • z = 0 := (ModuleCat.mono_iff_injective (iCocycles A 3)).1 inferInstance (by
      rw [map_nsmul, map_zero]
      exact funext fun v => hA _)
    rw [← map_nsmul, hz, map_zero]
  have h := Nat.Coprime.gcd_eq_one hm
  have h₂ := card_nsmul_three_eq_zero x
  rw [← one_nsmul x, ← h]
  exact gcd_nsmul_eq_zero.2 ⟨h₂, h₁⟩

end groupCohomology

end
