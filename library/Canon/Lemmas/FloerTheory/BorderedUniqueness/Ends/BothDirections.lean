/-
Morphisms with chord-free equivalences in both directions.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.MorphismQuotient

/-!
# Equivalences from both directions

A morphism from `N` to `X` whose chord-free part is an equivalence onto the generators of `X` in
the idempotents of `N` says nothing about an idempotent without generators of `N`.  A morphism
back with the same property says that `X` is acyclic there, so the two structures are homotopy
equivalent.  For `X = N` the identity is such a morphism.

## Main results

* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_of_both`: the criterion.
* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_idMatrix`: the identity qualifies.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.CurveClassification Matrix TorusAlgebra

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
  {N : TypeD G} {X : TypeD G'}

/-- The inclusion of the generators numbered by `σ`. -/
def inclusionMatrix {Y : Type*} (σ : Y → G) : Matrix Y G (ZMod 2) :=
  (1 : Matrix G G (ZMod 2)).submatrix σ id

omit [Fintype G'] [DecidableEq G'] in
/-- A product with the inclusion on the left picks rows. -/
theorem inclusionMatrix_mul {Y : Type*} (σ : Y → G) (A : Matrix G G' (ZMod 2)) :
    inclusionMatrix σ * A = A.submatrix σ id := by
  ext y x
  simp [inclusionMatrix, Matrix.mul_apply, Matrix.one_apply]

/-- Forgetting the Reeb elements of the identity. -/
theorem unitMatrix_idMatrix : unitMatrix N.idem N.idMatrix = 1 := by
  ext x y
  simp only [unitMatrix, TypeD.idMatrix, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    have key : ∀ i : ZMod 2, (if i = 0 then e₀ (ι i) else e₁ (ι i)) = 1 := by decide
    simpa using key _
  · simp only [if_neg h]
    split_ifs <;> rfl

/-- **The identity.** -/
theorem isMatrixEquivalence_idMatrix {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : Y ≃ G)
    {s : G → ZMod 2} {t : Y → ZMod 2} (hs : ∀ x, s x = N.idem x)
    (ht : ∀ y, t y = N.idem (σ y)) :
    IsMatrixEquivalence s (unitMatrix N.idem N.δ) t ((unitMatrix N.idem N.δ).submatrix σ σ)
      (unitMatrixOn σ N.idMatrix N.idem) := by
  have hc : IsIdemCompatible s t ((1 : Matrix G G (ZMod 2)).submatrix id σ) := fun x y h => by
    rw [submatrix_apply, id_eq, Matrix.one_apply_ne]
    exact fun e => h ((hs x).trans (e ▸ (ht y).symm))
  have hc' : IsIdemCompatible t s ((1 : Matrix G G (ZMod 2)).submatrix σ id) := fun y x h => by
    rw [submatrix_apply, id_eq, Matrix.one_apply_ne]
    exact fun e => h ((ht y).trans (e ▸ (hs _).symm))
  rw [unitMatrixOn, unitMatrix_idMatrix]
  refine ⟨hc, ?_, (1 : Matrix G G (ZMod 2)).submatrix σ id, 0, 0, hc', fun _ _ _ => rfl,
    fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    show ∑ j, unitMatrix N.idem N.δ x j * (1 : Matrix G G (ZMod 2)) j (σ y) =
      ∑ j, (1 : Matrix G G (ZMod 2)) x (σ j) * unitMatrix N.idem N.δ (σ j) (σ y)
    rw [σ.sum_comp fun z => (1 : Matrix G G (ZMod 2)) x z * unitMatrix N.idem N.δ z (σ y)]
    simp [Matrix.one_apply]
  · ext y x
    rw [Matrix.mul_apply, Matrix.mul_apply]
    show ∑ j, unitMatrix N.idem N.δ (σ y) (σ j) * (1 : Matrix G G (ZMod 2)) (σ j) x =
      ∑ j, (1 : Matrix G G (ZMod 2)) (σ y) j * unitMatrix N.idem N.δ j x
    rw [σ.sum_comp fun z => unitMatrix N.idem N.δ (σ y) z * (1 : Matrix G G (ZMod 2)) z x]
    simp [Matrix.one_apply]
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero, ← submatrix_mul _ _ _ _ _ σ.bijective,
      Matrix.mul_one, submatrix_id_id]
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one, submatrix_one_equiv]

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {σ : Y → G'}
  {Y' : Type*} [Fintype Y'] [DecidableEq Y'] {τ : Y' → G}

/-- **Homotopy equivalence from both directions.** -/
theorem isHomotopyEquivalent_of_both {c : Matrix G G' TorusAlgebra} (hc : N.IsCompatible X c)
    (hcyc : N.δ * c = c * X.δ) (hrange : ∀ y', (∃ x, N.idem x = X.idem y') → y' ∈ Set.range σ)
    (hσ' : ∀ y, ∃ x, N.idem x = X.idem (σ y)) (hσ : Function.Injective σ)
    (hM : IsMatrixEquivalence N.idem (unitMatrix N.idem N.δ) (X.idem ∘ σ)
      ((unitMatrix X.idem X.δ).submatrix σ σ) (unitMatrixOn σ c N.idem))
    {c' : Matrix G' G TorusAlgebra}
    (hM' : IsMatrixEquivalence X.idem (unitMatrix X.idem X.δ) (N.idem ∘ τ)
      ((unitMatrix N.idem N.δ).submatrix τ τ) (unitMatrixOn τ c' X.idem)) :
    N.IsHomotopyEquivalent X := by
  classical
  refine isHomotopyEquivalent_of_unitMatrix hc hcyc ?_
  obtain ⟨hm, cm, K, h, k, hK, hh, hk, cK, e₁, e₂⟩ := hM
  obtain ⟨hm', -, K', h', k', hK', hh', -, -, e₁', -⟩ := hM'
  set dN := unitMatrix N.idem N.δ
  set dX := unitMatrix X.idem X.δ
  set C := unitMatrix N.idem c
  set E := inclusionMatrix σ
  set W : G' → ZMod 2 := fun y' => if ∃ x, N.idem x = X.idem y' then 0 else 1 with hW
  -- matrices that respect idempotents commute with the projection off the idempotents of `N`
  have hdX : IsIdemCompatible X.idem X.idem dX := isIdemCompatible_unitMatrix isCompatible_δ
  have hcommute : ∀ y z, W y * dX y z = dX y z * W z := fun y z => by
    by_cases hyz : X.idem y = X.idem z
    · rw [hW]
      simp only [hyz]
      exact mul_comm _ _
    · rw [hdX y z hyz, mul_zero, zero_mul]
  have hW1 : ∀ y, W y = 0 ∨ W y = 1 := fun y => by
    by_cases hy : ∃ x, N.idem x = X.idem y
    · exact Or.inl (by simp [hW, hy])
    · exact Or.inr (by simp [hW, hy])
  -- `X` is acyclic off them
  have hacyclic : ∀ y z, W y * (1 : Matrix G' G' (ZMod 2)) y z =
      W y * (dX * h' + h' * dX) y z := fun y z => by
    rcases hW1 y with hy | hy
    · simp [hy]
    · have hout : ∀ w, unitMatrixOn τ c' X.idem y w = 0 := fun w => by
        refine hm' y w fun hyw => ?_
        have : ∃ x, N.idem x = X.idem y := ⟨τ w, hyw.symm⟩
        simp [hW, this] at hy
      have e := congrFun (congrFun e₁' y) z
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun w _ => by rw [hout, zero_mul]] at e
      simp only [Matrix.add_apply] at e
      rw [add_assoc] at e
      rw [hy, one_mul, one_mul, CharTwo.add_eq_zero.1 e.symm, Matrix.add_apply]
  set F : Matrix G' G' (ZMod 2) := Matrix.diagonal W
  set D : Matrix G' G' (ZMod 2) := Matrix.diagonal fun y => 1 + W y
  have hED : Eᵀ * E = D := by
    ext y z
    simp only [E, inclusionMatrix, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      Matrix.one_apply, D, Matrix.diagonal_apply]
    by_cases hyz : y = z
    · subst hyz
      by_cases hy : ∃ x, N.idem x = X.idem y
      · obtain ⟨w, rfl⟩ := hrange y hy
        rw [Finset.sum_eq_single w (fun w' _ hne => by simp [hσ.ne hne]) (by simp)]
        simp [hW, hy]
      · rw [Finset.sum_eq_zero fun w _ => by
            rw [if_neg fun e : σ w = y => hy (e ▸ hσ' w), zero_mul]]
        simp [hW, hy, CharTwo.add_self_eq_zero]
    · rw [if_neg hyz]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases h1 : σ w = y
      · simp [show σ w ≠ z from fun e => hyz (h1.symm.trans e)]
      · simp [h1]
  have hEE : E * Eᵀ = 1 := by
    rw [inclusionMatrix_mul]
    ext y z
    simp [E, inclusionMatrix, Matrix.one_apply, hσ.eq_iff]
  have hdD : dX * D = D * dX := by
    ext y z
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_add, mul_one, add_mul, one_mul,
      hcommute y z]
  have hC : unitMatrixOn σ c N.idem = C * Eᵀ := by
    ext x y
    simp [E, inclusionMatrix, unitMatrixOn, Matrix.mul_apply, Matrix.one_apply, C]
  have hdR : dX.submatrix σ σ = E * dX * Eᵀ := by
    ext y z
    simp [E, inclusionMatrix, Matrix.mul_apply, Matrix.one_apply]
  have hCD : C * D = C := by
    ext x y
    simp only [D, Matrix.mul_diagonal]
    by_cases hxy : N.idem x = X.idem y
    · simp [hW, show ∃ x, N.idem x = X.idem y from ⟨x, hxy⟩]
    · rw [show C x y = 0 from isIdemCompatible_unitMatrix hc x y hxy, zero_mul]
  rw [hC] at cm e₁ e₂
  rw [hdR] at cm e₂ cK
  have hE : IsIdemCompatible (X.idem ∘ σ) X.idem E := fun y z hne => by
    simp only [E, inclusionMatrix, submatrix_apply]
    exact Matrix.one_apply_ne fun e => hne (congrArg X.idem e)
  have hE' : IsIdemCompatible X.idem (X.idem ∘ σ) Eᵀ := fun y z hne => hE z y (Ne.symm hne)
  have hF : IsIdemCompatible X.idem X.idem F := fun y z hne =>
    Matrix.diagonal_apply_ne _ fun e => hne (congrArg X.idem e)
  refine ⟨isIdemCompatible_unitMatrix hc, ?_, Eᵀ * K, h, Eᵀ * k * E + F * h', hE'.mul hK, hh,
    fun y z hne => ?_, ?_, ?_, ?_⟩
  · calc dN * C = dN * (C * Eᵀ) * E := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hED, hCD]
      _ = C * Eᵀ * (E * dX * Eᵀ) * E := by rw [cm]
      _ = C * D * (dX * D) := by rw [← hED]; simp only [Matrix.mul_assoc]
      _ = C * dX := by rw [hCD, hdD, ← Matrix.mul_assoc, hCD]
  · rw [Matrix.add_apply, ((hE'.mul hk).mul hE) y z hne, (hF.mul hh') y z hne, add_zero]
  · calc dX * (Eᵀ * K) = dX * D * (Eᵀ * K) := by
          rw [Matrix.mul_assoc, ← hED, Matrix.mul_assoc, ← Matrix.mul_assoc E Eᵀ, hEE,
            Matrix.one_mul]
      _ = Eᵀ * (E * dX * Eᵀ * K) := by rw [hdD, ← hED]; simp only [Matrix.mul_assoc]
      _ = Eᵀ * K * dN := by rw [cK, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc C, e₁]
  · have hFd : F * dX = dX * F := by
      ext y z
      simp only [F, Matrix.mul_diagonal, Matrix.diagonal_mul, hcommute y z]
    have hFh : F * (dX * h' + h' * dX) = F := by
      ext y z
      rw [Matrix.diagonal_mul, ← hacyclic y z, ← Matrix.diagonal_mul, Matrix.mul_one]
    have hsum : D + F = 1 := by
      ext y z
      simp only [D, F, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [add_zero]
    calc Eᵀ * K * C = Eᵀ * (K * (C * Eᵀ)) * E := by
          simp only [Matrix.mul_assoc, hED, hCD]
      _ = Eᵀ * E + D * dX * (Eᵀ * k * E) + Eᵀ * k * E * (dX * D) := by
          rw [e₂, ← hED]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = D + dX * (Eᵀ * k * E) + Eᵀ * k * E * dX := by
          have l : D * Eᵀ = Eᵀ := by rw [← hED, Matrix.mul_assoc, hEE, Matrix.mul_one]
          have r : E * D = E := by rw [← hED, ← Matrix.mul_assoc, hEE, Matrix.one_mul]
          rw [hED, ← hdD, Matrix.mul_assoc dX D, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D Eᵀ, l,
            hdD, ← Matrix.mul_assoc (Eᵀ * k * E) D, Matrix.mul_assoc (Eᵀ * k) E D, r]
      _ = 1 + dX * (Eᵀ * k * E + F * h') + (Eᵀ * k * E + F * h') * dX := by
          rw [← hsum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc F h' dX,
            ← Matrix.mul_assoc dX F h', ← hFd, Matrix.mul_assoc F dX h']
          have : F + (F * (dX * h') + F * (h' * dX)) = 0 := by
            rw [← Matrix.mul_add, hFh]
            exact Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _
          calc D + dX * (Eᵀ * k * E) + Eᵀ * k * E * dX
              = D + dX * (Eᵀ * k * E) + Eᵀ * k * E * dX +
                (F + (F * (dX * h') + F * (h' * dX))) := by rw [this, add_zero]
            _ = _ := by abel

end FloerTheory.BorderedUniqueness

end
