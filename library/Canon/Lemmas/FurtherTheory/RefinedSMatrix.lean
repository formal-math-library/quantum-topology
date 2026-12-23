/-
The matrices S and T of refined Chern–Simons theory at every level: conjugations and relations.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Clauses

/-!
# The matrices `S` and `T` at every level

At every level `k` and parameter `β` the matrix `S` is a multiple of the Fourier transform.  So its
square is a multiple of the inversion of the variables, and conjugation by `S` is the automorphism
`σ = τ₊ τ₋⁻¹ τ₊`.  An operator that commutes with the whole action is a scalar, so `S` and `T`
satisfy the relation of `SL(2, ℤ)` up to a factor.

## Main results

* `FurtherTheory.RefinedSMatrix.exists_sq_eq_smul`: the square of `S`.
* `FurtherTheory.RefinedSMatrix.exists_unit_conj`: the conjugation by `S`.
* `FurtherTheory.RefinedSMatrix.eq_smul_one_of_commute`: the operators that commute with the action.
* `FurtherTheory.RefinedSMatrix.exists_braid_eq_smul`: the relation of `S` and `T`.
-/

noncomputable section

namespace FurtherTheory.RefinedSMatrix

open DAHA.TypeA

variable {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- **The square of `S` is a multiple of the inversion of the variables**, at every level. -/
theorem exists_sq_eq_smul (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f g : symmetricLaurent ℂ n,
      (g : Laurent ℂ n) = invertVars (f : Laurent ℂ n) →
        refinedS hL hb (refinedS hL hb (Submodule.Quotient.mk f)) =
          c • Submodule.Quotient.mk g := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨S, a, F, hS, hF, hSF, -⟩ := exists_refinedS_unit hb hL hE
  have hq := hL.isPrimitiveRoot_sq
  have hlt := hL.lt_order
  set C := fourierConstant (r ^ 2) v β E
  have hF2 : ∀ f g : symmetricLaurent ℂ n, (g : Laurent ℂ n) = invertVars (f : Laurent ℂ n) →
      F (F (Submodule.Quotient.mk f)) = C • Submodule.Quotient.mk g := fun f g hg => by
    obtain ⟨f₁, hf₁, h₁⟩ := hF f
    obtain ⟨f₂, hf₂, h₂⟩ := hF f₁
    rw [h₁, h₂, ← Submodule.Quotient.mk_smul, torusMk_eq_iff hL.beta_pos hlt hq hL.sq_root hE]
    have h := fourierMap_fourierMap hL.beta_pos hlt hq hL.sq_root hE (sq r).symm
      (mem_symmetricLaurent.1 f.2)
    rw [hf₂, hf₁, Subalgebra.coe_smul, hg]
    exact h
  have ha : a ≠ 0 := fun h0 => by
    have h1 : S.val = 0 := by rw [hSF, h0, zero_smul]
    have h2 : (b ⟨⊥, hb.bot_mem⟩) = 0 := by
      have := LinearMap.congr_fun (Units.inv_mul S) (b ⟨⊥, hb.bot_mem⟩)
      rw [h1, mul_zero] at this
      exact this.symm
    exact b.ne_zero _ h2
  refine ⟨a * a * C, mul_ne_zero (mul_ne_zero ha ha)
    (fourierConstant_ne_zero hL.beta_pos hlt hq hL.sq_root hE), fun f g hg => ?_⟩
  rw [← hS, hSF, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hF2 f g hg, smul_smul,
    smul_smul, mul_assoc]

/-- **Conjugation by `S` is `σ = τ₊ τ₋⁻¹ τ₊`**, at every level. -/
theorem exists_unit_conj (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b) :
    ∃ S : (Module.End ℂ (TorusSpace n r v))ˣ, S.val = refinedS hL hb ∧
      ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
        ActsOnTorusSpace (tauWord n r v sigmaWord H) (S.val * A * (S⁻¹).val) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨S, a, F, hS, hF, hSF, -⟩ := exists_refinedS_unit hb hL hE
  exact ⟨S, hS, fun H hH A hA => actsOnTorusSpace_sigma hL.beta_pos hL.lt_order
    hL.isPrimitiveRoot_sq hL.sq_root hE hF hSF hH hA⟩

/-- An operator that commutes with the actions of the elements that commute with the `T_i` is a
scalar. -/
theorem eq_smul_one_of_commute (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    {A : Module.End ℂ (TorusSpace n r v)}
    (hA : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ X, ActsOnTorusSpace H X → A * X = X * A) :
    ∃ c : ℂ, A = c • 1 := by
  classical
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨σ, Q, hσ, hQ, hQb⟩ := hb.exists_points hL
  have hq := hL.isPrimitiveRoot_sq
  have hbij := torus_basis_bijective hL.beta_pos hL.lt_order hq hL.sq_root hE hσ hQ b
    fun μ => (hQb μ).2
  set o : B := ⟨⊥, hb.bot_mem⟩
  have hbot : b o = Submodule.Quotient.mk 1 := by
    obtain ⟨g, hg, hbg⟩ := hb.class_eq o
    obtain rfl : g = 1 := Subtype.ext (hg.trans (hb.apply_bot hL))
    exact hbg
  have key : ∀ ν : B, ν ≠ o → b.repr (A (b o)) ν = 0 := fun ν hν => by
    set g : Laurent ℂ n := setIndicator (r ^ 2) v
      (Finset.univ.image (partitionPoint n (k + β * (n + 1)) β (ν : YoungDiagram) ∘ σ ν))
    have hg : ∀ i, simpleSwap i g = g := simpleSwap_setIndicator _ _ _
    have hH : yLaurent g ∈ finiteHeckeCentralizer n r v :=
      mem_finiteHeckeCentralizer.2 fun i _ => (commute_tUnit_yLaurent hg i).symm
    obtain ⟨X, hX⟩ := exists_actsOnTorusSpace hL.beta_pos hL.lt_order hq hL.sq_root hE hH
    have hXb : ∀ μ : B, X (b μ) = (if μ = ν then (1 : ℂ) else 0) • b μ := fun μ => by
      rw [(hQb μ).2, ← Submodule.Quotient.mk_smul]
      refine InducesOnTorus.apply hX ?_
      show _ = scaledRep n (r ^ 2) 1 v (yLaurent g) (Q μ : Laurent ℂ n)
      rw [(hQ μ).2.2 g hg, evalPoint_setIndicator hL.beta_pos hq
        (image_mem_admissibleSets (hσ ν)) (hσ μ)]
      exact congrArg (· • (Q μ : Laurent ℂ n))
        (if_congr ⟨fun e => by rw [e], fun e => hbij.1 (Subtype.ext e)⟩ rfl rfl)
    have hc : b.coord ν ∘ₗ X = b.coord ν := b.ext fun μ => by
      rw [LinearMap.comp_apply, hXb, map_smul]
      by_cases hμ : μ = ν
      · rw [if_pos hμ, one_smul]
      · rw [if_neg hμ, zero_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hμ)]
    have e := congrArg (b.coord ν) (LinearMap.congr_fun (hA _ hH X hX) (b o))
    rw [Module.End.mul_apply, Module.End.mul_apply, hXb, if_neg (Ne.symm hν), zero_smul, map_zero,
      map_zero] at e
    exact (LinearMap.congr_fun hc (A (b o))).symm.trans e.symm
  refine ⟨b.repr (A (b o)) o, LinearMap.ext fun z => ?_⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨X, hX⟩ := exists_actsOnTorusSpace hL.beta_pos hL.lt_order hq hL.sq_root hE
    (ofLaurent_mem_finiteHeckeCentralizer f.2)
  have hX1 : X (b o) = Submodule.Quotient.mk f := by
    rw [hbot]
    exact InducesOnTorus.apply hX (by
      show _ = scaledRep n (r ^ 2) 1 v (scaledOfLaurent (f : Laurent ℂ n)) _
      rw [polynomialRep_ofLaurent, OneMemClass.coe_one, mul_one])
  have hAo : A (b o) = b.repr (A (b o)) o • b o := by
    conv_lhs => rw [← b.sum_repr (A (b o))]
    exact Finset.sum_eq_single o (fun ν _ hν => by rw [key ν hν, zero_smul]) (by simp)
  have e := LinearMap.congr_fun (hA _ (ofLaurent_mem_finiteHeckeCentralizer f.2) X hX) (b o)
  rw [Module.End.mul_apply, Module.End.mul_apply, hX1, hAo, map_smul, hX1] at e
  exact e

/-- **`S T⁻¹ S` is a multiple of `T S T`**, the relation of `SL(2, ℤ)`. -/
theorem exists_braid_eq_smul (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1) {S T : (Module.End ℂ (TorusSpace n r v))ˣ}
    (hS : S.val = refinedS hL hb) (hT : T.val = refinedT hL hb) :
    ∃ c : ℂ, c ≠ 0 ∧ (S * T⁻¹ * S).val = c • (T * S * T).val := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨S', T', hS', hT', hact, -⟩ := exists_refined_operators hb hL hr
  obtain rfl : S' = S := Units.ext (hS'.trans hS.symm)
  obtain rfl : T' = T := Units.ext (hT'.trans hT.symm)
  have hX := actsOnTorusSpace_lift hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE
    (w := ![sigmaWord, FreeGroup.of 1]) (X := ![S', T'⁻¹]) fun i H hH A' hA' => by
      fin_cases i
      · exact (hact H hH A' hA').1
      · simpa using (hact H hH A' hA').2
  have hbr : tauWord n r v (FreeGroup.lift ![sigmaWord, FreeGroup.of 1]
      (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0)) =
      tauWord n r v (FreeGroup.lift ![sigmaWord, FreeGroup.of 1]
      ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) := by
    have e : tauWord n r v (FreeGroup.of 0) * (tauWord n r v (FreeGroup.of 1))⁻¹ *
        tauWord n r v (FreeGroup.of 0) = (tauWord n r v (FreeGroup.of 1))⁻¹ *
        tauWord n r v (FreeGroup.of 0) * (tauWord n r v (FreeGroup.of 1))⁻¹ :=
      scalarTauWord_braid n (r ^ 2) 1 v r
    simp only [sigmaWord, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    generalize tauWord n r v (FreeGroup.of 0) = x at e ⊢
    generalize tauWord n r v (FreeGroup.of 1) = y at e ⊢
    calc x * y⁻¹ * x * y * (x * y⁻¹ * x) = y⁻¹ * x * (x * y⁻¹ * x) := by rw [e]; group
      _ = y⁻¹ * (x * y⁻¹ * x) * y⁻¹ := (congrArg (y⁻¹ * x * ·) e).trans (by group)
  set U := S' * T'⁻¹ * S'
  set V := T' * S' * T'
  have hcom : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ X, ActsOnTorusSpace H X →
      (V⁻¹ * U).val * X = X * (V⁻¹ * U).val := fun H hH X hHX => by
    have h1 := hX (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0) H hH X hHX
    have h2 := hX ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) H hH X hHX
    rw [hbr] at h1
    have h3 := actsOnTorusSpace_unique h1 h2
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_inv] at h3
    change U.val * X * (U⁻¹).val = V.val * X * (V⁻¹).val at h3
    have h4 : U.val * X = V.val * X * (V⁻¹).val * U.val := by
      rw [← h3, mul_assoc _ (U⁻¹).val, Units.inv_mul, mul_one]
    rw [Units.val_mul, mul_assoc, h4, ← mul_assoc, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul,
      mul_assoc]
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute hL hb hcom
  refine ⟨c, fun h0 => b.ne_zero ⟨⊥, hb.bot_mem⟩ ?_, ?_⟩
  · rw [h0, zero_smul] at hc
    have := LinearMap.congr_fun (Units.inv_mul (V⁻¹ * U)) (b ⟨⊥, hb.bot_mem⟩)
    rw [hc, mul_zero] at this
    exact this.symm
  · rw [← one_mul U.val, ← Units.mul_inv V, mul_assoc, ← Units.val_mul, hc, mul_smul_comm, mul_one]

end FurtherTheory.RefinedSMatrix

end
