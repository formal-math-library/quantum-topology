/-
The knot operators of the torus through words in σ and τ₋.
-/
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Representation

/-!
# Knot operators through words in `σ` and `τ₋`

A knot operator is `K⁻¹ A K` for a matrix `K` with first row `(m, l)`, which acts through multiples
of `S` and `T`.  So it is also conjugate to `A` by a word in `S` and `T⁻¹` that has first column
`(m, l)` as a word in `σ` and `τ₋`.

## Main results

* `FurtherNotions.RefinedTorusKnots.isKnotOperator_iff`: knot operators as `K A K⁻¹`.
-/

noncomputable section

open DAHA.TypeA Matrix FurtherTheorems.RefinedTorusKnots

namespace FurtherNotions.RefinedTorusKnots

/-- The first row of the inverse of `S M S⁻¹` is the first column of `M`. -/
theorem inv_conj_firstRow (M : SpecialLinearGroup (Fin 2) ℤ) :
    ((ModularGroup.S * M * ModularGroup.S⁻¹)⁻¹).1 0 = ![M.1 0 0, M.1 1 0] := by
  ext b
  fin_cases b <;>
    simp [ModularGroup.coe_S, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by a word in `S` and `T⁻¹` is that by its matrix, if multiples of `S` and `T` give a
representation of `SL(2, ℤ)`. -/
theorem representation_conj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ρ : Representation K (SpecialLinearGroup (Fin 2) ℤ) V} {S T : (Module.End K V)ˣ} {c d : Kˣ}
    (hS : ρ ModularGroup.S⁻¹ = c.val • S.val) (hT : ρ ModularGroup.T = d.val • T.val)
    (w : FreeGroup (Fin 2)) (A : Module.End K V) :
    ρ (FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T⁻¹] w) * A *
        ρ (FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T⁻¹] w)⁻¹ =
      (FreeGroup.lift ![S, T⁻¹] w).val * A * ((FreeGroup.lift ![S, T⁻¹] w)⁻¹).val := by
  have hconj : ∀ a : Kˣ, conjEquiv (K := K) (scalar (Module.End K V) a) = 1 := fun a =>
    AlgEquiv.ext fun A => by
      rw [conjEquiv_apply, show (scalar (Module.End K V) a).val * A = A * (scalar _ a).val from
        Algebra.commutes _ A, mul_assoc, Units.mul_inv, mul_one, AlgEquiv.one_apply]
  have h0 : MonoidHom.toHomUnits ρ ModularGroup.S⁻¹ = scalar (Module.End K V) c * S :=
    Units.ext (hS.trans (Algebra.smul_def _ _))
  have h1 : MonoidHom.toHomUnits ρ ModularGroup.T = scalar (Module.End K V) d * T :=
    Units.ext (hT.trans (Algebra.smul_def _ _))
  have h : (conjEquiv (K := K)).comp ((MonoidHom.toHomUnits ρ).comp
      (FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T⁻¹])) =
        (conjEquiv (K := K)).comp (FreeGroup.lift ![S, T⁻¹]) := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i
    · simp [h0, hconj]
    · simp [h1, hconj]
  exact AlgEquiv.congr_fun (DFunLike.congr_fun h w) A

variable {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- **Knot operators as `K A K⁻¹`**, for the words `K` in `S` and `T⁻¹` that have first column
`(m, l)` as words in `σ` and `τ₋`. -/
theorem isKnotOperator_iff (hL : IsRefinedLevel n k β r v)
    (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1) (hb : IsTorusBasis k r v B P b)
    {μ : YoungDiagram} {m l : ℤ} {W : Module.End ℂ (TorusSpace n r v)} :
    IsKnotOperator hL hb μ m l W ↔
      ∃ (S T : (Module.End ℂ (TorusSpace n r v))ˣ) (w : FreeGroup (Fin 2)) (Q : Laurent ℂ n)
        (A : Module.End ℂ (TorusSpace n r v)),
        S.val = refinedS hL hb ∧ T.val = refinedT hL hb ∧
          (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] w)).1 0 0 = m ∧
          (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] w)).1 1 0 = l ∧
          IsMacdonaldSpecialization r v μ Q ∧ ActsOnTorusSpace (ofLaurent Q) A ∧
          W = (FreeGroup.lift ![S, T⁻¹] w).val * A * ((FreeGroup.lift ![S, T⁻¹] w)⁻¹).val := by
  constructor
  · rintro ⟨ρ, c, d, K, Q, A, hS, hT, hK, hQ, hA, rfl⟩
    have hunit : ∀ (a : ℂˣ) (g : SpecialLinearGroup (Fin 2) ℤ)
        (X : Module.End ℂ (TorusSpace n r v)), ρ g = a.val • X →
        ∃ U : (Module.End ℂ (TorusSpace n r v))ˣ, U.val = X := fun a g X h =>
      ⟨scalar (Module.End ℂ (TorusSpace n r v)) a⁻¹ * MonoidHom.toHomUnits ρ g,
        (Algebra.smul_def _ _).symm.trans (by
          rw [MonoidHom.coe_toHomUnits, h, smul_smul, Units.inv_mul, one_smul])⟩
    obtain ⟨S, hS'⟩ := hunit c _ _ hS
    obtain ⟨T, hT'⟩ := hunit d _ _ hT
    obtain ⟨w, hw⟩ := exists_word (ModularGroup.S⁻¹ * K⁻¹ * ModularGroup.S)
    have hw' : FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T⁻¹] w = K⁻¹ := by
      rw [lift_eq_conj_modularImage, hw]
      group
    have hrow := inv_conj_firstRow (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] w))
    rw [← lift_eq_conj_modularImage, hw', inv_inv, hK, Matrix.vecCons_inj, Matrix.vecCons_inj]
      at hrow
    refine ⟨S, T, w, Q, A, hS', hT', hrow.1.symm, hrow.2.1.symm, hQ, hA, ?_⟩
    rw [← representation_conj (hS' ▸ hS) (hT' ▸ hT), hw', inv_inv]
  · rintro ⟨S, T, w, Q, A, hS, hT, rfl, rfl, hQ, hA, rfl⟩
    obtain ⟨ρ, c, d, hS', hT'⟩ := exists_torus_representation hL hr hb
    refine ⟨ρ, c, d, (FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T⁻¹] w)⁻¹, Q, A, hS', hT', ?_,
      hQ, hA, ?_⟩
    · rw [lift_eq_conj_modularImage, inv_conj_firstRow]
    · rw [inv_inv, representation_conj (hS ▸ hS') (hT ▸ hT')]

end FurtherNotions.RefinedTorusKnots

end
