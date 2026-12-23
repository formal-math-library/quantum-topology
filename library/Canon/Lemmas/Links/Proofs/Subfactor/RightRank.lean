import Canon.Lemmas.Links.Subfactor.ModuleDimension
import Canon.Lemmas.Subfactor.RightDualBasis

/-!
# The right rank of a bimodule is its dimension

A right module over `N` is a left module over the opposite ring. In this way an `A`-`Q` bimodule has
a dimension over a subalgebra `N` of `Q` with a trace. It is the number `ρ` for which
`Subfactor.HasRightRank` holds.

## Main results

* `Published.Links.RightRank.hasRightRank_iff`: the rank is the dimension.
* `Published.Links.RightRank.exists_hasRightRank_ne`: for an additive map which is not a trace, the
  rank need not be unique, and there is no dimension.
-/

open scoped TensorProduct
open MulOpposite Subfactor

namespace Published.Links.RightRank

universe u v w

variable {M : Type u} [Ring M] [Algebra ℂ M] {N Q : Subalgebra ℂ M}

/-- An `A`-`Q` bimodule is a right module over the subalgebra `N` of `Q`, written as a left module
over the opposite ring. -/
abbrev rightModule (A : Type v) [Ring A] [Algebra ℂ A] (hNQ : N ≤ Q) (Y : Type w) [AddCommGroup Y]
    [Module (A ⊗[ℂ] (↥Q)ᵐᵒᵖ) Y] : Module (↥N)ᵐᵒᵖ Y :=
  Module.compHom Y
    ((Algebra.TensorProduct.includeRight : (↥Q)ᵐᵒᵖ →ₐ[ℂ] A ⊗[ℂ] (↥Q)ᵐᵒᵖ).toRingHom.comp
      (RingHom.op (Subalgebra.inclusion hNQ).toRingHom))

variable {A : Type v} [Ring A] [Algebra ℂ A] {hNQ : N ≤ Q} {Y : Type w} [AddCommGroup Y]
  [Module (A ⊗[ℂ] (↥Q)ᵐᵒᵖ) Y]

/-- **The rank is the dimension.** Let `τ` be a trace on `N`. Then `Subfactor.HasRightRank` holds
for a bimodule and a number `ρ` exactly when the bimodule is finitely generated and projective as a
right module over `N` and its dimension `Published.Subfactor.moduleDimension` is `ρ`. -/
theorem hasRightRank_iff (τ : N →+ ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (ρ : ℂ) :
    letI := rightModule A hNQ Y
    HasRightRank (A := A) N hNQ τ Y ρ ↔
      ∃ (_ : Module.Finite (↥N)ᵐᵒᵖ Y) (_ : Module.Projective (↥N)ᵐᵒᵖ Y),
        Subfactor.moduleDimension (τ.comp opAddEquiv.symm.toAddMonoidHom)
          (fun a b => hτ b.unop a.unop) Y = ρ := by
  let := rightModule A hNQ Y
  constructor
  · rintro ⟨n, y, φ, hb, rfl⟩
    let ψ (i : Fin n) : Y →ₗ[(↥N)ᵐᵒᵖ] (↥N)ᵐᵒᵖ :=
      { opAddEquiv.toAddMonoidHom.comp (φ i) with
        map_smul' := fun a x => congrArg op (hb.1 i a.unop x) }
    have h : ∀ x, ∑ i, ψ i x • y i = x := hb.2
    have := Subfactor.finite_of_dualBasis h
    have := Subfactor.projective_of_dualBasis h
    exact ⟨‹_›, ‹_›, Subfactor.moduleDimension_eq_sum _ _ y ψ h⟩
  · rintro ⟨_, _, rfl⟩
    obtain ⟨n, y, ψ, h⟩ := Subfactor.exists_dualBasis (↥N)ᵐᵒᵖ Y
    let φ (i : Fin n) : Y →+ N := opAddEquiv.symm.toAddMonoidHom.comp (ψ i).toAddMonoidHom
    have hφ (i : Fin n) (a : N) (x : Y) : φ i (op a • x) = φ i x * a :=
      congrArg unop ((ψ i).map_smul (op a) x)
    exact ⟨n, y, φ, ⟨hφ, h⟩, (Subfactor.moduleDimension_eq_sum
      (τ.comp opAddEquiv.symm.toAddMonoidHom) (fun a b => hτ b.unop a.unop) y ψ h).symm⟩

section Example

attribute [local instance] TensorProduct.Algebra.module

/-- Elements `a i` and `y i` of an algebra `N` with `∑ i, y i * a i = 1` give a right dual basis of
`N` over itself, of the rank `∑ i, τ (a i * y i)`. -/
theorem hasRightRank_self {τ : N →+ ℂ} {n : ℕ} {y a : Fin n → N} {ρ : ℂ} (h : ∑ i, y i * a i = 1)
    (hρ : ∑ i, τ (a i * y i) = ρ) : HasRightRank (A := ℂ) N le_rfl τ N ρ := by
  refine ⟨n, y, fun i => AddMonoidHom.mulLeft (a i), ⟨fun i b x => ?_, fun x => ?_⟩, hρ⟩
  · change a i * ((1 : ℂ) • (x * b)) = a i * x * b
    rw [one_smul, mul_assoc]
  · change ∑ i, (1 : ℂ) • (y i * (a i * x)) = x
    simp_rw [one_smul, ← mul_assoc]
    rw [← Finset.sum_mul, h, one_mul]

/-- For an additive map which is not a trace the rank is not unique: the upper left entry of the
`2 × 2` matrices gives the ranks `1` and `2` to the algebra of these matrices. -/
theorem exists_hasRightRank_ne :
    ∃ τ : (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) →+ ℂ,
      HasRightRank (A := ℂ) ⊤ le_rfl τ (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1 ∧
        HasRightRank (A := ℂ) ⊤ le_rfl τ (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 2 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) →+ ℂ,
      ∀ x, τ x = x.1 0 0 := ⟨AddMonoidHom.mk' _ fun _ _ => rfl, fun _ => rfl⟩
  let e (i j : Fin 2) : (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :=
    ⟨Matrix.single i j 1, trivial⟩
  refine ⟨τ, hasRightRank_self (y := fun _ : Fin 1 => 1) (a := fun _ => 1) (by simp) (by simp [hτ]),
    hasRightRank_self (y := fun i : Fin 2 => e i 0) (a := fun i => e 0 i) ?_ ?_⟩
  · refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [e]
  · simp [hτ, e]

end Example

end Published.Links.RightRank
