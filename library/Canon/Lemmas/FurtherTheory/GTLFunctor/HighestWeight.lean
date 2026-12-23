/-
Highest weights and simple modules under the formulas of Gautam and Toledano Laredo.
-/
import Canon.Lemmas.QuantumGroup.GTL.Functor
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules

/-!
# Highest weights, simple modules and maps

Where the quantum loop algebra acts on a module over the Yangian by the formulas of Gautam and
Toledano Laredo, the roots of the Drinfeld polynomials are exponentiated.  If the zeros and poles of
the eigenvalues lie in a non-congruent set, both algebras have the same simple modules and the same
maps.

## Main results

* `FurtherTheory.GTLFunctor.isHighestLWeightVector`: the Drinfeld polynomials.
* `FurtherTheory.GTLFunctor.isSimpleModule`: simple modules.
* `FurtherTheory.GTLFunctor.map_smul_of_eigenvalueZerosPoles`: maps.
-/

noncomputable section

open Polynomial
open scoped ModuleCat

namespace FurtherTheory.GTLFunctor

open QuantumGroup QuantumGroup.Yangian QuantumGroup.GTL

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {c : Bool → I → ℂ}
  {V V' : ModuleCat.{0} (Yangian C ħ)} {W W' : ModuleCat.{0} (QuantumAffine C q)}
  {g : V ≃ₗ[ℂ] W} {g' : V' ≃ₗ[ℂ] W'}

/-- An action by the formulas is the one by the operators `gtlHom`. -/
theorem exists_linearEquiv_twist (h : IsGTLAction (q := q) C ħ c g) [FiniteDimensional ℂ V]
    {S : I → Set ℂ} (hS : ∀ i, Complex.IsNonCongruent (S i)) (hV : HasBoundIn C ħ V S) :
    ∃ e : twist (gtlHom hS h.q_eq h.irrational h.const hV) ≃ₗ[QuantumAffine C q] W,
      ∀ v, e (twistEquiv _ v) = g v := by
  let f := gtlHom hS h.q_eq h.irrational h.const hV
  exact ⟨{ (twistEquiv f).symm.trans g with
    map_smul' := fun a w => by
      obtain ⟨v, rfl⟩ := (twistEquiv f).surjective w
      exact g.symm.injective ((g.symm_apply_apply _).trans
        (eq_gtlHom hS h.q_eq h.irrational h.const hV _ _ h a v).symm) }, fun _ => rfl⟩

variable [Fintype I]

/-- **The roots of the Drinfeld polynomials are exponentiated.** -/
theorem isHighestLWeightVector (h : IsGTLAction (q := q) C ħ c g) {γ : I → ℕ → ℂ} {v : V}
    (hv : IsHighestWeightVector C ħ γ v) {D : I → ℂ[X]}
    (hD : ∀ i, IsDrinfeldPolynomial ħ (C.d i) (γ i) (D i)) :
    QuantumAffine.IsHighestLWeightVector C q W (fun i => ((D i).roots.map fun a =>
      1 - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * a) / (q : ℂ) ^ C.d i) * X).prod)
      (g v) := by
  have hħ := ne_zero_of_irrational h.irrational
  have := h.nonCongruent.1
  obtain ⟨e, he⟩ := exists_linearEquiv_twist h (isNonCongruent_xiPoles hħ h.nonCongruent)
    (hasBoundIn_xiPoles hħ V)
  exact he v ▸ QuantumAffineExampleModules.isHighestLWeightVector_map e
    (isHighestLWeightVector_gtlHom _ _ _ _ _ hv hD)

/-- A simple module over the Yangian is simple over the quantum loop algebra if the zeros and poles
of the eigenvalues of `ξ_i(u)` form a non-congruent set. -/
theorem isSimpleModule (h : IsGTLAction (q := q) C ħ c g)
    (hV : Complex.IsNonCongruent (eigenvalueZerosPoles C ħ V)) [IsSimpleModule (Yangian C ħ) V] :
    IsSimpleModule (QuantumAffine C q) W := by
  have hħ := ne_zero_of_irrational h.irrational
  have := h.nonCongruent.1
  have hb : HasBoundIn C ħ V fun _ => eigenvalueZerosPoles C ħ V :=
    hasBoundIn_of_eigenvalueZerosPoles hħ fun _ => subset_rfl
  obtain ⟨e, -⟩ := exists_linearEquiv_twist h (fun _ => hV) hb
  have := isSimpleModule_twist (fun _ => hV) h.q_eq h.irrational h.const hb
    (eigenSet_subset_eigenvalueZerosPoles hħ)
  exact IsSimpleModule.congr e.symm

/-- A linear map that commutes with the actions of the quantum loop algebra commutes with the
Yangian if the zeros and poles of the eigenvalues of `ξ_i(u)` lie in one non-congruent set. -/
theorem map_smul_of_eigenvalueZerosPoles (h : IsGTLAction (q := q) C ħ c g)
    (h' : IsGTLAction (q := q) C ħ c g') {S : Set ℂ} (hS : Complex.IsNonCongruent S)
    (hV : eigenvalueZerosPoles C ħ V ⊆ S) (hV' : eigenvalueZerosPoles C ħ V' ⊆ S)
    {f : V →ₗ[ℂ] V'} {k : W →ₗ[QuantumAffine C q] W'} (hk : ∀ v, k (g v) = g' (f v))
    (y : Yangian C ħ) (v : V) : f (y • v) = y • f v := by
  have hħ := ne_zero_of_irrational h.irrational
  have := h.nonCongruent.1
  have := h'.nonCongruent.1
  have hb := hasBoundIn_of_eigenvalueZerosPoles (S := fun _ => S) hħ fun _ => hV
  have hb' := hasBoundIn_of_eigenvalueZerosPoles (S := fun _ => S) hħ fun _ => hV'
  refine map_smul_of_gtlHom (fun _ => hS) h.q_eq h.irrational h.const hb hb'
    (fun i => (eigenSet_subset_eigenvalueZerosPoles hħ i).trans hV)
    (fun i => (eigenSet_subset_eigenvalueZerosPoles hħ i).trans hV')
    (fun a v => g'.injective ?_) y v
  rw [← eq_gtlHom (fun _ => hS) h.q_eq h.irrational h.const hb _ _ h a v,
    ← eq_gtlHom (fun _ => hS) h.q_eq h.irrational h.const hb' _ _ h' a (f v), ← hk,
    g.apply_symm_apply, g'.apply_symm_apply, map_smul, hk]

end FurtherTheory.GTLFunctor

end
