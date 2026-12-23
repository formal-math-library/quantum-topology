/-
Linear maps of lattices from polynomial maps that commute with the centralisers.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Section

/-!
# Polynomial families of maps between representations

Let `A` be a polynomial family of linear maps `V → M` between two representations, with parameters
in the Lie algebra, such that `A x` commutes with the centraliser of `x`.  On a set `S` of linear
forms with abelian centralisers it gives a map from the lattice of `V` to that of `M`, linear over
the symmetric algebra of the sections of the centralisers.

## Main results

* `FurtherTheory.GinzburgKazhdan.Lattice.exists_linearMap`: the map of lattices.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] {S : Set (Dual ℂ G.LieAlg)}

/-- **Maps of lattices.**  A polynomial family of linear maps that commute with the centralisers of
their parameters gives a linear map of lattices. -/
theorem Lattice.exists_linearMap (hS : HasAbelianCentralisers S) {V M : FDComod ℂ G.functions}
    {A : G.LieAlg → V →ₗ[ℂ] M} (hA : ∀ v, IsPolynomialMap ℂ fun x ↦ A x v)
    (hcomm : ∀ x y, ⁅x, y⁆ = 0 → ∀ v, A x (V.lieAction y v) = M.lieAction y (A x v)) :
    ∃ φ : Lattice hS V →ₗ[CentraliserAlgebra S] Lattice hS M, ∀ s c,
      value hS M s (φ c) = A (killingVector s.1) (value hS V s c) := by
  let σ (v : V) : Lattice hS M := polynomialSection S (hA v)
  have hσ (s : S) (v : V) : value hS M s (σ v) = A (killingVector s.1) v :=
    valueAt_polynomialSection (hA v) s
  let a : V →ₗ[ℂ] Lattice hS M :=
    { toFun := σ
      map_add' := fun v w ↦ ext_value fun s ↦ by rw [map_add, hσ, hσ, hσ, map_add]
      map_smul' := fun r v ↦ ext_value fun s ↦ by
        rw [RingHom.id_apply, map_smul, hσ, hσ, map_smul] }
  have ha (s : S) (c : Lattice hS V) :
      value hS M s (lift hS a c) = A (killingVector s.1) (value hS V s c) := by
    induction c using Lattice.induction with
    | zero => simp only [map_zero]
    | add c c' hc hc' => simp only [map_add, hc, hc']
    | smul_const r v =>
      rw [map_smul, lift_const, value_smul, value_smul, value_const, map_smul]
      exact congrArg _ (hσ s v)
  refine ⟨⟨⟨lift hS a, map_add _⟩, fun x c ↦ ?_⟩, ha⟩
  change lift hS a (x • c) = x • lift hS a c
  induction x using SymmetricAlgebra.induction generalizing c with
  | algebraMap r => rw [algebraMap_smul, algebraMap_smul, map_smul]
  | add x y hx hy => rw [add_smul, add_smul, map_add, hx, hy]
  | mul x y hx hy => rw [mul_smul, mul_smul, hx, hy]
  | ι x =>
    refine ext_value fun s ↦ ?_
    rw [ha, value_ι_smul, value_ι_smul, ha]
    exact hcomm _ _ (forall_lie_eq_zero_iff.1 (x.2 s)) _

end FurtherTheory.GinzburgKazhdan
