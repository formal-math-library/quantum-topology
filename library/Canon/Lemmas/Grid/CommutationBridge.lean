/-
The relabelling of the variables of a grid diagram along a permutation of its columns.
-/
import Canon.Lemmas.Grid.CommutationChains
import Canon.Lemmas.Grid.CountOpHomotopy

/-!
# Relabelling the variables of a diagram with permuted columns

Let `G'` be the grid diagram whose column `c` carries the decorations of the column `σ c` of a
grid diagram `G`, for a permutation `σ` of the columns: `G'.O = G.O * σ` and `G'.X = G.X * σ`.
The two diagrams have the same grid states and the same empty rectangles, and the cell `(c, h)`
of `G'` is the cell `(σ c, h)` of `G`.  So an operator of `G'` that counts empty rectangles with
prescribed 2-chains is the operator of `G` that counts the same rectangles with the 2-chains
written on the cells of `G`, conjugated by the relabelling of the variables along `σ`
(`Grid.Diagram.weightedChainOp_of_mul`).  This file has the relabelling.

## Main definitions

* `Grid.relabelVar k σ`: the relabelling of the variables, `U^m x ↦ U^(m ∘ σ) x`.

## Main results

* `Grid.relabelVar_comp_mulVar`: the relabelling carries the variable `U_(σ l)` to `U_l`.
* `Grid.Diagram.chainExponent_of_mul`: the exponent vector of a 2-chain on `G'` is that of the
  2-chain written on the cells of `G`, relabelled.
* `Grid.Diagram.relabelVar_comp_comp_mulVar`: a map that commutes with the variables, followed by
  the relabelling, carries `U_(σ l)` to `U_l`.
-/

namespace Grid

open MonomialGenerators

variable {n : ℕ} (k : Type*) [CommRing k]

/-- The relabelling of the variables along a permutation `σ` of the columns: the generator
`U^m x` goes to `U^(m ∘ σ) x`. -/
noncomputable def relabelVar (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.lmapDomain k k fun g => (g.1, g.2 ∘ σ)

variable {k}

/-- The relabelling of the variables on a generator. -/
theorem relabelVar_single (σ : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin n) × (Fin n → ℕ))
    (c : k) : relabelVar k σ (Finsupp.single g c) = Finsupp.single (g.1, g.2 ∘ σ) c := by
  rw [relabelVar, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Relabelling along `τ` and then along `σ` is relabelling along `τ * σ`. -/
theorem relabelVar_comp (σ τ : Equiv.Perm (Fin n)) :
    relabelVar k σ ∘ₗ relabelVar k τ = relabelVar k (τ * σ) := by
  apply Finsupp.lhom_ext
  intro g c
  rw [LinearMap.comp_apply, relabelVar_single, relabelVar_single, relabelVar_single]
  rfl

/-- Relabelling along the identity does nothing. -/
theorem relabelVar_one : relabelVar k (1 : Equiv.Perm (Fin n)) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro g c
  rw [relabelVar_single]
  rfl

/-- Relabelling along an exchange of two columns is an involution. -/
theorem relabelVar_swap_comp (i j : Fin n) :
    relabelVar k (Equiv.swap i j) ∘ₗ relabelVar k (Equiv.swap i j) = LinearMap.id := by
  rw [relabelVar_comp, Equiv.swap_mul_self, relabelVar_one]

/-- The relabelling along `σ` carries multiplication by the variable `U_(σ l)` to multiplication
by `U_l`. -/
theorem relabelVar_comp_mulVar (σ : Equiv.Perm (Fin n)) (l : Fin n) :
    relabelVar k σ ∘ₗ mulVar k (Equiv.Perm (Fin n)) (σ l) =
      mulVar k (Equiv.Perm (Fin n)) l ∘ₗ relabelVar k σ := by
  apply Finsupp.lhom_ext
  intro g c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single, relabelVar_single,
    relabelVar_single, mulVar_single]
  congr 2
  funext a
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply, σ.injective.eq_iff]

namespace Diagram

variable {G G' : Diagram n} {σ : Equiv.Perm (Fin n)}

/-- The exponent vector of a 2-chain on the diagram with columns permuted by `σ`: it is the
exponent vector, on the original diagram, of the 2-chain written on the cells of the original
diagram, relabelled along `σ`. -/
theorem chainExponent_of_mul (hO : G'.O = G.O * σ) (C : Fin n × Fin n → ℤ) :
    G'.chainExponent C = G.chainExponent (fun p => C (σ⁻¹ p.1, p.2)) ∘ σ := by
  funext c
  simp only [chainExponent, Function.comp_apply, hO, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]

/-- A map `P` that commutes with the multiplication by every variable carries, followed by the
relabelling of the variables along `σ`, the multiplication by `U_(σ l)` to the multiplication
by `U_l`. -/
theorem relabelVar_comp_comp_mulVar (σ : Equiv.Perm (Fin n))
    {P : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)}
    (hP : ∀ l, mulVar k (Equiv.Perm (Fin n)) l ∘ₗ P = P ∘ₗ mulVar k (Equiv.Perm (Fin n)) l)
    (l : Fin n) :
    (relabelVar k σ ∘ₗ P) ∘ₗ mulVar k (Equiv.Perm (Fin n)) (σ l) =
      mulVar k (Equiv.Perm (Fin n)) l ∘ₗ (relabelVar k σ ∘ₗ P) := by
  refine LinearMap.ext fun v => ?_
  have h1 := LinearMap.congr_fun (hP (σ l)) v
  have h2 := LinearMap.congr_fun (relabelVar_comp_mulVar (k := k) σ l) (P v)
  simp only [LinearMap.comp_apply] at h1 h2
  simp only [LinearMap.comp_apply, ← h1, h2]

end Diagram

end Grid
