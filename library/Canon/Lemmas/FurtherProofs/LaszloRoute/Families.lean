/-
Families of words that glue irreducible bundles, and families of comparisons.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic

/-!
# Families over spaces of markings

When the marking moves with a parameter, so do the words that glue flat bundles, and the factors
that turn the values of vacua into sections.

## Main definitions

* `LaszloRoute.IsWordFamilyAt`: words that glue irreducible bundles near a parameter.
* `LaszloRoute.IsComparisonFamily`: comparisons that depend smoothly on the marking.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups Topology
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Set

namespace LaszloRoute

variable {g N : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- For the parameters `q` near `q₀` the words `L` glue the bundles of the irreducible
representations `ρ q` on the conjugates of the curves of `h q`.  At `q₀` the representations and the
matrices of the gluing depend smoothly on the parameter, jointly with the point. -/
structure IsWordFamilyAt (h : P → SurfaceGroupExtension g →* SL(2, ℝ)) (q₀ : P)
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (P → ℂ))) (ρ : P → IrreducibleRep g N 0)
    (r : ℝ) (A B : P → ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  pos : 0 < r
  isGluingData : ∀ᶠ q in 𝓝 q₀,
    IsGluingData (mirrorMarking (h q)) (Rep.value (ρ q).1) (wordAt L q) r (A q) (B q)
  contDiffAt_value : ∀ x i j, ContDiffAt ℝ ∞ (fun q => Rep.value (ρ q).1 x i j) q₀
  contDiffAt_upperHalfPlane : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking (h q₀)) →
    ∀ i j, ContDiffAt ℝ ∞ (fun q : P × ℂ => A q.1 q.2 i j) (q₀, z)
  contDiffAt_disc : ∀ i j, ContDiffAt ℝ ∞ (fun q : P × ℂ => B q.1 q.2 i j) (q₀, 0)

/-- For the parameters `y` in the open set `W` the numbers `κ y` turn the values of the vacua of the
marking `h y` into holomorphic sections.  The sections of a smooth family of vacua depend smoothly
on the parameter and the point over the irreducible locus, and their derivatives in the parameter
extend continuously to the whole moduli space. -/
structure IsComparisonFamily (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    (h : P → SurfaceGroupExtension g →* SL(2, ℝ)) (hh : ∀ y, IsTeichmullerPoint (h y)) (W : Set P)
    (κ : P → Q.Total → List (RootFactor N) → ℂ) : Prop where
  isOpen : IsOpen W
  ne_zero : ∀ y ∈ W, ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total), Glues (h y) ρ w →
    Q.proj p = ρ.toModuli → κ y p w ≠ 0
  exists_section : ∀ (k : ℕ+) (U : Set P) (φ : P → Module.Dual ℂ (vacuumModule hN k)), IsOpen U →
    U ⊆ W → (∀ y ∈ U, φ y ∈ vacuaFibre hN k (mirrorMarking (h y))) →
    (∀ u, ContDiffOn ℝ ∞ (fun y => φ y u) U) →
      ∃ F : P → Q.Total → ℂ, (∀ y ∈ U, F y ∈ Q.globalSections k (h y) (hh y)) ∧
        (∀ y ∈ U, ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total), Glues (h y) ρ w →
          Q.proj p = ρ.toModuli → F y p = κ y p w ^ (k : ℕ) * φ y (loopOrbitVector hN k w)) ∧
        ContMDiffOn (𝓘(ℝ, P).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : P × IrrTotal Q => F q.1 q.2.1) (U ×ˢ univ) ∧
        ∀ y ∈ U, ∀ e : P, HasContinuousExtension (fun p : IrrTotal Q => p.1)
          fun p => deriv (fun τ : ℝ => F (y + τ • e) p.1) 0

end LaszloRoute

end
