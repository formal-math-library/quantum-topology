/-
Words with holomorphic coefficients as coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic

/-!
# Coordinates of the moduli space from words

The coefficients of a word of root loops are holomorphic coordinates of the moduli space, where the
word glues irreducible bundles and its velocities span their deformations.  The values of a vacuum
at the orbit vectors of the words are then a function of the coordinates.

## Main definitions

* `LaszloHitchin.IsWordMap`, `LaszloHitchin.IsWordChart`: the classes that words glue as a function
  of their coefficients, and as coordinates.
* `LaszloHitchin.wordFunction`: the values of a vacuum as a homogeneous function.
* `LaszloHitchin.IsWordLift`: the coordinates of other words.
-/

noncomputable section

open FlatConnection QuantumRep.SUn LaszloRoute
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g N : ℕ} {T E E' : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- For the parameters `y` in `W` and the coefficients `x` in `B` the words `L` glue irreducible
bundles on the conjugate of the curve of `h y`.  Their classes `m y x` are smooth in both and
holomorphic in the coefficients. -/
structure IsWordMap (Q : QuantumModuli g N 0) (h : T → SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : ∀ y, IsTeichmullerPoint (h y)) (W : Set T) (B : Set E)
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ)))
    (m : T → E → irreducibleModuli g N 0) : Prop where
  isOpen_left : IsOpen W
  isOpen_right : IsOpen B
  differentiable : ∀ f ∈ L, Differentiable ℂ f.2.2
  exists_glues : ∀ y ∈ W, ∀ x ∈ B, ∃ ρ : IrreducibleRep g N 0,
    Glues (h y) ρ.1 (wordAt L x) ∧ ρ.toModuli = m y x
  contMDiffOn : letI := Q.charted
    ContMDiffOn 𝓘(ℝ, T × E) (𝓡 (moduliDim g N)) ∞ (fun q : T × E => m q.1 q.2) (W ×ˢ B)
  mfderiv_I_smul : ∀ y ∈ W, ∀ x ∈ B, ∀ v : E, letI := Q.charted
    (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) x (Complex.I • v) :
        EuclideanSpace ℝ (Fin (moduliDim g N))) =
      Q.complexStructure (h y) (hh y) (m y x) (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) x v)

/-- The coefficients of the words are coordinates of the moduli space. -/
structure IsWordChart (Q : QuantumModuli g N 0) (h : T → SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : ∀ y, IsTeichmullerPoint (h y)) (W : Set T) (B : Set E)
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ)))
    (m : T → E → irreducibleModuli g N 0) : Prop extends IsWordMap Q h hh W B L m where
  finrank_eq : 2 * Module.finrank ℂ E = moduliDim g N
  injOn : ∀ y ∈ W, Set.InjOn (m y) B
  injective_mfderiv : ∀ y ∈ W, ∀ x ∈ B, letI := Q.charted
    Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) x)

/-- The values of a linear form at the orbit vectors of the words `L`, as a homogeneous function of
degree `K`. -/
def wordFunction (hN : 2 ≤ N) (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))) (K : ℕ)
    (φ : Module.Dual ℂ (vacuumModule hN K)) (z : ℂ × E) : ℂ :=
  z.1 ^ K * φ (loopOrbitVector hN K (wordAt L (z.1⁻¹ • z.2)))

/-- On the open set `U` the bundles of the words `L'` have the coordinates `σ` in the chart of the
words `L`, and every vacuum has the same values in both. -/
structure IsWordLift (hN : 2 ≤ N) (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) (B : Set E)
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ)))
    (m : T → E → irreducibleModuli g N 0) (U : Set (T × E'))
    (L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E' → ℂ)))
    (m' : T → E' → irreducibleModuli g N 0) (σ : T × E' → ℂ × E) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ σ U
  differentiableAt : ∀ q ∈ U, DifferentiableAt ℂ (fun x => σ (q.1, x)) q.2
  ne_zero : ∀ q ∈ U, (σ q).1 ≠ 0
  mem : ∀ q ∈ U, (σ q).1⁻¹ • (σ q).2 ∈ B
  class_eq : ∀ q ∈ U, m q.1 ((σ q).1⁻¹ • (σ q).2) = m' q.1 q.2
  apply_eq : ∀ q ∈ U, ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking (h q.1)),
    φ (loopOrbitVector hN K (wordAt L' q.2)) = wordFunction hN L K φ (σ q)

section Function

variable {hN : 2 ≤ N} {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))} {K : ℕ}
  {φ : Module.Dual ℂ (vacuumModule hN K)}

/-- The function is homogeneous. -/
theorem wordFunction_smul {a : ℂ} (ha : a ≠ 0) (z : ℂ × E) :
    wordFunction hN L K φ (a • z) = a ^ K • wordFunction hN L K φ z := by
  rw [wordFunction, wordFunction, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv_rev, smul_smul,
    inv_mul_cancel_right₀ ha, mul_pow, smul_eq_mul, mul_assoc]

end Function

end LaszloHitchin

end
