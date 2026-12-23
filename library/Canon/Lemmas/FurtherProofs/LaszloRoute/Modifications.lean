/-
Words that glue one flat bundle from another.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Slice
import Canon.Lemmas.FurtherProofs.LaszloRoute.Families

/-!
# Modifications of flat bundles by words

A flat bundle on a marked curve is cut at the marked point and glued again by the loop of a word.
The new bundle has the same degree.  The bundles that a word glues are those made from the trivial
bundle in this way.

## Main definitions

* `LaszloRoute.IsModificationData`: the matrices of a modification.
* `LaszloRoute.IsModificationFamilyAt`: families of words that modify a bundle.

## Main results

* `LaszloRoute.isModificationData_one`, `LaszloRoute.IsModificationFamilyAt.isWordFamilyAt`: the
  modifications of the trivial bundle.
-/

noncomputable section

open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator Topology
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Set UpperHalfPlane

namespace LaszloRoute

variable {g N : ℕ}

/-- The word `w` makes the flat bundle with the multipliers `R` on the curve of `h` from the one
with the multipliers `U`: the matrices `A` are an isomorphism off the marked point, and behind the
loop of `w` they become the holomorphic matrices `B` on the disc of radius `r`. -/
structure IsModificationData (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (U R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (w : List (RootFactor N)) (r : ℝ)
    (A B : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  isHolomorphicOffOrbit : ∀ i j, IsHolomorphicOffOrbit h fun z => A z i j
  det_eq_one : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (A z).det = 1
  map_generator : ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
    A ((markedGenerator h x • z : ℍ) : ℂ) * U x = R x * A z
  differentiableOn_disc : ∀ i j, DifferentiableOn ℂ (fun s => B s i j) (Metric.ball 0 r)
  det_disc : ∀ s ∈ Metric.ball (0 : ℂ) r, (B s).det = 1
  eq_mul : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → B s = A (Complex.I + s) * loopMatrix w s

/-- The modifications of the trivial bundle. -/
theorem isModificationData_one {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} {r : ℝ}
    {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} :
    IsModificationData h 1 R w r A B ↔ IsGluingData h R w r A B :=
  ⟨fun h => ⟨h.1, h.2, fun x z hz => (mul_one _).symm.trans (h.3 x z hz), h.4, h.5, h.6⟩,
    fun h => ⟨h.1, h.2, fun x z hz => (mul_one _).trans (h.3 x z hz), h.4, h.5, h.6⟩⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : ZMod N}

/-- For the parameters `q` near `q₀` the words `L` make the bundles of the irreducible
representations `ρ q` on the conjugates of the curves of `h q` from the bundles with the multipliers
`U`.  At `q₀` the representations and the matrices of the modifications depend smoothly on the
parameter, jointly with the point. -/
structure IsModificationFamilyAt (h : P → SurfaceGroupExtension g →* SL(2, ℝ)) (q₀ : P)
    (U : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ)
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (P → ℂ))) (ρ : P → IrreducibleRep g N d)
    (r : ℝ) (A B : P → ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  pos : 0 < r
  isModificationData : ∀ᶠ q in 𝓝 q₀, IsModificationData (mirrorMarking (h q)) U
    (values (tuple (ρ q))) (wordAt L q) r (A q) (B q)
  contDiffAt_value : ∀ x, ContDiffAt ℝ ∞ (fun q => values (tuple (ρ q)) x) q₀
  contDiffAt_upperHalfPlane : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking (h q₀)) →
    ∀ i j, ContDiffAt ℝ ∞ (fun q : P × ℂ => A q.1 q.2 i j) (q₀, z)
  contDiffAt_disc : ∀ i j, ContDiffAt ℝ ∞ (fun q : P × ℂ => B q.1 q.2 i j) (q₀, 0)

end LaszloRoute

end
