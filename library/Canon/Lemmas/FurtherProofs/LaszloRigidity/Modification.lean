/-
Modifications of flat bundles at the marked point, and the lines that they form.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Modifications

/-!
# Modifications of flat bundles at the marked point

Two flat bundles on one curve are isomorphic off the marked point.  At this point the isomorphism
has the inverse of a loop as its singular part.  The loops `1 + b s⁻¹ Eᵢⱼ` give a line of bundles
through a given one.

## Main definitions

* `LaszloRigidity.IsModification`: isomorphisms off the marked point with a given singular part.
* `LaszloRigidity.IsIrreducibleLine`: lines of irreducible bundles, with the bundle at infinity.
* `LaszloRigidity.HasNoLineEndomorphism`: the endomorphisms that obstruct the sections of a line.
-/

noncomputable section

open scoped MatrixGroups Topology
open FurtherTheory.Faithful FlatConnection LaszloRoute QuantumRep.SUn UpperHalfPlane

namespace LaszloRigidity

variable {g N : ℕ} {d : ZMod N}

/-- Off `0` the matrix function agrees near `0` with a holomorphic one. -/
def IsRegular (X : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ Z : ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ i j, AnalyticAt ℂ (fun s => Z s i j) 0) ∧
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), X s = Z s

/-- `A` is an isomorphism off the marked point of the curve of `h`, from the flat bundle with the
multipliers `R` to the one with the multipliers `R'`, that becomes holomorphic at this point when it
is multiplied with the loop `M`. -/
structure IsModification (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R R' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (M A : ℂ → Matrix (Fin N) (Fin N) ℂ) :
    Prop where
  isHolomorphicOffOrbit : ∀ i j, IsHolomorphicOffOrbit h fun z => A z i j
  det_eq_one : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (A z).det = 1
  map_generator : ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
    A ((markedGenerator h x • z : ℍ) : ℂ) * R x = R' x * A z
  isRegular : IsRegular fun s => A (Complex.I + s) * M s

/-- The loop at infinity of the line with the root `p`, a word for the matrix with the entries `s⁻¹`
and `-s` in the plane of `p`. -/
def endWord (p : {p : Fin N × Fin N // p.1 ≠ p.2}) : List (RootFactor N) :=
  [(p, -1, 1), (⟨p.1.swap, p.2.symm⟩, 1, -1), (p, -1, 1)]

/-- The irreducible bundles `ρ b` are the modifications of the bundle `ρ 0` on the conjugate of the
curve of `h` by the loops `1 + b s⁻¹ E_p`, and `ρ'` is the modification at infinity. -/
structure IsIrreducibleLine (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (ρ : ℂ → IrreducibleRep g N d)
    (ρ' : IrreducibleRep g N d) : Prop where
  exists_isModification : ∀ b, ∃ A, IsModification (mirrorMarking h) (values (tuple (ρ 0)))
    (values (tuple (ρ b))) (loopMatrix [(p, -1, b)]) A
  exists_isModification_end : ∃ A, IsModification (mirrorMarking h) (values (tuple (ρ 0)))
    (values (tuple ρ')) (loopMatrix (endWord p)) A

/-- The polar parts of the endomorphisms that become holomorphic somewhere on the line with the root
`p`, and of their sums: `a s⁻² E_p + s⁻¹ [E_p, y]`. -/
def IsLinePolar (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (X : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ (a : ℂ) (y : Matrix (Fin N) (Fin N) ℂ), IsRegular fun s =>
    X s - (Matrix.single p.1.1 p.1.2 (a * s ^ (-2 : ℤ)) +
      s⁻¹ • (Matrix.single p.1.1 p.1.2 1 * y - y * Matrix.single p.1.1 p.1.2 1))

/-- The flat bundle with the multipliers `R` on the curve of `h` has no traceless endomorphism,
other than zero, that is holomorphic off the marked point and has a polar part of the line with the
root `p` there. -/
def HasNoLineEndomorphism (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (p : {p : Fin N × Fin N // p.1 ≠ p.2}) : Prop :=
  ∀ Y : ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ i j, IsHolomorphicOffOrbit h fun z => Y z i j) →
    (∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (Y z).trace = 0) →
    (∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
      Y ((markedGenerator h x • z : ℍ) : ℂ) * R x = R x * Y z) →
    IsLinePolar p (fun s => Y (Complex.I + s)) → ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → Y z = 0

end LaszloRigidity

end
