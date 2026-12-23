/-
The lasagna machine over a commutative ring: order (theories of links).
-/
import Canon.Lemmas.KhovanovStudies.RingMachine.Sign
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Moves

/-!
# Over a commutative ring: order

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Order`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.linkCast_relabel`: comparisons of equal sets commute with the identification.
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {ι ι' : Type}

namespace CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq ι] [DecidableEq ι']

variable (Y : CappedSystem P ι') (e : ι ≃ ι') {p : P} {a : ι' → ℝ}

variable [FiniteDimensional ℝ P] {k : Type} [CommRing k] {A : SpaceTheory k}

omit [FiniteDimensional ℝ P] in
/-- Comparisons of equal sets commute with the identification. -/
theorem linkCast_relabel {K K' : Finset ι'} (hK : K = K') {q : P × ℝ}
    (hr : (Y.family K).IsRegular q) (hr' : (Y.family K').IsRegular q) {L : SpaceLink}
    (h₀ : (Y.family K).IsLevelLink q L) (h₀' : (Y.family K').IsLevelLink q L)
    (hL : Y.IsLevel K q) (hL' : Y.IsLevel K' q) (n : ℤ) (x : A.space L n) :
    CappedSystem.linkCast Y A hK hL hL' n (A.relabel hr h₀ (Y.isLevelLink_link hL) n x) =
      A.relabel hr' h₀' (Y.isLevelLink_link hL') n x := by
  subst hK
  rfl

end CappedSystem

end KhovanovStudies.RingMachine

end
