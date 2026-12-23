/-
The dots of a pair with a mark.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Maps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Lines
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Pairs

/-!
# Dots of marked pairs

A pair of submanifolds whose mark is a tuple of singular matrices has a dot for every matrix of the
tuple.

## Main definitions

* `SeidelSmith.MarkedPair.HasDots P F V`: `V` is the cohomology of the pair `P` with these dots.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] MarkedPair.topologicalSpace MarkedPair.chartedSpace
  MarkedPair.isManifold

variable {m : ℕ} {F : Type} [Field F]

/-- The space `V` is the cohomology of the pair `P`, with the dots of the slopes of the matrices of
its mark. -/
def MarkedPair.HasDots (P : MarkedPair (Fin m → Matrix (Fin 2) (Fin 2) ℂ)) (F : Type) [Field F]
    (V : DottedSpace F) : Prop :=
  ∃ hv : ∀ k i j, ContMDiff 𝓘(ℝ, Fin P.dim → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => P.mark x k i j,
    SeidelSmith.HasDots F P.path P.fst P.snd P.degree
      (fun k => lineCondition (fun x => P.mark x k) (hv k)) V

/-- The cohomology with dots is unique. -/
theorem MarkedPair.HasDots.isSame {P : MarkedPair (Fin m → Matrix (Fin 2) (Fin 2) ℂ)}
    {V W : DottedSpace F} (hV : P.HasDots F V) (hW : P.HasDots F W) : V.IsSame W 0 := by
  obtain ⟨_, hV⟩ := hV
  obtain ⟨_, hW⟩ := hW
  exact SeidelSmith.HasDots.isSame hV hW

end SeidelSmith
