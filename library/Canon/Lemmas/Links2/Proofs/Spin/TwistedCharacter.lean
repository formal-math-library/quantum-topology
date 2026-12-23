/-
Twisted characters of surfaces: those of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Spin.SpinStructure
import Canon.Other.Proofs.Skein.TwistedCharacter
import Canon.Published2.TwistedCharacter

/-!
# Twisted characters of surfaces

A twisted character of a connected surface is the class of a pair of an `SL₂(ℂ)`-character and a
spin structure.  The two notions of a spin structure agree, and with them the pairs with the same
class, the twisted characters and their values on closed curves.

## Main results

* `Published2.Links.TwistedCharacter.areTwistRelated_iff`: pairs related by a twist.
* `Published2.Links.TwistedCharacter.varietyEquiv`: the twisted characters correspond.
* `Published2.Links.TwistedCharacter.varietyEquiv_mk`: the class of a pair.
* `Published2.Links.TwistedCharacter.traceMap_varietyEquiv`,
  `Published2.Links.TwistedCharacter.curveTrace_varietyEquiv`: the values on closed curves.
-/

open scoped Manifold ContDiff
open CharacterVariety Manifold Manifold.PuncturedTangentBundle Published2.Links.Spin

noncomputable section

namespace Published2.Links.TwistedCharacter

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}

/-- **Pairs related by a twist**: a class of `H¹(S; ℤ/2)` carries one pair of a character and a spin
structure to another in the sense of the proofs exactly when it does so officially. -/
theorem areTwistRelated_iff
    (p q : characterSet (FundamentalGroup S (proj v₀)) × Canon.SpinStructure v₀) :
    Canon.AreTwistRelated p q ↔ Published2.TwistedCharacter.AreTwistRelated
      (p.1, spinStructureEquiv v₀ p.2) (q.1, spinStructureEquiv v₀ q.2) :=
  exists_congr fun _ => and_congr Iff.rfl
    ⟨fun h g => by rw [h]; rfl, fun h => (spinStructureEquiv v₀).injective
      (Surface.SpinStructureB.ext (MonoidHom.ext h))⟩

/-- **The twisted characters of a connected surface agree.** -/
def varietyEquiv : Canon.TwistedCharacterVariety v₀ ≃ Skein.TwistedCharacterVariety I S v₀ :=
  Quot.congr ((Equiv.refl _).prodCongr (spinStructureEquiv v₀)) fun _ _ =>
    exists_congr fun _ => and_comm.trans
      (and_congr (spinStructureEquiv v₀).injective.eq_iff.symm Iff.rfl)

/-- **The class of a pair** of a character and a spin structure corresponds to the official one. -/
theorem varietyEquiv_mk (χ : characterSet (FundamentalGroup S (proj v₀)))
    (σ : Canon.SpinStructure v₀) : varietyEquiv (Canon.TwistedCharacterVariety.mk χ σ) =
      Published2.TwistedCharacter.ofPair χ (spinStructureEquiv v₀ σ) :=
  rfl

/-- **The trace maps agree**: the value of a twisted character on a knot. -/
theorem traceMap_varietyEquiv (r : Canon.TwistedCharacterVariety v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    Published2.TwistedCharacter.traceMap (varietyEquiv r) g = r.traceMap g := by
  induction r using Quot.ind with
  | _ p => exact neg_neg _

/-- **The traces agree**: the trace of a twisted character on a closed curve. -/
theorem curveTrace_varietyEquiv (r : Canon.TwistedCharacterVariety v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    Published2.TwistedCharacter.curveTrace (varietyEquiv r) g = r.twistedTrace g :=
  neg_eq_iff_eq_neg.1 (traceMap_varietyEquiv r g)

end Published2.Links.TwistedCharacter

end
