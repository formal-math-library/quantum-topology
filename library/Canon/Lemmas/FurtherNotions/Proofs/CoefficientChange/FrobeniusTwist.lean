/-
The quantum Frobenius functor carries the identity twist to the twist of the R-matrix.
-/
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.BoundaryTwist
import Canon.Lemmas.StatementNotions.SmallHopf.Ribbon
import Canon.QuantumGroup.FrobeniusAdjunction

/-!
# Twists and the quantum Frobenius functor

The symmetric category `Rep(G)` is balanced with the identity as its twist, and `Rep_q(G)` with the
twist of the R-matrix.  If the chosen root of `q` has the `ℓ`-th power `1`, for the order `ℓ` of
`q`, then restriction along Lusztig's quantum Frobenius homomorphism respects these twists.  So it
acts on factorisation homology.

## Main definitions

* `FurtherNotions.CoefficientChange.classicalBalanced`, `FurtherNotions.CoefficientChange.lusztigBalanced`:
  the two balancings.

## Main results

* `FurtherNotions.CoefficientChange.balancing_frobeniusPullback`: the twist of a pulled back module.
* `FurtherNotions.CoefficientChange.map_twist_frobeniusPullback`: the functor respects the twists.
* `FurtherNotions.CoefficientChange.isTwistOf_lusztigBalanced`: the twist on duals.
-/

open CategoryTheory MonoidalCategory Limits QuantumGroup ChainFactorization
open Canon FurtherNotions.ModuliAlgebra FactorizationHomology.Bridge

noncomputable section

namespace FurtherNotions.CoefficientChange

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The symmetric category `Rep(G)`, balanced with the identity as its twist. -/
instance classicalBalanced : BalancedBraided (ClassicalRep G ℂ) :=
  HalfPlane.balancedOfTwist (Iso.refl _) fun X Y => by simp

variable (D : RibbonDatum G ℂ q)

/-- `Rep_q(G)` with the braiding of the R-matrix, balanced with its twist. -/
@[instance_reducible]
def lusztigBalanced :
    letI := braided D
    BalancedBraided (LocallyFiniteLusztigRep G ℂ q) :=
  letI := braided D
  HalfPlane.balancedOfTwist (balancing D) (isTwist_balancing D)

variable {D} (hq : G.IsFrobeniusOrder q)

/-- `Fr^*` preserves colimits, as it has a right adjoint. -/
instance preservesColimits_frobeniusPullback :
    PreservesColimitsOfSize.{0, 0} (ReductiveDatum.frobeniusPullback hq) :=
  (ReductiveDatum.pullbackPushforwardAdjunction hq).leftAdjoint_preservesColimits

include hq

/-- The inverse square of the twist on a dual is the transpose of `twistSqInv`. -/
theorem isTwistOf_lusztigBalanced (hD : D.qRoot ^ orderOf q = 1) :
    letI := braided D
    letI := lusztigBalanced D
    IsTwistOf D :=
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  isTwistOf_of_extends (fun X => ((StatementNotions.SmallHopf.isRibbon_braidTwist
    (RibbonDatum.bicharacter_nsmul_left hD)).2 X).symm) (fun _ _ f => comp_balancing D f)
    (isTwist_balancing D)

variable (hD : D.qRoot ^ orderOf q = 1)
include hD

/-- **The twist of a pulled back module** is the identity. -/
theorem balancing_frobeniusPullback (V : ClassicalRep G ℂ) :
    (balancing D).hom.app ((ReductiveDatum.frobeniusPullback hq).obj V) = 𝟙 _ := by
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (LinearMap.ext fun v => ?_))
  obtain ⟨A, f, a, hA, rfl⟩ := ReductiveDatum.exists_free_hom_of_mem_smallInvariants hq _
    (ReductiveDatum.mem_smallInvariants_pullback hq V v)
  have h := congrArg (fun u => u.1 a) (comp_balancing D f)
  rw [StatementNotions.SmallHopf.braidTwist_app_eq_id (RibbonDatum.bicharacter_nsmul_left hD) hA]
    at h
  exact h

/-- **The quantum Frobenius functor respects the twists.** -/
theorem map_twist_frobeniusPullback (V : ClassicalRep G ℂ) :
    letI := braided D
    letI := lusztigBalanced D
    (ReductiveDatum.frobeniusPullback hq).map (BalancedBraided.twist V).hom =
      (BalancedBraided.twist ((ReductiveDatum.frobeniusPullback hq).obj V)).hom :=
  ((ReductiveDatum.frobeniusPullback hq).map_id V).trans
    (balancing_frobeniusPullback hq hD V).symm

end FurtherNotions.CoefficientChange

end
