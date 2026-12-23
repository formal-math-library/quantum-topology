import Canon.Lemmas.Links.Proofs.LieBialgebra.DrinfeldYetter
import Canon.Lemmas.Quantization.DrinfeldYetter.Enveloping
import Canon.Published.LieBialgebra.EnvelopingModule

/-!
# The enveloping algebra of a Lie bialgebra as a Drinfeld–Yetter module

The enveloping algebra `U(g)` of a Lie bialgebra `g` with cobracket `δ` has the action by left
multiplication and a coaction that kills `1`. On `g` the coaction `LieBialgebra.envCoact` is the
cobracket and that of `Published.LieBialgebra.envelopingModule` is its negative. So the first is the
negative of the second, or the second for the opposite cobracket `-δ`. The dimodule
`LieBialgebra.envDimod` is accordingly the Drinfeld–Yetter module
`Published.LieBialgebra.envelopingModule` of the Lie bialgebra with the opposite cobracket, as for
all dimodules.

## Main results

* `Published.Links.EnvelopingModule.envCoact_eq`: the coactions, for opposite cobrackets.
* `Published.Links.EnvelopingModule.envCoact_eq_neg`: the coactions, over one Lie bialgebra.
* `Published.Links.EnvelopingModule.envDimod_eq`: the modules.
-/

open TensorProduct UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Published.Links.EnvelopingModule

open Published.LieBialgebra Published.Links.DrinfeldYetter

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] (L : LieBialgebra k g)

/-- The coaction for the opposite cobracket is the negative one. -/
theorem coaction_opposite :
    (envelopingModule (opposite L)).coaction = -(envelopingModule L).coaction := by
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.neg_apply]
  induction u using UniversalEnvelopingAlgebra.induction_left with
  | one => simp [envelopingModule]
  | add a c ha hc => rw [map_add, map_add, ha, hc, neg_add]
  | smul c a ha => rw [map_smul, map_smul, ha, smul_neg]
  | ι_mul x a ha =>
    refine ((envelopingModule (opposite L)).coaction_lie x a).trans
      (Eq.trans ?_ (congrArg Neg.neg ((envelopingModule L).coaction_lie x a).symm))
    rw [ha, lie_neg, opposite_cobracket, LinearMap.neg_apply, neg_tmul, map_neg, map_neg]
    abel

/-- **The coactions on the enveloping algebra.** The coaction `LieBialgebra.envCoact` of a Lie
bialgebra is the coaction of `Published.LieBialgebra.envelopingModule` for the Lie bialgebra with the
opposite cobracket. -/
theorem envCoact_eq :
    _root_.LieBialgebra.envCoact L = (envelopingModule (opposite L)).coaction := by
  refine LinearMap.ext fun u => ?_
  induction u using UniversalEnvelopingAlgebra.induction_left with
  | one => simp [envelopingModule, _root_.LieBialgebra.envCoact_one]
  | add a c ha hc => rw [map_add, map_add, ha, hc]
  | smul c a ha => rw [map_smul, map_smul, ha]
  | ι_mul x a ha =>
    rw [_root_.LieBialgebra.envCoact_ι_mul, ha]
    refine Eq.trans ?_ ((envelopingModule (opposite L)).coaction_lie x a).symm
    rw [lie_eq, opposite_cobracket, LinearMap.neg_apply, neg_tmul, map_neg, map_neg, sub_neg_eq_add,
      ← insertAct_act]
    rfl

/-- Over one Lie bialgebra the coaction `LieBialgebra.envCoact` is the negative of that of
`Published.LieBialgebra.envelopingModule`. -/
theorem envCoact_eq_neg : _root_.LieBialgebra.envCoact L = -(envelopingModule L).coaction :=
  (envCoact_eq L).trans (coaction_opposite L)

/-- **The enveloping algebra as a Drinfeld–Yetter module.** The dimodule `LieBialgebra.envDimod` of
a Lie bialgebra is the Drinfeld–Yetter module `Published.LieBialgebra.envelopingModule` of the Lie
bialgebra with the opposite cobracket, under the correspondence of all dimodules with
Drinfeld–Yetter modules, which keeps the action and the coaction. -/
theorem envDimod_eq :
    equiv L (UniversalEnvelopingAlgebra k g)
        ⟨envelopingLieRingModule, envelopingLieModule, envelopingModule (opposite L)⟩ =
      _root_.LieBialgebra.envDimod L := by
  have h := envCoact_eq L
  change toDimodule (envelopingModule (opposite L)) = _
  simp only [toDimodule, _root_.LieBialgebra.envDimod, h]
  rfl

end Published.Links.EnvelopingModule
