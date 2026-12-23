/-
Maps of homotopy quotients along the powers of the torus.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Tower

/-!
# Powers of the torus

A map that turns the action of the multiplicative group into that of the `k`-th powers induces a map
of the homotopy quotients.

## Main definitions

* `GromovWitten.powerQuotientMap`: the map of the homotopy quotients.
-/

open StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- The powers of sequences. -/
def seqPow (k : ℕ) : C(NonzeroSeq, NonzeroSeq) :=
  ⟨fun v => ⟨v.1 ^ k, fun h => v.2 (BoundedContinuousFunction.ext fun i =>
    eq_zero_of_pow_eq_zero (DFunLike.congr_fun h i))⟩, by fun_prop⟩

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] [MulAction (Unit → ℂˣ) P]
  [MulAction (Unit → ℂˣ) P']

/-- **Powers of the torus**: a map that turns the action into that of the `k`-th powers, on the
homotopy quotients. -/
def powerQuotientMap (k : ℕ) (g : C(P, P')) (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t ^ k • g x) :
    C(HomotopyQuotient Unit P, HomotopyQuotient Unit P') :=
  CharacterFrame.orbitSpaceLift
    (((powMonoidHom k).comp (Subgroup.subtype ⊤)).codRestrict ⊤ fun _ => Subgroup.mem_top _)
    ⟨fun x => (g x.1, fun i => seqPow k (x.2 i)), by fun_prop⟩
    fun t x => Prod.ext (hg t.1 x.1) (funext fun i => Subtype.ext (smul_pow (t.1 i : ℂ) _ k))

end GromovWitten
