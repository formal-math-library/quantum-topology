import Canon.Lemmas.HigherCat.GammaSmashLeftUnit
import Canon.Published2.SegalGamma.Smash

/-!
# The left unit of the smash product on Segal's category

The proofs identify `⟨1⟩ ∧ ⟨m⟩` with `⟨m⟩` through finite pointed sets.  The isomorphism is the
official left unit isomorphism `Published2.SegalGamma.oneSmashIso` of the smash product.
-/

open CategoryTheory HigherCat

namespace Published2.Links.SegalGamma

/-- **The left unit isomorphisms of the smash product on Segal's category agree.** -/
theorem oneSmashRightIso_eq :
    HigherCat.SegalGamma.oneSmashRightIso = Published2.SegalGamma.oneSmashIso := by
  refine Iso.ext (NatTrans.ext (funext fun (m : ℕ) => ?_))
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => Fin.ext ?_))
  refine (HigherCat.SegalGamma.oneSmashRightIso_hom_app_hom_toFun_val m x).trans ?_
  refine Fin.cases rfl (fun i : Fin (1 * m) => ?_) x
  exact congrArg (· + 1) (Nat.mod_eq_of_lt (lt_of_lt_of_eq i.isLt (Nat.one_mul m))).symm

end Published2.Links.SegalGamma
