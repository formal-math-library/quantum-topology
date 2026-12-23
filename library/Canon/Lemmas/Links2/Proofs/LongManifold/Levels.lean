import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Spaces
import Canon.Lemmas.Links2.Proofs.LongManifold.Cuts
import Canon.Published2.LongManifold.Levels

/-!
# The simplicial spaces of long manifolds with cuts in the proofs

The proofs have their own families of long manifolds with cuts, which are the official ones.  So the
simplicial sets of the families over extended simplices and the simplicial spaces that these form
are isomorphic to the official ones, and so are those of the families that are products near their
cuts.

## Main definitions

* `Published2.Links.LongManifold.longCutsLevelIso`, `Published2.Links.LongManifold.longCutsIso`
* `Published2.Links.LongManifold.straightCutsLevelIso`,
  `Published2.Links.LongManifold.straightCutsIso`
-/

open Bundle CategoryTheory

namespace Published2.Links.LongManifold

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] (d p : ℕ)

/-- **Long manifolds with cuts.**  The simplicial set of long manifolds with `p + 1` cuts in the
proofs is isomorphic to the official one: each family goes to itself. -/
def longCutsLevelIso : CobordismProgram.LongManifold.longCutsLevel F E d p ≅
    Published2.LongManifold.longCutsLevel F E d p :=
  NatIso.ofComponents (fun _ => longCutsEquiv.toIso) fun _ => rfl

/-- The simplicial space of long manifolds with cuts in the proofs is isomorphic to the official
one: each family goes to itself. -/
def longCutsIso : CobordismProgram.LongManifold.longCuts F E d ≅
    Published2.LongManifold.longCuts F E d :=
  NatIso.ofComponents (fun P => longCutsLevelIso F E d P.unop.len) fun _ => rfl

/-- **Straight long manifolds with cuts.**  The simplicial set of the long manifolds with `p + 1`
cuts that are products near their cuts in the proofs is isomorphic to the official one: each family
goes to itself. -/
def straightCutsLevelIso : CobordismProgram.LongManifold.straightCutsLevel F E d p ≅
    Published2.LongManifold.straightCutsLevel F E d p :=
  NatIso.ofComponents
    (fun _ => (longCutsEquiv.subtypeEquiv fun _ => isStraight_longCutsEquiv_iff).toIso) fun _ => rfl

/-- The simplicial space of the long manifolds with cuts that are products near their cuts in the
proofs is isomorphic to the official one: each family goes to itself. -/
def straightCutsIso : CobordismProgram.LongManifold.straightCuts F E d ≅
    Published2.LongManifold.straightCuts F E d :=
  NatIso.ofComponents (fun P => straightCutsLevelIso F E d P.unop.len) fun _ => rfl

end Published2.Links.LongManifold
