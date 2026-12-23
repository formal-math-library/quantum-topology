/-
Systems over the sides from classes of isomorphisms with one member for each pair of vertices.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.AtRest.Proofs.SurfaceClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.SideSystem

/-!
# Systems from classes of isomorphisms

A class of isomorphisms over the surfaces which has at most one member for each pair of vertices is a
system over the sides.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSurfaceClass.system`: the system of such a class.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceClass.eq_iso_system`: its isomorphisms are the members of
  the class.
-/

open FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open scoped Polynomial

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

namespace IsSurfaceClass

variable {C : ∀ n n' : FloerVertex X f s, (n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop}
  (hC : IsSurfaceClass C) (hu : ∀ {n n' m m'}, C n n' m → C n n' m' → m = m')

/-- **The system of a class** with at most one isomorphism for each pair of vertices. -/
def system : SideSystem X f s where
  iso n n' h := (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h)).choose
  iso_trans n n' n'' h h' := hu
    (hC.trans (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h)).choose_spec
      (hC.exists_of_lowerBody_eq n' n'' (lowerBody_eq_of_side_eq h')).choose_spec)
    (hC.exists_of_lowerBody_eq n n'' (lowerBody_eq_of_side_eq (h.trans h'))).choose_spec
  iso_push hs n n' h h' := hu
    (hC.push hs (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h)).choose_spec)
    (hC.exists_of_lowerBody_eq _ _ (lowerBody_eq_of_side_eq h')).choose_spec
  eq_iso n n' hΨ m hm h := by
    obtain ⟨-, k, hk, -⟩ := id hm
    obtain ⟨m', hm', hb⟩ := exists_isTautologicalMap (hΨ.pushesForward s) (n := n) (n' := n')
      ⟨k, hk⟩
    obtain rfl := hm.unique hm'
    exact congrArg LinearEquiv.toLinearMap (hu
      (hC.of_isSideIsotopy hΨ (m := LinearEquiv.ofBijective m hb) hm)
      (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h)).choose_spec)

/-- The isomorphisms of the system are the members of the class. -/
theorem eq_iso_system {n n' : FloerVertex X f s} {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : C n n' m) (h : n.side = n'.side) : m = (hC.system hu).iso n n' h :=
  hu hm (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h)).choose_spec

end IsSurfaceClass

end FurtherProofs.FloerNaturality

end
