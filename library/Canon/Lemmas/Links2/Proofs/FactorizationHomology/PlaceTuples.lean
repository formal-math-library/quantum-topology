/-
Tuples of points of the upper half plane and of discs as official configurations.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ConfigurationPaths
import Canon.Other.Proofs.Lemmas.FactorizationHomology.HalfPlaneTuples
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Tuples of points of the upper half plane and of discs

The proofs of the theorems on factorization homology move tuples of points of the plane that lie in
the upper half plane, or in given discs.  These are official configurations.

## Main definitions

* `Published2.Links.FactorizationHomology.halfPlaneTupleHomeomorph`: tuples of distinct points of
  the upper half plane.
* `Published2.Links.FactorizationHomology.centrePlacesHomeomorph`: places in a row of discs, the
  disc of each point being given.
-/

open _root_.FactorizationHomology.Bridge Set

noncomputable section

namespace Published2.Links.FactorizationHomology

/-- The tuples of distinct points of the upper half plane form the official configuration space: a
tuple is the configuration with the same points. -/
def halfPlaneTupleHomeomorph (r : ℕ) :
    Canon.HalfPlaneTuple r ≃ₜ TopCat.configurationSpace (Fin r) UpperHalfPlane where
  toFun z := ⟨fun i => ⟨z.1 i, z.2.2 i⟩, fun _ _ h => z.2.1 (congrArg UpperHalfPlane.coe h)⟩
  invFun c := ⟨fun i => c.1 i, fun _ _ h => c.2 (UpperHalfPlane.ext h), fun i => (c.1 i).coe_im_pos⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 <| continuous_pi fun i =>
    UpperHalfPlane.isEmbedding_coe.continuous_iff.2
      ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2 <| continuous_pi fun i =>
    UpperHalfPlane.continuous_coe.comp ((continuous_apply i).comp continuous_induced_dom)

/-- The places that small discs can have in `n` discs, when the disc of each is given, are the
official configurations of points of the `n` discs with these discs: the place of a small disc is
its point in its disc. -/
def centrePlacesHomeomorph {r n : ℕ} (f : Fin r → Fin n) :
    centrePlaces f ≃ₜ {c : TopCat.configurationSpace (Fin r) (Fin n × Metric.ball (0 : ℂ) 1) //
      ∀ i, (c.1 i).1 = f i} where
  toFun p := ⟨⟨fun i => (f i, ⟨p.1 i, mem_ball_zero_iff.2 (p.2.1 i)⟩), fun i j h =>
    by_contra fun hij => p.2.2 i j hij (congrArg Prod.fst h)
      (congrArg (fun x => (x.2 : ℂ)) h)⟩, fun _ => rfl⟩
  invFun c := ⟨fun i => (c.1.1 i).2, fun i => mem_ball_zero_iff.1 (c.1.1 i).2.2,
    fun i j hij hf h => hij (c.1.2 (Prod.ext ((c.2 i).trans (hf.trans (c.2 j).symm))
      (Subtype.ext h)))⟩
  left_inv _ := rfl
  right_inv c := Subtype.ext (Subtype.ext (funext fun i => Prod.ext (c.2 i).symm rfl))
  continuous_toFun := continuous_induced_rng.2 <| continuous_induced_rng.2 <| continuous_pi fun i =>
    continuous_const.prodMk (((continuous_apply i).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := continuous_induced_rng.2 <| continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_snd.comp
      ((continuous_apply i).comp (continuous_induced_dom.comp continuous_subtype_val)))

end Published2.Links.FactorizationHomology
