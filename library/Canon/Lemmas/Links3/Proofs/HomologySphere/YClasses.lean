import Canon.Bridge.Proofs.Clasper.YClasses
import Canon.Lemmas.SharedLemmasB.Proofs.YSurgery

/-!
# Classes of homology spheres under `Y_n`-equivalence

`Canon.SphereYClass n` and `Clasper.HomologySphereYClass n` are the sets of classes of oriented
integral homology 3-spheres under `Y_n`-equivalence.  The first has claspers over box charts and
homeomorphisms, the second claspers over star charts and diffeomorphisms.  The two sets agree, and
so do the classes of one homology sphere in them.

## Main results

* `Published3.Links.yEquivalent_toOther_iff`: the two equivalences agree on connected manifolds.
* `Published3.Links.yClassEquiv`: the two sets of classes are in bijection.
* `Published3.Links.yClassEquiv_mk`: the bijection carries the class of a homology sphere to its
  class.
-/

namespace Published3.Links

/-- `Y_n`-equivalence of connected closed oriented 3-manifolds, by claspers over star charts and
diffeomorphisms, is `Y_n`-equivalence by claspers over box charts and homeomorphisms. -/
theorem yEquivalent_toOther_iff {n : ℕ} {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] :
    Clasper.YEquivalent n M N ↔ Canon.IsYEquivalent n M.toOther N.toOther :=
  Clasper.yEquivalent_iff_other (fun _ _ _ => SharedLemmasB.isYSurgery_toOther_iff.2)
    fun _ _ _ => SharedLemmasB.isYSurgery_toOther_iff.1

/-- The bijection between the two sets of classes of homology spheres under `Y_n`-equivalence. -/
noncomputable def yClassEquiv (n : ℕ) : Clasper.HomologySphereYClass n ≃ Canon.SphereYClass n :=
  Clasper.HomologySphereYClass.otherEquiv fun _ _ _ => yEquivalent_toOther_iff

/-- The bijection carries the class of a homology sphere to the class of the same homology
sphere. -/
theorem yClassEquiv_mk (n : ℕ) (M : BordismB.ClosedOrientedManifold 3)
    (h : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier) :
    yClassEquiv n (Clasper.HomologySphereYClass.mk n M h) =
      Canon.SphereYClass.mk n (Clasper.homologySphereEquivOther ⟨M, h⟩) :=
  rfl

/-- Every class in the sense of `Canon.SphereYClass` is the image of the class of the same homology
sphere. -/
theorem yClassEquiv_symm_mk (n : ℕ) (M : Canon.OrientedHomologySphere) :
    (yClassEquiv n).symm (Canon.SphereYClass.mk n M) =
      Clasper.HomologySphereYClass.mk n (.ofOther M.toClosedOrientedManifold)
        (Clasper.homologySphereEquivOther.symm M).2 :=
  rfl

end Published3.Links
