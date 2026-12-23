/-
Classes of maps to the circle: the group of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Topology.CircleEuler
import Canon.Published2.Bruschlinsky

/-!
# Classes of maps to the circle

The group `Canon.CircleMaps.CircleClasses X` of the proofs is that of the maps from `X` to the
circle modulo the maps with a real lift.  By the lifting of homotopies along `ℝ ⟶ S¹` these are the
maps that are homotopic to the constant one, so the group is the official Bruschlinsky group of the
homotopy classes of maps to the circle.

## Main results

* `Published2.Links.Topology.circleClassesEquiv`: the isomorphism, for every space.
* `Published2.Links.Topology.circleClassesEquiv_circleClass`: it takes the class of a map to the
  official class.
* `Published2.Links.Topology.circleClassesEquiv_classesPullback`: it respects the homomorphisms that
  continuous maps induce.
-/

noncomputable section

open Canon.CircleMaps Published2.Bruschlinsky

namespace Published2.Links.Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map to the circle has a real lift if and only if it is homotopic to the constant map `1`. -/
theorem homotopic_one_iff (f : C(X, Circle)) :
    ContinuousMap.Homotopic 1 f ↔ ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  constructor
  · rintro ⟨H⟩
    have h₀ : ∀ x, H.toContinuousMap (0, x) = Circle.exp ((0 : C(X, ℝ)) x) := fun x => by
      simp
    let L := Circle.isCoveringMap_exp.liftHomotopy H.toContinuousMap 0 h₀
    refine ⟨L.comp ⟨fun x => (1, x), by fun_prop⟩, fun x => ?_⟩
    have h := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H.toContinuousMap 0 h₀) (1, x)
    exact h.trans (by simp)
  · rintro ⟨θ, hθ⟩
    exact ⟨{
      toFun p := Circle.exp (p.1 * θ p.2)
      continuous_toFun := by fun_prop
      map_zero_left x := by simp
      map_one_left x := by simp [hθ] }⟩

variable (X) in
/-- The homotopy class of a map to the circle, as a homomorphism. -/
def homotopyClassHom : Additive C(X, Circle) →+ BruschlinskyGroup X :=
  MonoidHom.toAdditive (homotopyCon X).mk'

variable (X) in
/-- The maps to the circle with a real lift are those of trivial homotopy class. -/
theorem ker_homotopyClassHom : (expMap X).range = (homotopyClassHom X).ker := by
  ext f
  refine (QuotientAddGroup.eq_zero_iff f).symm.trans
    ((circleClass_eq_zero_iff f.toMul).trans ((homotopic_one_iff f.toMul).symm.trans ?_))
  exact (homotopyCon X).eq.symm.trans eq_comm

variable (X) in
/-- **The classes of maps to the circle in the proofs form the official Bruschlinsky group**, for
every space `X`. -/
def circleClassesEquiv : CircleClasses X ≃+ BruschlinskyGroup X :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_homotopyClassHom X)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (homotopyClassHom X)
      (homotopyCon X).mk'_surjective)

/-- The isomorphism takes the class of a map to the circle to the official class of the map. -/
@[simp]
theorem circleClassesEquiv_circleClass (f : C(X, Circle)) :
    circleClassesEquiv X (circleClass f) = homotopyClass f :=
  rfl

/-- The isomorphism respects the homomorphisms that a continuous map induces. -/
theorem circleClassesEquiv_classesPullback (φ : C(X, Y)) (u : CircleClasses Y) :
    circleClassesEquiv X (classesPullback φ u) = pullback φ (circleClassesEquiv Y u) := by
  obtain ⟨f, rfl⟩ := circleClass_surjective u
  rfl

end Published2.Links.Topology
