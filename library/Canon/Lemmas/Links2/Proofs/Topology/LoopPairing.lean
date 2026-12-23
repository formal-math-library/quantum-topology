/-
The pairing of maps to the circle with loops: the proofs and the official one.
-/
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Published2.Bruschlinsky.WindingPairing

/-!
# The pairing of maps to the circle with loops

The group `Bruschlinsky.H1 X` of the proofs is that of the maps from `X` to the circle modulo the
maps with a continuous logarithm, which are those homotopic to the constant map.  It is the official
Bruschlinsky group, and the pairings with the classes of loops agree.

## Main statements

* `Published2.Links.Topology.bruschlinskyEquiv`: the isomorphism of the two groups, for every space.
* `Published2.Links.Topology.windingPairing_bruschlinskyEquiv`: the two pairings agree.
-/

noncomputable section

open Published2.Bruschlinsky

namespace Published2.Links.Topology

variable {X : Type*} [TopologicalSpace X]

/-- A map to the circle has a continuous logarithm if and only if it is homotopic to the constant
map `1`. -/
theorem isNull_iff_homotopic_one (u : C(X, Circle)) :
    _root_.Bruschlinsky.IsNull u ↔ ContinuousMap.Homotopic 1 u := by
  refine ⟨fun ⟨θ, hθ⟩ => ⟨{
    toFun p := Circle.exp (p.1 * θ p.2)
    continuous_toFun := by fun_prop
    map_zero_left x := by simp
    map_one_left x := by simp [hθ] }⟩, fun h => ?_⟩
  exact (_root_.Bruschlinsky.isNull_iff_of_homotopic h).1 _root_.Bruschlinsky.isNull_one

variable (X) in
/-- The homotopy class of a map to the circle, as a homomorphism. -/
def officialClassHom : Additive C(X, Circle) →+ BruschlinskyGroup X :=
  MonoidHom.toAdditive (homotopyCon X).mk'

variable (X) in
/-- The maps to the circle with a continuous logarithm are those of trivial homotopy class. -/
theorem ker_officialClassHom :
    (_root_.Bruschlinsky.nullSubgroup X).toAddSubgroup = (officialClassHom X).ker := by
  ext u
  exact (isNull_iff_homotopic_one u.toMul).trans ((homotopyCon X).eq.symm.trans eq_comm)

variable (X) in
/-- **The classes of maps to the circle in the proofs form the official Bruschlinsky group**, for
every space `X`. -/
def bruschlinskyEquiv : _root_.Bruschlinsky.H1 X ≃+ BruschlinskyGroup X :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_officialClassHom X)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (officialClassHom X)
      (homotopyCon X).mk'_surjective)

/-- The isomorphism takes the class of a map to the circle to the official class of the map. -/
@[simp]
theorem bruschlinskyEquiv_cls (u : C(X, Circle)) :
    bruschlinskyEquiv X (_root_.Bruschlinsky.cls u) = homotopyClass u :=
  rfl

/-- **The pairing of the proofs is the official one**, for every space and every base point. -/
theorem windingPairing_bruschlinskyEquiv (x : X) (h : _root_.Bruschlinsky.H1 X) :
    windingPairing x (bruschlinskyEquiv X h) = _root_.Bruschlinsky.loopPairing x h := by
  obtain ⟨u, rfl⟩ := _root_.Bruschlinsky.cls_surjective h
  refine _root_.Bruschlinsky.addMonoidHom_ext_of fun γ => ?_
  exact congrArg Multiplicative.toAdd (Circle.ofAdd_round_monodromy_exp (u x) _)

end Published2.Links.Topology
