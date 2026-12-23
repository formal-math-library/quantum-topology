import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad
import Canon.InfinityCat.CorrespondenceFamily
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Colours, operations and points of the line for tests of tuples

Two labels in two clusters, the identity operation of a colour, and rational points of the line.
-/

namespace LanglandsStatement.RepresentationPointsFixtures

universe u

open CategoryTheory Limits Opposite InfinityCat AlgebraicGeometry

noncomputable section

/-- Two labels, each a cluster of its own. -/
def apart : FactorisationColour.{u + 1} where
  size := 1
  cluster := ⊥
  isHecke := true

/-- The identity operation of a colour. -/
def identityOperation (c : FactorisationColour.{u + 1}) :
    Operation FactorisationOperad.toFinPtd.{u + 1} where
  src := ⟨FinPtd.of 1, fun _ => c⟩
  tgt := ⟨FinPtd.of 1, fun _ => c⟩
  hom := 𝟙 _
  root := (0 : Fin 1)

variable (k : Type u) [Field k]

/-- The line. -/
def line : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Polynomial k)))

variable {k}

/-- A rational point of the line. -/
def linePoint (a : k) : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ line k :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Polynomial.aeval a)).op

/-- The spectrum of `k` is the residue field at its point. -/
theorem isIso_residue (t : ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left) :
    IsIso (((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.fromSpecResidueField t) := by
  have key : ∀ t : Spec (CommRingCat.of k),
      IsIso ((Spec (CommRingCat.of k)).fromSpecResidueField t) := fun t => by
    have : IsClosedImmersion ((Spec (CommRingCat.of k)).fromSpecResidueField t) :=
      .of_isPreimmersion _ (isClosed_discrete _)
    have : Surjective ((Spec (CommRingCat.of k)).fromSpecResidueField t) :=
      ⟨fun x ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
    exact isIso_of_isClosedImmersion_of_surjective _
  exact key t

/-- `Spec k` has a point. -/
theorem nonempty_point : Nonempty ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left :=
  ⟨(default : Spec (CommRingCat.of k))⟩

/-- Different values give different points of the line. -/
theorem linePoint_left_injective : Function.Injective fun a : k => (linePoint a).left := fun a b h => by
  have e := Spec.map_injective h
  exact (Polynomial.aeval_X a).symm.trans
    ((congrArg (fun φ => φ.hom (Polynomial.X : Polynomial k)) e).trans (Polynomial.aeval_X b))

end

end LanglandsStatement.RepresentationPointsFixtures
