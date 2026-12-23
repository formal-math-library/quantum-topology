import Canon.Lemmas.FurtherNotions.FermionTwist.Sides
import Canon.Lemmas.Supergeometry.Line.EmptyLocus

/-!
# The ends of a bordism

## Main definitions

* `FurtherNotions.End B s`: the points of the cores of the two objects of the bordism `B` over the
  parameter `s`.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

variable {S : Supermanifold.{0}}

section Ends

variable {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)

/-- The ends of a bordism over a parameter: the points of the cores of its two objects. -/
abbrev End (_ : LineBordism Y₀ Y₁) (s : S.space) : Type :=
  {y : range Y₀.incl // Y₀.proj y.1 = s} ⊕ {y : range Y₁.incl // Y₁.proj y.1 = s}

variable {B} {s : S.space}

/-- The end as a point of the core of the bordism. -/
def End.point : End B s → {x : B.core // B.family.proj x.1 = s}
  | .inl y => ⟨B.incoming.toFun y.1, (B.proj_incoming y.1).trans y.2⟩
  | .inr y => ⟨B.outgoing.toFun y.1, (B.proj_outgoing y.1).trans y.2⟩

/-- The sign of an end: one if time runs from the end into the bordism. -/
def End.sign : End B s → ℤˣ
  | .inl y => -sideSign Y₀ y.1
  | .inr y => sideSign Y₁ y.1

end Ends

end FurtherNotions

end
