import Canon.CobordismLow.Framed.Surface
import Canon.Other.Proofs.TQFT.Extended.SubmanifoldChart

/-!
# Charts of submanifolds of normed spaces

The proofs on extended field theories use smooth parametrisations of a piece of a subset of a normed
space, with a smooth retraction onto the parameters. They are the official charts, for every subset
of every real normed space and in every dimension; so the submanifolds and the tangent frames agree
too.
-/

namespace Published2.Links.Submanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {S : Set V}

/-- The charts of a subset in the proofs are the official charts: the parameters, the source, the
parametrisation and the retraction are the same. -/
def submanifoldChartEquiv : Canon.SubmanifoldChart d S ≃ CobordismLow.SubmanifoldChart d S where
  toFun c := { c with }
  invFun c := { c with }

/-- The official chart of a chart of the proofs has the same set of parameters, the same source, the
same parametrisation and the same retraction. -/
theorem submanifoldChartEquiv_apply (c : Canon.SubmanifoldChart d S) :
    (submanifoldChartEquiv c).domain = c.domain ∧ (submanifoldChartEquiv c).source = c.source ∧
      (submanifoldChartEquiv c).param = c.param ∧ (submanifoldChartEquiv c).coord = c.coord :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A subset of a normed space is a smooth submanifold in the sense of the proofs if and only if it
is one officially. -/
theorem isSubmanifold_iff : Canon.IsSubmanifold d S ↔ CobordismLow.IsSubmanifold d S :=
  forall₂_congr fun _ _ ↦ submanifoldChartEquiv.exists_congr_left

/-- The tangent frames of a subset in the proofs are the official ones. -/
theorem isTangentFrame_iff (p : V) (v : Fin d → V) :
    Canon.IsTangentFrame S p v ↔ CobordismLow.IsTangentFrame S p v :=
  Iff.rfl

end Published2.Links.Submanifold
