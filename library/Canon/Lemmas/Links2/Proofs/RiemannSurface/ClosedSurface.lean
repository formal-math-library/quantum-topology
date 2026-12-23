/-
Bundled closed Riemann surfaces and the official Riemann surfaces.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Supplier

/-!
# Closed Riemann surfaces

The proofs on the parity of cut systems bundle a closed Riemann surface as a structure,
`FloerAnalysis.MinusParity.Target`.  It holds a type with a topology and charts in `ℂ` that is an
official Riemann surface, `RiemannSurface`, nonempty and compact, and nothing else.

## Main results

* `Published2.Links.ClosedSurface.targetEquiv`: the two notions agree.
-/

namespace Published2.Links.ClosedSurface

/-- A type with a topology and an atlas of charts in the complex plane. -/
abbrev ChartedType : Type 1 := Σ (X : Type) (_ : TopologicalSpace X), ChartedSpace ℂ X

/-- The charted type is an official Riemann surface, nonempty and compact. -/
def IsClosedRiemannSurface (X : ChartedType) : Prop :=
  let _ := X.2.1
  let _ := X.2.2
  RiemannSurface X.1 ∧ Nonempty X.1 ∧ CompactSpace X.1

/-- **Closed Riemann surfaces.**  The bundled surfaces of the proofs are the types with a topology
and charts that are official Riemann surfaces, nonempty and compact. -/
def targetEquiv :
    FloerAnalysis.MinusParity.Target ≃ {X : ChartedType // IsClosedRiemannSurface X} where
  toFun C := ⟨⟨C.Surface, C.topology, C.chartedSpace⟩,
    C.riemannSurface, C.nonemptySurface, C.compactSurface⟩
  invFun X :=
    let _ := X.1.2.1
    let _ := X.1.2.2
    { Surface := X.1.1
      riemannSurface := X.2.1
      nonemptySurface := X.2.2.1
      compactSurface := X.2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.ClosedSurface
