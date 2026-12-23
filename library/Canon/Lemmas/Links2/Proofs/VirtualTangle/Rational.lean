import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Lemmas.Links2.Proofs.VirtualTangle.Planar

/-!
# Rational tangles and the numerator closure

`Canon.UnorientedVirtualTangleDiagram` has a rational tangle for every list of integers, and it
closes up a code with four ends to its numerator.  Officially the rational tangles are
`Diagram.rationalTangle` and the numerator closure is `Diagram.numerator`.  The rational tangles
agree for every list, and the closures agree for every planar code.  On codes that are not planar,
which are those of virtual tangles, only the first closure is defined.

## Main results

* `Published2.Links.VirtualTangle.isIso_rationalTangle`: the rational tangles are the same.
* `Published2.Links.VirtualTangle.isIso_numeratorClosure`: the numerators of a plane tangle diagram
  are the same.
* `Published2.Links.VirtualTangle.exists_iso_numerator`: the numerator closure of any planar code is
  the official one.
-/

open Canon

namespace Published2.Links.VirtualTangle

/-- **Rational tangles agree**: for every continued fraction the code of the rational tangle is that
of the official diagram `Diagram.rationalTangle`. -/
theorem isIso_rationalTangle (l : List ℤ) :
    (UnorientedVirtualTangleDiagram.rationalTangle l).IsIso
      (Diagram.rationalTangle l).toUnoriented :=
  Diagram.isIso_rationalTangle_toUnoriented l

/-- **Numerator closures agree**: the numerator closure of the code of a plane tangle diagram is the
code of the official closure `Diagram.numerator`. -/
theorem isIso_numeratorClosure (T : TangleB.PD 2 2) :
    (UnorientedVirtualTangleDiagram.numeratorClosure T.toUnoriented).IsIso
      (Diagram.numerator T).toUnoriented :=
  Diagram.isIso_numeratorClosure_toUnoriented
    (UnorientedVirtualTangleDiagram.isIso_refl T.toUnoriented)

/-- Every planar code `U` with four ends is the code of a plane tangle diagram `T`, and its
numerator closure is a planar code, which is a relabelling of the official closure of `T`. -/
theorem exists_iso_numerator (U : UnorientedVirtualTangleDiagram 4) (hU : U.IsPlanar) :
    ∃ (T : TangleB.PD 2 2) (h : (UnorientedVirtualTangleDiagram.numeratorClosure U).IsPlanar),
      T.toUnoriented = U ∧ (Diagram.PD.ofUnoriented _ h).Iso (Diagram.numerator T) := by
  have hT := toUnoriented_ofUnoriented (a := 2) (b := 2) U hU
  have hiso := isIso_numeratorClosure (ofUnoriented (a := 2) (b := 2) U hU)
  rw [hT] at hiso
  have hplanar := hiso.isPlanar_iff.2 (Diagram.PD.isPlanar_toUnoriented _)
  exact ⟨_, hplanar, hT, (hiso.iso_ofUnoriented hplanar (Diagram.PD.isPlanar_toUnoriented _)).trans
    (Diagram.PD.iso_ofUnoriented_toUnoriented _)⟩

end Published2.Links.VirtualTangle
