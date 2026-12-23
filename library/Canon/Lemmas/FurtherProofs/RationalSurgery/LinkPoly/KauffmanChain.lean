/-
The Kauffman, Dubrovnik and HOMFLY-PT polynomials are constant along chains of Reidemeister
moves through planar codes.
-/
import Canon.Lemmas.Diagram.PlanarChain
import Canon.Lemmas.LinkPoly.HomflyMove

/-!
# Link polynomials along chains of moves through planar codes

The Kauffman polynomial and its Dubrovnik form are defined on an oriented diagram `D` as
`a ^ (-w(D)) * Λ(D)`, where `w` is the writhe and `Λ` is an invariant of regular isotopy of
unoriented diagrams which a curl multiplies by `a` or by `a⁻¹`.  The power of `a` makes up for
the curls, so these functions take the same value on two oriented codes that are joined by a
chain of relabellings and oriented Reidemeister moves all of whose members are planar
(`Diagram.PD.PlanarChain`).

* `LinkPoly.IsKauffmanF.eq_of_planarChain`, `LinkPoly.IsDubrovnikF.eq_of_planarChain`,
  `LinkPoly.IsHomflyPT.eq_of_planarChain`: the Kauffman polynomial, its Dubrovnik form and the
  HOMFLY-PT polynomial are constant along chains through planar codes.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open _root_.LinkPoly
open Diagram

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R}

/-- The HOMFLY-PT polynomial takes the same value on two oriented codes that are joined by a
chain of relabellings and oriented Reidemeister moves through planar codes. -/
theorem IsHomflyPT.eq_of_planarChain {P : (Σ D : PD, D.Orientation) → R}
    (h : IsHomflyPT a z P) {X Y : Σ D : PD, D.Orientation} (hXY : PD.PlanarChain X Y) :
    P X = P Y := by
  refine PD.PlanarChain.rel (R := fun X Y => P X = P Y) (fun _ => rfl) (fun _ _ _ => Eq.trans)
    (fun X Y hs => ?_) hXY
  obtain ⟨-, -, hiso | ⟨τ, hm | hm⟩⟩ := hs
  · exact h.invariant X Y Fact.out Fact.out (Or.inl hiso)
  · exact h.eq_of_isOrientedMove hm
  · exact (h.eq_of_isOrientedMove hm).symm

end FurtherProofs.RationalSurgery.LinkPoly
