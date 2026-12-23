/-
Vanishing of the homology of a shown link from the Khovanov cohomology of the framed link.
-/
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.Khovanov.Torsion.LinkTorsion
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.PlaneRecord
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.Transport

/-!
# Vanishing of shown links with Khovanov cohomology

Let the link `K` of the sphere be shown by the framed link `Lf` of framing number `w`.  Where
`Kh^{h, -q+w}` of `Lf` vanishes, so does the part of bidegree `(h, q)` of `K` in a theory of
`gl₂` Khovanov–Rozansky homology.  Indeed `Lf` has a plane record `D` of a downward framed
representative, of writhe `w`; the group of `D` is the homology of its code, and this is the
Khovanov cohomology of `Lf`.

## Main results

* `Lasagna.SphereSquare.IsShownBy.subsingleton_space_of_khovanovCohomology`: the support bound.
-/

open scoped Manifold
open Metric

noncomputable section

namespace Lasagna.SphereSquare

/-- **The support bound.**  If `K` is shown by `Lf`, of framing number `w`, then the part of
bidegree `(h, q)` of `K` vanishes wherever `Kh^{h, -q+w}` of `Lf` does. -/
theorem IsShownBy.subsingleton_space_of_khovanovCohomology {k : Type} [Field k] [CharZero k]
    {A : Theory.{0} k 2} (hA : A.IsKhRTwo) {n : ℕ} {K : SphereLink}
    {Lf : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hK : IsShownBy K Lf) {w : ℤ}
    (hw : HasFramingNumber Lf w) {h q : ℤ}
    (hKh : Subsingleton (Lf.toLink.khovanovCohomology h (-q + w))) :
    Subsingleton (A.space K (h, q)) := by
  obtain ⟨D, F, σ, G, hF, hG, hiso, hD, hwr⟩ := exists_isPlaneRecord_isotopicB Lf hw
  refine hK.subsingleton_space hA hiso hF σ hG fun so => ?_
  obtain ⟨e⟩ := D.nonempty_khovanovHomologyPart_linearEquiv (so D) h (-q + w)
  obtain ⟨e'⟩ :=
    KhovanovB.nonempty_khovanovCohomology_addEquiv Lf.toLink D.toCode.1 D.toCode.2 hD h (-q + w)
  have := e'.symm.toEquiv.subsingleton
  have := e.toEquiv.subsingleton
  rw [khRTwoPart, show -q - ((D.numNegative : ℤ) - D.numPositive) = -q + w by omega]
  exact Submodule.eq_bot_of_subsingleton

end Lasagna.SphereSquare
