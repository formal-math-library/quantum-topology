import Canon.Bridge.Proofs.Skein.Marked.ClassEquiv

/-!
# Framed curves of a marked surface

The proofs on the skein algebra of a marked surface `(F, B)` replace the bands of a link by framed
curves: closed curves in the interior of `F × ℝ` and arcs with their ends over `B`, where the
framing is vertical.  Up to isotopy these systems of curves are the official links of the marked
surface, `Skein.MarkedLink`, whose framing runs along the boundary of `F` at the ends: the framings
differ by a quarter turn, and a link goes to the curves along its bands, framed transversally to the
bands.

## Main results

* `Published2.Links.MarkedCurves.classEquiv`: the isotopy classes correspond.
* `Published2.Links.MarkedCurves.classEquiv_mk`: a link corresponds to the curves along its bands.
* `Published2.Links.MarkedCurves.isStep_iff_isotopicB`: links are isotopic exactly when the curves
  along their bands are.
-/

noncomputable section

open Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.MarkedCurves

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] {B : Set F}

/-- **The framed curves of a marked surface are its official links, up to isotopy**, for every
compact oriented surface `F` and every finite set `B` of marked points. -/
def classEquiv (o : Canon.ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite) :
    MarkedLinkClass (𝓡∂ 2) B ≃ Quot (MarkedCurves.IsStep (F := F) (B := B)) :=
  Equiv.ofBijective (curveClass o hB) ⟨injective_curveClass o hB, surjective_curveClass o hB⟩

/-- A link given by bands that enter the surface transversally corresponds to every system of framed
curves along the bands that is framed transversally to them. -/
theorem classEquiv_mk (o : Canon.ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsGoodParam B c a)
    {L : MarkedLink (𝓡∂ 2) B} (hL : L.1 = bandSystemSet c a)
    {loop : Fin n → ℝ → Canon.Skein.FramedPoint F} {arc : Fin m → ℝ → Canon.Skein.FramedPoint F}
    (hT : IsAxis B c a loop arc) :
    classEquiv o hB (MarkedLinkClass.mk L) = Quot.mk _ ⟨n, m, loop, arc, hT.1⟩ :=
  curveClass_mk_of_isGoodParam o hB h hL hT

/-- Two systems of framed curves `T` and `T'` along the bands of the links `L` and `L'` are isotopic
exactly when the links are. -/
theorem isStep_iff_isotopicB (o : Canon.ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)
    {T T' : MarkedCurves F B} {c : Fin T.numLoops → ℝ × ℝ → F × ℝ}
    {a : Fin T.numArcs → ℝ × ℝ → F × ℝ} {c' : Fin T'.numLoops → ℝ × ℝ → F × ℝ}
    {a' : Fin T'.numArcs → ℝ × ℝ → F × ℝ} (h : IsGoodParam B c a) (h' : IsGoodParam B c' a')
    (hT : IsAxis B c a T.loop T.arc) (hT' : IsAxis B c' a' T'.loop T'.arc)
    {L L' : MarkedLink (𝓡∂ 2) B} (hL : L.1 = bandSystemSet c a)
    (hL' : L'.1 = bandSystemSet c' a') :
    Relation.EqvGen MarkedCurves.IsStep T T' ↔ Relation.EqvGen MarkedLink.IsotopicB L L' := by
  rw [← Quot.eq, ← Quot.eq, ← classEquiv_mk o hB h hL hT, ← classEquiv_mk o hB h' hL' hT',
    (classEquiv o hB).injective.eq_iff]
  rfl

end Published2.Links.MarkedCurves
