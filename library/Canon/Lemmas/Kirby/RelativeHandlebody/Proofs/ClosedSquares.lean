/-
The squares of the intersection form of a closed Kirby diagram without its dots.
-/
import Canon.Lemmas.Kirby.RelativeHandlebody.Proofs.HandlebodySquares
import Canon.Lemmas.FurtherNotions.KirbyAssembly.ClosedDiagram

/-!
# The signature of a closed Kirby diagram

A closed Kirby diagram without its dots presents a 4-manifold.  The signature of its intersection
form is the signature of the diagram.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_hasSquares_of_kirbyTangle_eq`
-/

open AlgebraicTopology Kirby StatementNotions.KirbyReading MixedLemmas MixedLemmas.HalfSolvable
open HandleCalculus.Wall
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- **The signature of a closed Kirby diagram** is that of the intersection form of the 4-manifold
that the diagram presents after its dots are erased. -/
theorem exists_hasSquares_of_kirbyTangle_eq {D : KirbyDiagram 0 0} {V : Handlebody 0 0}
    (hV : kirbyTangle V = KirbyTangleCat.homMk (eraseDots D)) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → V.region.Body} {f : V.region.Body → X}
    {k : Fin n → ℂ × UnknotZeroTrace.Disc → X} (hX : V.IsTotalSpace o T f k)
    {μ : TopManifold.Orientation (2 + 2) X} (hμ : Published3.IsTopologicalOrientation o μ)
    {Q : LinearMap.BilinForm ℤ (H₂ X)} (hQ : ∀ x y, IsIntersectionNumber μ x y (Q x y)) :
    ∃ p q : ℕ, HasSquares Q p q ∧ (p : ℤ) - q = D.signature := by
  obtain ⟨m, L, Y, _, _, _, oY, g, y, hY, hD, hg, hgi, hgr, hy, ho⟩ :=
    exists_isTwoHandlebody_of_kirbyTangle_eq hV hX
  refine ⟨_, _, hY.hasSquares hμ hg hgi (fun z hz => ?_) ho hQ, hD.symm⟩
  rw [hgr]
  rintro rfl
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).1 hz hy

end FurtherNotions.RelativeHandlebody

end
