/-
The labelled product of the tops next to the base.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# The product of the tops at the labels zero and one

The label of a triangle of the three upper families is `(k, 0)`, `k` its increase across the
middle line, so it fixes the jump there.  At `k = 0, 1` a triangle of index zero at the tops
therefore misses the basepoint and ends at the third top, where its domain is that of one of the
two corners, told apart by `k`.  Counted oddly there, the labelled product is the third top.

## Main results

* `FloerAnalysis.HS.exists_hasJump_second_pair`: multiplicities of one class jump alike.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

/-- Two functions that give the multiplicities of one class of triangles jump alike across the
second family. -/
theorem HS.exists_hasJump_second_pair {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S}
    {x y v : SymmetricProductSpace S d} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f g : S → ℤ} (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hg : HS.IsTriangleMultiplicities a b c ψ g) {k : Fin d} {θ : ℝ}
    (hθa : ∀ j, b k (Circle.exp θ) ∉ range (a j)) (hθc : ∀ j, b k (Circle.exp θ) ∉ range (c j)) :
    ∃ n, HasJump f (b k) θ n ∧ HasJump g (b k) θ n := by
  induction ψ using Quot.ind with
  | mk u =>
    obtain ⟨V, hV⟩ := exists_isBoundaryLift hb fun s hs => HS.mem_torus_second u.2 hs
    exact ⟨_, HS.hasJump_second ha hb hc u.2 hV hf.hasWindingAt hθa hθc,
      HS.hasJump_second ha hb hc u.2 hV hg.hasWindingAt hθa hθc⟩

end FurtherProofs.RationalSurgery.FloerAnalysis

end
