/-
Empty embedded bigons and squares by their corners.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeDomains
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CountAtProduct
import Canon.Lemmas.Links3.HeegaardDiagram.Domains

/-!
# Empty embedded bigons and squares

An empty embedded bigon or square from `x` to `y` is by definition the domain of a class of Whitney
disks.  Here this follows from the boundary of the domain: a 2-chain from `x` to `y` with
coefficients zero and one whose support is a disc with two or four convex corners, and without a
point of `x` or `y` inside, is the domain of a class.

## Main results

* `Published3.HeegaardDiagram.exists_isDomain_of_hasCorners_polygon`: functions with the corners of
  a domain.
* `Published3.HeegaardDiagram.isEmptyPolygon_iff`: empty embedded bigons and squares as 2-chains.
-/

open Set Metric FloerAnalysis FloerAnalysis.Cells HeegaardFloer
open scoped Manifold

noncomputable section

namespace Published3.HeegaardDiagram

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {d : ℕ} (P : CurvePair S d) {x y : SymmetricProductSpace S d} {f : S → ℤ}

/-- A function with the corners of a domain from `x` to `y`, with values zero and one, whose part of
value one is a disc with two or four convex corners and without a point of `x` or `y` inside, is the
domain of a class of Whitney disks from `x` to `y`. -/
theorem exists_isDomain_of_hasCorners_polygon {n : ℕ} (hn : n = 1 ∨ n = 2)
    (hx : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy : y ∈ torus (P.circles false) ∩ torus (P.circles true)) (hf : P.IsRegionConstant f)
    (hc : DomainBoundary.HasCorners (P.union false) (P.union true) f x y)
    (h01 : ∀ p ∈ P.off, f p = 0 ∨ f p = 1)
    (hdisc : Nonempty (↥(closure {p ∈ P.off | f p = 1}) ≃ₜ closedBall (0 : ℂ) 1))
    (hcard : {p | IsCrossing (P.circles false) (P.circles true) p ∧
      pointMeasureAt (P.circles false) (P.circles true) f p = 1 / 4}.encard = (2 * n : ℕ))
    (h3 : ∀ p, IsCrossing (P.circles false) (P.circles true) p →
      pointMeasureAt (P.circles false) (P.circles true) f p ≠ 3 / 4)
    (hempty : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      p ∉ interior (closure {q ∈ P.off | f q = 1})) :
    ∃ u : WhitneyClass (torus (P.circles false)) (torus (P.circles true)) x y,
      IsDomain (P.circles false) (P.circles true) u f := by
  have hne : Nonempty S := by
    obtain ⟨Φ⟩ := hdisc
    exact ⟨(Φ.symm ⟨0, mem_closedBall_self zero_le_one⟩ : S)⟩
  have hdef : P.HasDefect x y f := fun p => by
    obtain ⟨Ψ, hΨ, hax, hK⟩ := hc p p.2
    rw [CodeCells.alternatingSum_eq_dartValue hf p hΨ hax] at hK
    linarith
  obtain ⟨C, e, he, hp, hcorner⟩ := P.exists_polygonDisc hf h01 hdisc hcard h3
  have h₁ : ∀ q ∈ P.off, q ∈ C.param '' ball 0 1 → f q = 1 := fun q hq hqe =>
    he.eq_one_of_mem_image_ball hq (hp.image_ball ▸ hqe)
  have h₀ : ∀ q ∈ P.off, q ∉ C.param '' closedBall 0 1 → f q = 0 := fun q hq hqe =>
    he.eq_zero_of_notMem_image hq (hp.image_closedBall ▸ hqe)
  rcases hn with rfl | rfl
  · obtain ⟨M, rfl⟩ := he.exists_bigonModel hp hx hy hdef hempty hcorner
    obtain ⟨u, hW, -, hu, -⟩ := NICE.exists_singleton_bigon M (NICE.isClosed_circles P false)
      (NICE.isClosed_circles P true) (NICE.pairwise_disjoint_circles P false)
      (NICE.pairwise_disjoint_circles P true) P.dense_off h₁ h₀
    exact ⟨_, hu⟩
  · obtain ⟨M, rfl⟩ := he.exists_squareModel hp hx hy hdef hempty hcorner
    obtain ⟨u, hW, -, hu, -⟩ := NICE.exists_singleton_square M (NICE.isClosed_circles P false)
      (NICE.isClosed_circles P true) (NICE.pairwise_disjoint_circles P false)
      (NICE.pairwise_disjoint_circles P true) P.dense_off h₁ h₀
    exact ⟨_, hu⟩

variable {P} {a b : Fin d → Set S} {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)

include ho in
/-- **Empty embedded bigons and squares.** For crossing families of disjoint circles a 2-chain is an
empty embedded bigon or square from `x` to `y` exactly when it is a domain from `x` to `y` that
avoids the basepoints, has coefficients zero and one and is a disc with two or four convex corners,
without a point of `x` or `y` inside. -/
theorem isEmptyPolygon_iff (hPa : P.circles false = a) (hPb : P.circles true = b) {k n : ℕ}
    (hn : n = 1 ∨ n = 2) {w : Fin k → S} (hw : ∀ i, w i ∈ offCurves a b)
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b) {φ : TwoChain a b} :
    IsEmptyPolygon a b w n x y φ.multiplicity ↔
      φ ∈ domains o a b w x y ∧
        (∀ p ∈ offCurves a b, φ.multiplicity p = 0 ∨ φ.multiplicity p = 1) ∧
        Nonempty (↥(closure {p ∈ offCurves a b | φ.multiplicity p = 1}) ≃ₜ closedBall (0 : ℂ) 1) ∧
        {p | IsCrossing a b p ∧ pointMeasureAt a b φ.multiplicity p = 1 / 4}.encard =
          (2 * n : ℕ) ∧
        (∀ p, IsCrossing a b p → pointMeasureAt a b φ.multiplicity p ≠ 3 / 4) ∧
        ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
          p ∉ interior (closure {q ∈ offCurves a b | φ.multiplicity q = 1}) := by
  subst hPa hPb
  constructor
  · rintro ⟨⟨-, h⟩, u, hu, huw⟩
    have hne : Nonempty S := by
      obtain ⟨Φ⟩ := h.2.1
      exact ⟨(Φ.symm ⟨0, mem_closedBall_self zero_le_one⟩ : S)⟩
    exact ⟨mem_domains_of_isDomain ho (P.isCurveFamily false) (P.isCurveFamily true) P.crosses hx hy
      hu ((hu.isWFree_iff hw).1 huw), h⟩
  · rintro ⟨hφ, h⟩
    obtain ⟨hc, hφw⟩ := (mem_domains_iff ho (P.isCurveFamily false) (P.isCurveFamily true) P.crosses
      hx hy).1 hφ
    obtain ⟨u, hu⟩ := exists_isDomain_of_hasCorners_polygon P hn hx hy φ.multiplicity_const hc h.1
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    exact ⟨⟨⟨u, hu⟩, h⟩, u, hu, (hu.isWFree_iff hw).2 hφw⟩

end Published3.HeegaardDiagram
