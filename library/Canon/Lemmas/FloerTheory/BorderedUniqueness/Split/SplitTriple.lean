/-
Triples whose tori and structures are products on a block, with no thin triangles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock

/-!
# Split triples

A triple of a surface is split along a chart of a piece and a disjoint open set when on the tuples
of the block its tori are those of a triple of the piece times those of further circles and its
structures are triangular there.  A triangle of such a triple that stays in the block is a pair of
triangles, the further one holomorphic, whatever the further circles and their vertices are.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsSplitTriple`: a split triple.

## Main results

* `FloerTheory.BorderedUniqueness.IsTriangleBlock.isSplitTriple`: a block of triangles is one.
-/

open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d m : ℕ}

/-- A triple of `S'` that on the tuples of points of the image of `e` and of `U` has the tori of a
triple of the piece times those of further circles, with triangular structures. -/
structure IsSplitTriple (e : OpenPartialHomeomorph S S') (U : Set S')
    (a b c : Fin d → Circle → S) (A B C : Fin (d + m) → Circle → S')
    (α β γ : Fin m → Circle → S')
    (J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  isOpen : IsOpen U
  disjointU : Disjoint e.target U
  familiesR : CurveFamily.IsCurveFamily a ∧ CurveFamily.IsCurveFamily b ∧
    CurveFamily.IsCurveFamily c ∧ CurveFamily.Crosses a b ∧ CurveFamily.Crosses b c ∧
      CurveFamily.Crosses a c
  families : CurveFamily.IsCurveFamily A ∧ CurveFamily.IsCurveFamily B ∧
    CurveFamily.IsCurveFamily C ∧ CurveFamily.Crosses A B ∧ CurveFamily.Crosses B C ∧
      CurveFamily.Crosses A C
  familiesL : CurveFamily.IsCurveFamily α ∧ CurveFamily.IsCurveFamily β ∧
    CurveFamily.IsCurveFamily γ ∧ CurveFamily.Crosses α β ∧ CurveFamily.Crosses β γ ∧
      CurveFamily.Crosses α γ
  exists_lower : ∃ Z, IsTorusBlock e U (range ∘ a) (range ∘ α) (range ∘ A) Z
  exists_middle : ∃ Z, IsTorusBlock e U (range ∘ b) (range ∘ β) (range ∘ B) Z
  exists_upper : ∃ Z, IsTorusBlock e U (range ∘ c) (range ∘ γ) (range ∘ C) Z
  triangular : ∀ z ∈ ball (0 : ℂ) 1, ∀ q : SymmetricProductSpace S' m, (∀ x ∈ points q, x ∈ U) →
    ∃ J₁, IsProductOn e {q} J₁ fun _ => J z

/-- A block of triangles is a split triple. -/
theorem IsTriangleBlock.isSplitTriple {e : OpenPartialHomeomorph S S'} {U : Set S'}
    {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
    {A B C : Fin (d + m) → Circle → S'} {k : ℕ} {w : Fin k → S'}
    {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
    {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
    {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
    (h : IsTriangleBlock e U a b c wR A B C w α β γ xL yL vL Ψ KR J) :
    IsSplitTriple e U a b c A B C α β γ J :=
  ⟨h.contMDiffOn, h.contMDiffOn_symm, h.isOpen, h.disjointU, h.familiesR, h.families,
    ⟨h.thin.isCurveFamily.1, h.thin.isCurveFamily.2.1, h.thin.isCurveFamily.2.2,
      h.thin.crosses.1, h.thin.crosses.2.1, h.thin.crosses.2.2⟩,
    h.exists_lower, h.exists_middle, h.exists_upper, h.triangular⟩

end FloerTheory.BorderedUniqueness

end
