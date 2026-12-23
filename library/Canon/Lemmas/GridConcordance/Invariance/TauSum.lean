/-
The grid invariant τ of connected sums, mirror images and reverses.
-/
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.GridConcordance.Algebra.LeastLevelProducts
import Canon.Lemmas.GridConcordance.Hat.FiniteModel
import Canon.Lemmas.GridConcordance.Hat.ModelConsequences
import Canon.Lemmas.GridConcordance.Invariance.HatEquivalence
import Canon.Lemmas.GridConcordance.Kunneth.ConnectedSum
import Canon.Lemmas.GridConcordance.Mirror.MirrorComplex
import Canon.Lemmas.GridConcordance.Symmetry.Reverse

/-!
# The invariant `τ` of connected sums, mirror images and reverses

The least level of a tensor product of models is the sum and that of a dual the negative, so `τ`
adds under connected sums and changes sign under the mirror image and the reversed mirror image.

## Main results

* `GridConcordance.isGridTau_connectedSum`: `τ(K₁ # K₂) = τ(K₁) + τ(K₂)`.
* `GridConcordance.isGridTau_sphereMirror`, `GridConcordance.isGridTau_sphereMirror_reverse`:
  `τ(m(K)) = τ(-K) = -τ(K)`.
-/

open scoped Manifold

namespace GridConcordance

variable {K K₁ K₂ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {a b : ℤ}

/-- A knot has a model of its filtered hat complex. -/
private theorem exists_model
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ C, IsHatKnotComplex K C := by
  obtain ⟨n, G, hn, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨C, hC, -⟩ := exists_hatModel hG ⟨0, hn⟩
  exact ⟨C, isHatKnotComplex_of_presents hG ⟨0, hn⟩ hC⟩

/-- Models that are equivalent to complexes of the same least level give the same `τ`. -/
private theorem isGridTau_of_equivalent {C D : FilteredComplex} (hC : IsHatKnotComplex K C)
    (e : C.Equivalent D)
    (h : IsLeast {k | _root_.FilteredComplex.inducedFiltration D.d D.filtration k ≠ ⊥} a) :
    KnotFloer.IsGridTau K a :=
  (hC.isGridTau_iff a).2
    ((isLeast_iff_of_filteredHomotopyEquiv e.filteredHomotopyEquiv a).2 h)

/-- **`τ` is additive under connected sums.** -/
theorem isGridTau_connectedSum (hK : Knot.IsSphereConnectedSum K₁ K₂ K)
    (h₁ : KnotFloer.IsGridTau K₁ a) (h₂ : KnotFloer.IsGridTau K₂ b) :
    KnotFloer.IsGridTau K (a + b) := by
  obtain ⟨C₁, hC₁⟩ := exists_model K₁
  obtain ⟨C₂, hC₂⟩ := exists_model K₂
  obtain ⟨C, hC⟩ := exists_model K
  exact isGridTau_of_equivalent hC (equivalent_tensor_of_isSphereConnectedSum hK hC₁ hC₂ hC)
    (FilteredComplex.isLeast_tensor hC₁.finrank_ker_d hC₂.finrank_ker_d
      ((hC₁.isGridTau_iff a).1 h₁) ((hC₂.isGridTau_iff b).1 h₂))

/-- **`τ` changes sign under the mirror image.** -/
theorem isGridTau_sphereMirror (h : KnotFloer.IsGridTau K a) :
    KnotFloer.IsGridTau K.sphereMirror (-a) := by
  obtain ⟨C, hC⟩ := exists_model K
  obtain ⟨C', hC'⟩ := exists_model K.sphereMirror
  exact isGridTau_of_equivalent hC' (IsHatKnotComplex.equivalent_dual_sphereMirror hC hC')
    (FilteredComplex.isLeast_dual hC.finrank_ker_d ((hC.isGridTau_iff a).1 h))

/-- **`τ(-K) = -τ(K)`**, where `-K` is the reversed mirror image. -/
theorem isGridTau_sphereMirror_reverse (h : KnotFloer.IsGridTau K a) :
    KnotFloer.IsGridTau K.sphereMirror.reverse (-a) := by
  obtain ⟨C, hC⟩ := exists_model K.sphereMirror
  exact (hC.reverse.isGridTau_iff _).2 ((hC.isGridTau_iff _).1 (isGridTau_sphereMirror h))

end GridConcordance
