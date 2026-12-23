/-
The filtered hat complex of the reverse of a knot.
-/
import Canon.GridConcordance.HatComplex
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Invariance.HatEquivalence
import Canon.Lemmas.GridConcordance.Symmetry.HatTranspose
import Canon.Lemmas.GridConcordance.Symmetry.Presentation

/-!
# Reversal of the orientation and the filtered hat complex

A grid diagram of the reverse of a knot becomes, after the reflection in the diagonal, a diagram
of the knot with the same filtered complex `Ĉ`, so reversal keeps the filtered chain homotopy
type.

## Main results

* `GridConcordance.filteredHomotopyEquivalent_transpose`: the hat complexes of a diagram and of
  its transpose;
* `GridConcordance.IsHatKnotComplex.reverse`: a complex of `K` is one of the reverse of `K`;
* `GridConcordance.IsHatKnotComplex.equivalent_reverse`: so is one of `K` with one of the reverse.
-/

open scoped Manifold
open Grid

namespace GridConcordance

variable {n : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The hat complexes of a knot diagram and of its transpose are filtered chain homotopy
equivalent, the variable of the column `i` matched with that of the column `G.O i`. -/
theorem filteredHomotopyEquivalent_transpose (G : Diagram n) (i : Fin n)
    (hG : ∀ j j', G.comp j = G.comp j') :
    FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
      (hatGrading G.transpose (G.O i)) (hatFiltration G.transpose (G.O i))
      (hatDifferential G.transpose (G.O i)) := by
  obtain ⟨Φ, hd, hM, hA⟩ := exists_hatEquiv_transpose G i
  exact .of_linearEquiv ((gradedFiltered_hat G i hG).isComplex
      (exists_hatFiltration_eq_top G i hG)) Φ (fun d v hv => (hM d v).2 hv)
    (fun d v hv => (hM d _).1 (by rwa [Φ.apply_symm_apply])) (fun m v hv => (hA m v).2 hv)
    (fun m v hv => (hA m _).1 (by rwa [Φ.apply_symm_apply])) hd

/-- **Reversal keeps the filtered hat complex.** -/
theorem IsHatKnotComplex.reverse {C : FilteredComplex} (h : IsHatKnotComplex K C) :
    IsHatKnotComplex K.reverse C := by
  refine ⟨?_, fun n G hG i => ?_⟩
  · obtain ⟨n, G, hG⟩ := h.1
    exact ⟨n, G.transpose, presents_transpose hG⟩
  · have h' := presents_transpose hG
    rw [Knot.Link.reverse_reverse] at h'
    exact (filteredHomotopyEquivalent_transpose G i hG.comp_eq).trans (h.2 n G.transpose h' (G.O i))

/-- A filtered hat complex of the reverse of a knot is equivalent to one of the knot. -/
theorem IsHatKnotComplex.equivalent_reverse {C C' : FilteredComplex} (h : IsHatKnotComplex K C)
    (h' : IsHatKnotComplex K.reverse C') : C'.Equivalent C :=
  h'.equivalent h.reverse

end GridConcordance
