import Canon.Knot.Transverse.BraidAxis
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.ClosureKnot

/-!
# Knots of the 3-sphere that are closures of a braid word

Some proofs say with `VolumeConjecture.Expansion.IsClosureKnot` that a knot of the 3-sphere is, with
one of its two directions, the closure of the braid of a given word. Such a knot is one that is
isotopic, with one of its two directions, to a closed braid about the vertical axis of `ℝ³` which
represents this braid in the official sense `Knot.Link.RepresentsBraid`.

## Main results

* `Published3.Links.ClosureKnot.isClosure_iff_exists_representsBraid`: closures of braids in `ℝ³`.
* `Published3.Links.ClosureKnot.isClosureKnot_iff_exists_representsBraid`: knots of the 3-sphere.
-/

open VolumeConjecture.Expansion
open scoped Manifold

namespace Published3.Links.ClosureKnot

/-- A link of `ℝ³` is a closure of a braid if and only if it is isotopic to a closed braid about the
axis that represents the braid. -/
theorem isClosure_iff_exists_representsBraid {n k : ℕ} {β : Braid.BraidGroup n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} :
    Braid.IsClosure β L ↔
      ∃ C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k, C.RepresentsBraid β ∧ C.IsotopicB L := by
  constructor
  · rintro ⟨w, C, rfl, hC, hCL⟩
    exact ⟨C, ⟨w, C, 1, fun _ => C, rfl, hC, Knot.Link.isSmoothFamily_const C, rfl, rfl,
      fun _ => hC.isBraided⟩, hCL⟩
  · rintro ⟨X, ⟨w, C, σ, F, rfl, hC, hF, h0, h1, -⟩, hXL⟩
    have h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) (X.reindex σ) :=
      ⟨w, C, rfl, hC, Knot.Link.IsotopicB.symm ⟨F, hF, h0, h1⟩⟩
    obtain ⟨w', C', hw', hC', h'⟩ := h.of_equivalent (Knot.Link.equivalent_reindex X σ).symm
    exact ⟨w', C', hw', hC', h'.trans hXL⟩

/-- **Closures of a braid word in the 3-sphere.** A knot of the 3-sphere is, with one of its two
directions, the closure of the braid of a word if and only if it is isotopic, with one of its two
directions, to a closed braid about the axis that represents this braid. -/
theorem isClosureKnot_iff_exists_representsBraid {x : Σ m : ℕ, List (Fin (m - 1) × Bool)}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsClosureKnot x K ↔ ∃ C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      C.RepresentsBraid (Braid.BraidGroup.mk x.1 (FreeGroup.mk x.2)) ∧
        (C.toSphere.IsotopicB K ∨ C.toSphere.reverse.IsotopicB K) := by
  constructor
  · rintro ⟨L, hL, hK⟩
    obtain ⟨C, hC, hCL⟩ := isClosure_iff_exists_representsBraid.1 hL
    exact ⟨C, hC, hK.imp hCL.toSphere.trans hCL.toSphere.reverse.trans⟩
  · rintro ⟨C, hC, hK⟩
    exact ⟨C, isClosure_iff_exists_representsBraid.2 ⟨C, hC, .refl C⟩, hK⟩

end Published3.Links.ClosureKnot
