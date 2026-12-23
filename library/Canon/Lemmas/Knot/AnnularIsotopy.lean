/-
Annular isotopy of links is symmetric and transitive.
-/
import Canon.Knot.AnnularLink
import Canon.Lemmas.Knot.Isotopy

/-!
# Annular isotopy is an equivalence relation

Two isotopies through annular links are glued after slowing them down at the ends, as for
isotopies in space, and the renumberings of the components compose.

## Main results

* `Knot.Link.AnnularIsotopic.symm`, `Knot.Link.AnnularIsotopic.trans`: the relation is symmetric
  and transitive.
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {n : ℕ} {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Renumbering the components keeps a link annular. -/
theorem IsAnnular.reindex (hL : L.IsAnnular) (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).IsAnnular := fun i t => hL (σ i) t

/-- Annular isotopy is symmetric. -/
theorem AnnularIsotopic.symm (h : L.AnnularIsotopic L') : L'.AnnularIsotopic L := by
  obtain ⟨σ, F, hF, h0, h1, hA⟩ := h
  refine ⟨σ⁻¹, fun u => (F (1 - u)).reindex σ⁻¹, IsSmoothFamily.sublink
    (IsSmoothFamily.comp hF (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id)) _, ?_, ?_,
    fun u => (hA _).reindex _⟩
  · simp only [sub_zero, h1]
  · simp only [sub_self, h0]
    rw [reindex_reindex]
    simp

/-- Annular isotopy is transitive. -/
theorem AnnularIsotopic.trans (h : L.AnnularIsotopic L') (h' : L'.AnnularIsotopic L'') :
    L.AnnularIsotopic L'' := by
  obtain ⟨σ, F, hF, hF0, hF1, hFA⟩ := h
  obtain ⟨τ, G, hG, hG0, hG1, hGA⟩ := h'
  have hF' : IsSmoothFamily fun u => (F (Real.smoothTransition (3 * u))).reindex τ :=
    IsSmoothFamily.sublink (IsSmoothFamily.comp hF (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))) _
  have hG' : IsSmoothFamily fun u => G (Real.smoothTransition (3 * u - 2)) :=
    IsSmoothFamily.comp hG (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨σ * τ, fun u => if u < 1 / 2 then (F (Real.smoothTransition (3 * u))).reindex τ
      else G (Real.smoothTransition (3 * u - 2)),
    IsSmoothFamily.glue hF' hG' (a := 1 / 3) (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num)
      ?_, ?_, ?_, fun u => ?_⟩
  · intro u hu hu'
    have h1 : Real.smoothTransition (3 * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h1, h2, hF1, hG0]
  · simp [hF0, reindex_reindex]
  · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h1, if_false, h2, hG1]
  · show IsAnnular (if u < 1 / 2 then (F (Real.smoothTransition (3 * u))).reindex τ
      else G (Real.smoothTransition (3 * u - 2)))
    split_ifs
    · exact (hFA _).reindex τ
    · exact hGA _

end Knot.Link
