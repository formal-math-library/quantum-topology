/-
Extension of maps without zeros from the boundary of a prism.
-/
import Mathlib.Analysis.Convex.GaugeRescale
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FieldOverDisc

/-!
# Extension of maps without zeros over a prism

A map to the plane without zeros on the boundary of a prism over a convex set of the plane extends
over the prism, since the prism is a cylinder.

## Main result

* `FurtherProofs.KuperbergFramed.exists_extension_prism`: the extension.
-/

open Set Metric

namespace FurtherProofs.KuperbergFramed

/-- **A map without zeros on the boundary of a prism extends to a map without zeros.** -/
theorem exists_extension_prism {R : Set ℂ} (hR : Convex ℝ R) (hRc : IsCompact R)
    (hRi : (interior R).Nonempty) {Z : Set (ℝ × ℂ)}
    (hZ : Z = {q ∈ Icc 0 1 ×ˢ R | q.1 = 0 ∨ q.1 = 1 ∨ q.2 ∈ frontier R}) {f : ℝ × ℂ → ℂ}
    (hf : ContinuousOn f Z) (h0 : ∀ q ∈ Z, f q ≠ 0) :
    ∃ F : C(ℝ × ℂ, ℂ), (∀ q, F q ≠ 0) ∧ ∀ q ∈ Z, F q = f q := by
  obtain ⟨h, -, hc, hs⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hR hRi hRc.isBounded
  rw [hRc.isClosed.closure_eq] at hc
  have hR' (w : ℂ) : h.symm w ∈ R ↔ w ∈ closedBall 0 1 := by
    rw [← hc, ← h.injective.mem_set_image, h.apply_symm_apply]
  have hF' (w : ℂ) : h.symm w ∈ frontier R ↔ ‖w‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm, ← hs, ← h.injective.mem_set_image, h.apply_symm_apply]
  have hmem (q : ℝ × ℂ) : (q.1, h.symm q.2) ∈ Z ↔
      q ∈ {q ∈ Icc 0 1 ×ˢ closedBall 0 1 | q.1 = 0 ∨ q.1 = 1 ∨ ‖q.2‖ = 1} := by
    rw [hZ, mem_sep_iff, mem_sep_iff, mem_prod, mem_prod, hR', hF']
  obtain ⟨F, hF0, hF⟩ := exists_extension_cylinder one_pos rfl (f := fun q => f (q.1, h.symm q.2))
    (hf.comp (by fun_prop) fun q hq => (hmem q).2 hq) fun q hq => h0 _ ((hmem q).2 hq)
  refine ⟨F.comp ⟨fun q => (q.1, h q.2), by fun_prop⟩, fun q => hF0 _, fun q hq => ?_⟩
  have := hF (q.1, h q.2) ((hmem _).1 (by simpa using hq))
  simpa using this

end FurtherProofs.KuperbergFramed
