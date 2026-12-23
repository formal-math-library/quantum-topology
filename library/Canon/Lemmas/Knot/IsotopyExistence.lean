/-
Oriented links between which there is an isotopy.
-/
import Canon.Knot.LinkIsotopy
import Canon.Lemmas.Knot.Reparametrization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Existence of isotopies of oriented links

## Main result

* `Knot.Link.nonempty_isotopy_iff_equivalent`
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- **Existence of isotopies**: there is an isotopy of oriented links from `L` to `L'` exactly when
the two links are equivalent, that is, isotopic after a renumbering of their components. -/
theorem nonempty_isotopy_iff_equivalent {L L' : Link I M n} :
    Nonempty (Isotopy L L') ↔ L.Equivalent L' := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨ε, hε, h⟩ := f.start'
    exact Equivalent.trans ⟨1, f.toFun, f.contMDiff', h 0 hε, rfl⟩
      f.isReparametrization'.symm.equivalent
  · rintro ⟨σ, F, hF, h0, h1⟩
    let c : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
    have hc : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hc1 (t : ℝ) (ht : 2 / 3 < t) : c t = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    refine ⟨⟨fun t => (F (c t)).reindex σ⁻¹, fun i => (hF (σ⁻¹ i)).comp
        ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
      ⟨1 / 3, by norm_num, fun t ht => ?_⟩, ⟨1 / 3, by norm_num, fun t ht => ?_⟩, ?_⟩⟩
    · rw [show c t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), h0]
      ext i s
      simp
    · rw [hc1 t (by linarith), hc1 1 (by norm_num)]
    · rw [hc1 1 (by norm_num), h1]
      exact isReparametrization_reindex L' σ⁻¹

end Knot.Link
