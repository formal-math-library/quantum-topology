/-
Isometries of hyperbolic 3-space are smooth in the coordinates of the upper half-space.
-/
import Canon.Lemmas.Hyperbolic.Horospherical

/-!
# Isometries of hyperbolic 3-space in the coordinates `(z, t)`

Hyperbolic 3-space is the set of the points `(z, t)` of `ℂ × ℝ` with `t > 0`.

* `Hyperbolic.exists_contDiffAt_isometry`: every isometry of hyperbolic 3-space is the
  restriction of a map of `ℂ × ℝ` to itself that is infinitely differentiable at the points of
  positive height.

The isometries are smooth in horospherical coordinates
(`Hyperbolic.contDiff_horo_isometry`), and the change between these and the coordinates `(z, t)`
is smooth in both directions where `t > 0`.
-/

open scoped ContDiff Topology

namespace Hyperbolic

open Riemannian

/-- Every isometry of hyperbolic 3-space is, in the coordinates `(z, t)`, the restriction of a
map of `ℂ × ℝ` to itself that is infinitely differentiable at each point of positive height. -/
theorem exists_contDiffAt_isometry (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ G : ℂ × ℝ → ℂ × ℝ, (∀ v : ℂ × ℝ, 0 < v.2 → ContDiffAt ℝ ∞ G v) ∧
      ∀ q : UpperHalfSpace, ((γ q).z, (γ q).t) = G (q.z, q.t) := by
  let H : ℂ × ℝ → E3 := fun v => !₂[-Real.log v.2, v.1.re, v.1.im]
  let Φ : E3 → E3 := fun y => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm y))
  let C : E3 → ℂ × ℝ := fun y =>
    ((UpperHalfSpace.horo.symm y).z, (UpperHalfSpace.horo.symm y).t)
  refine ⟨C ∘ Φ ∘ H, fun v hv => ?_, fun q => ?_⟩
  · have hH : ContDiffAt ℝ ∞ H v := by
      rw [contDiffAt_euclidean]
      intro i
      fin_cases i
      · exact (contDiffAt_snd.log hv.ne').neg
      · exact Complex.reCLM.contDiff.contDiffAt.comp v contDiffAt_fst
      · exact Complex.imCLM.contDiff.contDiffAt.comp v contDiffAt_fst
    have hΦ : ContDiff ℝ ∞ Φ := contDiff_horo_isometry γ
    have hC : ContDiff ℝ ∞ C :=
      Horospherical.contDiff_horo_symm_z.prodMk Horospherical.contDiff_horo_symm_t
    exact hC.contDiffAt.comp v (hΦ.contDiffAt.comp v hH)
  · have e : H (q.z, q.t) = UpperHalfSpace.horo q := rfl
    show _ = C (Φ (H (q.z, q.t)))
    rw [e]
    simp only [Φ, C, Homeomorph.symm_apply_apply]

end Hyperbolic
