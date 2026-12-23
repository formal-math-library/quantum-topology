/-
Products of spinors with maps to the circle.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Local
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Twist
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Ratios of isomorphisms

Two isomorphisms between two spin-c structures differ by a smooth map to the circle, and the product
of an isomorphism with such a map is one.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.contMDiffAt_div`: ratios of factors of a spinor.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.contMDiffAt_div`,
  `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.mul`: ratios and products.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}
  {j : OpenPartialHomeomorph N M} {g g' : N → ℂ} {x : N}
  {S' : SpincBundle T'} {S : SpincBundle T}

namespace SpincBundle

/-- **The ratio of two factors** with which a spinor of length one is smooth. -/
theorem contMDiffAt_div {u : N → ℍ[ℝ]} (hg : S'.plus.IsSmoothAt (fun y => phase (g y) (u y)) x)
    (hg' : S'.plus.IsSmoothAt (fun y => phase (g' y) (u y)) x) (hu : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1)
    (h1 : ∀ᶠ y in 𝓝 x, ‖g' y‖ = 1) : ContMDiffAt I' 𝓘(ℝ, ℂ) ∞ (fun y => g y / g' y) x := by
  have h2 := S'.plus.isParallelPairing_inner.isSmoothAt hg' hg
  have h3 := S'.plus.isParallelPairing_inner.isSmoothAt (S'.isParallel_plus.isSmoothAt hg') hg
  refine ((ContMDiffAt.smul h2 (contMDiffAt_const (c := (1 : ℂ)))).add
    (ContMDiffAt.smul h3 (contMDiffAt_const (c := Complex.I)))).congr_of_eventuallyEq ?_
  filter_upwards [hu, h1] with y hy hy1
  have h4 : ‖phase (g' y) (u y)‖ = 1 := by rw [norm_phase, hy, hy1, one_mul]
  have h5 : phase (g y) (u y) = phase (g y / g' y) (phase (g' y) (u y)) := by
    rw [← phase_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.1 (hy1 ▸ one_ne_zero))]
  have h6 := inner_phase_I (phase (g' y) (u y)) (phase (g' y) (u y))
  rw [real_inner_comm] at h6
  have h7 : ⟪phase (g' y) (u y), phase (g y) (u y)⟫ = (g y / g' y).re := by
    rw [h5, phase_eq (g y / g' y), inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h4,
          (self_eq_neg.1 (add_eq_zero_iff_eq_neg.1 h6) : ⟪phase (g' y) (u y),
        phase Complex.I (phase (g' y) (u y))⟫ = 0)]
    ring
  have h8 : ⟪phase Complex.I (phase (g' y) (u y)), phase (g y) (u y)⟫ = (g y / g' y).im := by
    rw [h5, phase_eq (g y / g' y), inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_phase, h4, Complex.norm_I, real_inner_comm,
      (self_eq_neg.1 (add_eq_zero_iff_eq_neg.1 h6) : ⟪phase (g' y) (u y), phase Complex.I
          (phase (g' y) (u y))⟫ = 0)]
    ring
  show g y / g' y = ⟪phase (g' y) (u y), phase (g y) (u y)⟫ • (1 : ℂ) +
    ⟪phase Complex.I (phase (g' y) (u y)), phase (g y) (u y)⟫ • Complex.I
  rw [h7, h8, Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]

namespace IsIso

/-- The ratio of two isomorphisms is smooth. -/
theorem contMDiffAt_div (h : S'.IsIso S j g) (h' : S'.IsIso S j g') (hx : x ∈ j.source) :
    ContMDiffAt I' 𝓘(ℝ, ℂ) ∞ (fun y => g y / g' y) x := by
  obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
  have hψ := hψ _ (T.mem_source_index _)
  exact SpincBundle.contMDiffAt_div ((h.isSmoothAt_iff ψ x hx).2 hψ)
    ((h'.isSmoothAt_iff ψ x hx).2 hψ) (.of_forall fun y => (hψ1 _).trans norm_one)
    (mem_of_superset (j.open_source.mem_nhds hx) h'.norm_eq_one)

/-- The product of an isomorphism with a smooth map to the circle. -/
theorem mul (h : S'.IsIso S j g) (hg : ∀ x ∈ j.source, ContMDiffAt I' 𝓘(ℝ, ℂ) ∞ g' x)
    (h1 : ∀ x ∈ j.source, ‖g' x‖ = 1) : S'.IsIso S j fun x => g' x * g x :=
  isIso_of_forall h.toIsIdentification
    (fun x hx => by rw [norm_mul, h1 x hx, h.norm_eq_one x hx, one_mul]) fun x hx => by
      obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
      have hψ := hψ _ (T.mem_source_index _)
      exact ⟨ψ, hψ, .of_forall fun y => (hψ1 _).trans norm_one,
        (S'.isParallelPairing_phase.isSmoothAt (hg x hx)
          ((h.isSmoothAt_iff ψ x hx).2 hψ)).congr_of_eventuallyEq
            (.of_forall fun y => phase_mul _ _ _)⟩

end IsIso

end SpincBundle

end FurtherProofs.MonopoleKnot
