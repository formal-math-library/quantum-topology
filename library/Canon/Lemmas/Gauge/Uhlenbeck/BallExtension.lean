/-
Smooth maps on the closed four-ball extend to smooth maps on `ℝ⁴` with values in the same subspace.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Fold
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Extension from the closed four-ball

A map that is smooth on the closed unit ball of `ℝ⁴`, up to the boundary, is the restriction of a
smooth map on `ℝ⁴`; if the map takes its values in a linear subspace, so does the extension.  This
is Seeley's theorem across the sphere, patched by a partition of unity.

## Main results

* `Gauge.Uhlenbeck.exists_contDiff_eqOn_unitBall`: the extension.
* `Gauge.Uhlenbeck.exists_contDiff_eqOn_unitBall_mem`: the extension inside a subspace.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.Uhlenbeck

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A smooth map on the closed unit ball of `ℝ⁴` is the restriction of a smooth map on `ℝ⁴`. -/
theorem exists_contDiff_eqOn_unitBall {f : (Fin 4 → ℝ) → W}
    (hf : ContDiffOn ℝ ∞ f unitBall) :
    ∃ e : (Fin 4 → ℝ) → W, ContDiff ℝ ∞ e ∧ EqOn e f unitBall := by
  have hclosed : IsClosed (unitBall : Set (Fin 4 → ℝ)) :=
    isClosed_le contDiff_sqSum.continuous continuous_const
  obtain ⟨e, he, heq⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := 𝓘(ℝ, Fin 4 → ℝ)) hclosed (f := f) (by
      intro z hz
      rcases lt_or_eq_of_le (show sqSum z ≤ 1 from hz) with hlt | heq1
      · have hopen : IsOpen {y : Fin 4 → ℝ | sqSum y < 1} :=
          isOpen_lt contDiff_sqSum.continuous continuous_const
        exact ⟨_, hopen.mem_nhds hlt, f,
          contMDiffOn_iff_contDiffOn.2 (hf.mono fun y hy => le_of_lt (show sqSum y < 1 from hy)),
          fun _ _ => rfl⟩
      · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
          by_contra h
          simp only [not_exists, not_not] at h
          simp [sqSum, h] at heq1
        obtain ⟨g, O, hO, hzO, hg, hgf⟩ :=
          SeeleyExtension.exists_contDiffOn_extension_of_regular
            (ρ := fun y : Fin 4 → ℝ => 1 - sqSum y) isOpen_univ (mem_univ z)
            (contDiff_const.sub contDiff_sqSum).contDiffOn (v := Pi.single i 1) (by
              have hd : fderiv ℝ sqSum z (Pi.single i 1) = 2 * z i := pd_sqSum i z
              simpa [fderiv_const_sub, hd] using hi)
            (f := f) univ_mem (hf.mono fun y hy => show sqSum y ≤ 1 from sub_nonneg.1 hy.2)
        exact ⟨O, hO.mem_nhds hzO, g, contMDiffOn_iff_contDiffOn.2 hg, fun y hy =>
          hgf y hy.1 (sub_nonneg.2 hy.2)⟩)
  exact ⟨e, he.contDiff, heq⟩

/-- A smooth map on the closed unit ball of `ℝ⁴` with values in a linear subspace is the
restriction of a smooth map on `ℝ⁴` with values in that subspace. -/
theorem exists_contDiff_eqOn_unitBall_mem {f : (Fin 4 → ℝ) → W} (hf : ContDiffOn ℝ ∞ f unitBall)
    (𝔤 : Submodule ℝ W) (hmem : ∀ x ∈ unitBall, f x ∈ 𝔤) :
    ∃ e : (Fin 4 → ℝ) → W, ContDiff ℝ ∞ e ∧ (∀ x, e x ∈ 𝔤) ∧ EqOn e f unitBall := by
  obtain ⟨e, he, heq⟩ := exists_contDiff_eqOn_unitBall hf
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl 𝔤
  set π : W →ₗ[ℝ] W := 𝔤.subtype ∘ₗ Submodule.projectionOnto 𝔤 q hq with hπ
  refine ⟨fun x => π (e x), π.toContinuousLinearMap.contDiff.comp he,
    fun x => (Submodule.projectionOnto 𝔤 q hq (e x)).2, fun x hx => ?_⟩
  show π (e x) = f x
  rw [heq hx, hπ, LinearMap.comp_apply]
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_left hq ⟨f x, hmem x hx⟩)

end Gauge.Uhlenbeck
