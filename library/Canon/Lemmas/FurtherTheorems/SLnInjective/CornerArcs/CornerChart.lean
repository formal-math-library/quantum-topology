/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.CornerStrip
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.SlitChart
import Canon.Lemmas.QuantumTrace.BadArc.CornerChartExists

/-!
# Surfaces over the half-plane at a boundary puncture

The half-plane is squeezed into a chart of a surface at a boundary puncture, so that a given
boundary point goes to the puncture.  A surface over the half-plane without this point is then
embedded in the surface.

## Main definitions

* `FurtherTheorems.SLnInjective.toCorner q`: the map of the half-plane to a half-disc that carries
  `(0, q)` to the origin.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The half-plane is squeezed into a half-disc, the point `(0, q)` goes to the origin. -/
def toCorner (q : ℝ) : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
  cuspSqueeze (1 / 2) (-(Real.arctan q / 2))

variable {q : ℝ}

theorem toCorner_val_zero (x : EuclideanHalfSpace 2) :
    (toCorner q x).1 0 = 1 / 2 * Real.arctan (x.1 0) :=
  cuspSqueeze_val_zero (by norm_num) _ x

theorem toCorner_val_one (x : EuclideanHalfSpace 2) :
    (toCorner q x).1 1 = 1 / 2 * (Real.arctan (x.1 1) - Real.arctan q) := by
  show -(Real.arctan q / 2) + 1 / 2 * Real.arctan (x.1 1) = _
  ring

theorem norm_toCorner_lt (x : EuclideanHalfSpace 2) : ‖(toCorner q x).1‖ < 3 := by
  have h1 := Real.arctan_lt_pi_div_two (x.1 1)
  have h2 := Real.neg_pi_div_two_lt_arctan (x.1 1)
  have h3 := Real.arctan_lt_pi_div_two q
  have h4 := Real.neg_pi_div_two_lt_arctan q
  have h5 := Real.arctan_lt_pi_div_two (x.1 0)
  have h6 : 0 ≤ Real.arctan (x.1 0) := Real.arctan_nonneg.2 x.2
  have hpi := Real.pi_lt_d2
  have h7 : |(toCorner q x).1 0| < 1 := by
    rw [toCorner_val_zero, abs_lt]
    constructor <;> linarith
  have h8 : |(toCorner q x).1 1| < 2 := by
    rw [toCorner_val_one, abs_lt]
    constructor <;> linarith
  have h9 : ‖(toCorner q x).1‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg ((toCorner q x).1 0), abs_nonneg ((toCorner q x).1 1)]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h9

theorem injective_toCorner : Injective (toCorner q) := fun x y h => by
  have h0 := congrArg (fun x => x.1 0) h
  have h1 := congrArg (fun x => x.1 1) h
  simp only [toCorner_val_zero, toCorner_val_one] at h0 h1
  exact PuncturedHalfPlane.ext_val (Real.arctan_injective (by linarith))
    (Real.arctan_injective (by linarith))

theorem toCorner_ne_zero {x : EuclideanHalfSpace 2} (hx : x.1 0 = 0 → x.1 1 ≠ q) :
    toCorner q x ≠ 0 := fun h => by
  have h0 := congrArg (fun x => x.1 0) h
  have h1 := congrArg (fun x => x.1 1) h
  rw [toCorner_val_zero] at h0
  rw [toCorner_val_one] at h1
  change 1 / 2 * Real.arctan (x.1 0) = (0 : ℝ) at h0
  change 1 / 2 * (Real.arctan (x.1 1) - Real.arctan q) = (0 : ℝ) at h1
  exact hx (Real.arctan_eq_zero_iff.1 (by linarith)) (Real.arctan_injective (by linarith))

section Chart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {B : Type*} {p : B → EuclideanHalfSpace 2} (hψ : IsOrientedCorner o ψ)
  (hne : ∀ x, (p x).1 0 = 0 → (p x).1 1 ≠ q)
include hψ hne

theorem injective_comp_toCorner (hi : Injective p) : Injective fun x => ψ (toCorner q (p x)) :=
  fun x y h => by
  have hmem : ∀ x, toCorner q (p x) ∈ standardHalfDisc \ {0} := fun x =>
    ⟨fun k => (PiLp.norm_apply_le _ k).trans (norm_toCorner_lt _).le, toCorner_ne_zero (hne x)⟩
  exact hi (injective_toCorner (congrArg Subtype.val (hψ.2.2.1.injective (a₁ := ⟨_, hmem x⟩)
    (a₂ := ⟨_, hmem y⟩) h)))

theorem mem_boundary_comp_toCorner_iff (x : B) :
    ψ (toCorner q (p x)) ∈ (𝓡∂ 2).boundary S ↔ (p x).1 0 = 0 := by
  rw [hψ.2.2.2.1 _ (toCorner_ne_zero (hne x)), toCorner_val_zero]
  simp [Real.arctan_eq_zero_iff]

variable [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  (hp : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ p)
include hp

theorem contMDiff_comp_toCorner : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x => ψ (toCorner q (p x)) :=
  hψ.1.comp_contMDiff ((contMDiff_cuspSqueeze (by norm_num) _).comp hp)
    fun x => toCorner_ne_zero (hne x)

variable [IsManifold (𝓡∂ 2) ∞ B] {o₀ : Manifold.Orientation (𝓡∂ 2) B}

theorem preserves_comp_toCorner (ho : o₀.Preserves halfPlaneOrientation p) :
    o₀.Preserves o fun x => ψ (toCorner q (p x)) := fun x => by
  have h0 := toCorner_ne_zero (hne x)
  have h1 := contMDiff_cuspSqueeze (c := 1 / 2) (by norm_num) (-(Real.arctan q / 2))
  refine Manifold.Orientation.PreservesAt.comp (f := toCorner q ∘ p) (g := ψ) (hψ.2.1 _ h0)
    (Manifold.Orientation.PreservesAt.comp (f := p) (g := toCorner q)
      (preservesAt_cuspSqueeze (by norm_num) _ _) (ho x) (h1.mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp)))
    (((hψ.1 _ h0).contMDiffAt (isOpen_compl_zero.mem_nhds h0)).mdifferentiableAt (by simp))
    ((h1.comp hp).mdifferentiableAt (by simp))

theorem isLocalDiffeomorph_comp_toCorner (ho : o₀.Preserves halfPlaneOrientation p)
    (hb : ∀ x, x ∈ (𝓡∂ 2).boundary B ↔ (p x).1 0 = 0) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun x => ψ (toCorner q (p x)) :=
  isLocalDiffeomorph_of_preserves (contMDiff_comp_toCorner hψ hne hp)
    (preserves_comp_toCorner hψ hne hp ho) fun y hy =>
      (mem_boundary_comp_toCorner_iff hψ hne y).2 ((hb y).1 hy)

end Chart

end FurtherTheorems.SLnInjective
