/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ShearEmbedding
import Canon.Lemmas.Skein.SLnWeb.Ambient
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Vertical shears of a thickened surface

Adding a function of the surface to the heights is a diffeomorphism of the thickened surface, and
the multiples of the function give a diffeotopy.

## Main definitions

* `FurtherTheorems.SLnInjective.heightShear`: the shear.

## Main results

* `FurtherTheorems.SLnInjective.exists_isotopic_heightShear`: webs moved by a shear.
-/

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {u : S → ℝ}

/-- The shear of the thickened surface which adds the function `u` to the heights. -/
def heightShear (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) where
  toFun := shearMap id u
  invFun := shearMap id fun x => -u x
  left_inv x := Prod.ext rfl (add_neg_cancel_right x.2 (u x.1))
  right_inv x := Prod.ext rfl (neg_add_cancel_right x.2 (u x.1))
  contMDiff_toFun := contMDiff_shearMap contMDiff_id hu
  contMDiff_invFun := contMDiff_shearMap contMDiff_id ((contDiff_neg (𝕜 := ℝ)).contMDiff.comp hu)

@[simp]
theorem heightShear_apply (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : S × ℝ) :
    heightShear hu x = (x.1, x.2 + u x.1) :=
  rfl

/-- The multiples of a smooth function are smooth. -/
theorem contMDiff_mul_const (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (t : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => t * u x :=
  (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun y : ℝ => t * y).contMDiff.comp hu

variable [IsManifold I ∞ S] {n : ℕ}

/-- **Webs moved by a shear.**  A web goes to an isotopic web by the shear along a function which
vanishes on the boundary. -/
theorem exists_isotopic_heightShear (W : FramedWeb I S n) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (h0 : ∀ x ∈ I.boundary S, u x = 0) :
    ∃ W' : FramedWeb I S n, W.Isotopic W' ∧
      W'.frames = tangentPairMap (heightShear hu) '' W.frames ∧
      W'.vertices = heightShear hu '' W.vertices ∧
      ∀ k, W'.states k = heightShear hu '' W.states k := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => heightShear (contMDiff_mul_const hu q.1) q.2 :=
    contMDiff_shearMap_family (γ := fun t x => t * u x) contMDiff_id
      (contMDiff_fst.mul (hu.comp contMDiff_snd))
  obtain ⟨W', h1, h2, h3, h4⟩ := W.exists_isotopic_image
    (Ψ := fun t => heightShear (contMDiff_mul_const hu t)) hs
    (fun x => Prod.ext rfl (by simp)) fun t => respectsWalls_of_fix
      ((heightShear (contMDiff_mul_const hu t)).mdifferentiable (by simp))
      fun x hx => Prod.ext rfl (by simp [h0 x.1 hx])
  have e : (heightShear (contMDiff_mul_const hu 1) : S × ℝ → S × ℝ) = heightShear hu :=
    funext fun x => Prod.ext rfl (by simp)
  exact ⟨W', h1, by rw [h2, e], by rw [h3, e], fun k => by rw [h4, e]⟩

end FurtherTheorems.SLnInjective
