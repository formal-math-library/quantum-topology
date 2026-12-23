/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Seam
import Canon.Lemmas.Manifold.SphereRadialMap

/-!
# The seam of an embedded solid torus

An open embedding of `S¹ × ℂ` gives a collar of the torus `S¹ × S¹` by polar coordinates of the
plane; the closed solid torus and the complement of the open one are its two sides.

## Main definitions

* `FurtherTheory.RhoInvariant.torusSeam`: the seam.
-/

open Set Metric Topology FarTopology.Rho TopologicalFour.InfiniteRank

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- Polar coordinates of the plane without its origin are an open embedding. -/
theorem isOpenEmbedding_exp_smul :
    IsOpenEmbedding fun p : ℝ × Circle => Real.exp p.1 • (p.2 : ℂ) := by
  let e : ℝ × Circle ≃ₜ sphere (0 : ℂ) 1 × ℝ :=
    { toFun := fun p => (⟨p.2, mem_sphere_zero_iff_norm.2 p.2.norm_coe⟩, p.1)
      invFun := fun p => (p.2, ⟨p.1, p.1.2⟩)
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h : IsOpenEmbedding fun q : sphere (0 : ℂ) 1 × ℝ => Real.exp q.2 • (q.1 : ℂ) :=
    ⟨Manifold.SphereRadial.isEmbedding_exp_smul, by
      rw [Manifold.SphereRadial.range_exp_smul]
      exact isOpen_compl_singleton⟩
  exact h.comp e.isOpenEmbedding

variable {M : Type} [TopologicalSpace M] [T2Space M] {η : C(Circle × ℂ, M)}

/-- The complement of an open solid torus and the closed solid torus meet in a seam. -/
def torusSeam (hη : IsOpenEmbedding η) : Seam M (Circle × Circle) where
  A := (η '' {u | ‖u.2‖ < 1})ᶜ
  B := η '' {u | ‖u.2‖ ≤ 1}
  collar := ⟨fun p => η (p.2.1, Real.exp p.1 • (p.2.2 : ℂ)), by fun_prop⟩
  isOpenEmbedding := by
    let e : ℝ × Circle × Circle ≃ₜ Circle × ℝ × Circle :=
      { toFun := fun p => (p.2.1, p.1, p.2.2)
        invFun := fun p => (p.2.1, p.1, p.2.2)
        left_inv := fun p => rfl
        right_inv := fun p => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact hη.comp ((IsOpenEmbedding.id.prodMap isOpenEmbedding_exp_smul).comp e.isOpenEmbedding)
  isClosed_A := (hη.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  isClosed_B := by
    have h : {u : Circle × ℂ | ‖u.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 := by
      ext u
      simp
    rw [h]
    exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image η.continuous).isClosed
  union := by
    refine eq_univ_of_forall fun x => ?_
    by_cases h : x ∈ η '' {u | ‖u.2‖ < 1}
    · exact Or.inr (image_mono (fun u hu => le_of_lt (show ‖u.2‖ < 1 from hu)) h)
    · exact Or.inl h
  inter := by
    rintro _ ⟨hx, u, hu, rfl⟩
    have h1 : ‖u.2‖ = 1 := le_antisymm hu (not_lt.1 fun h => hx ⟨u, h, rfl⟩)
    refine ⟨(u.1, ⟨u.2, mem_sphere_zero_iff_norm.2 h1⟩), ?_⟩
    simp
  mem_A s y := by
    show η _ ∉ η '' _ ↔ _
    rw [hη.injective.mem_set_image]
    simp [Circle.norm_coe]
  mem_B s y := by
    show η _ ∈ η '' _ ↔ _
    rw [hη.injective.mem_set_image]
    simp [Circle.norm_coe]

end FurtherTheory.RhoInvariant

end
