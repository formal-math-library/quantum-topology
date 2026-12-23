/-
Spaces cut along a surface and glued again.
-/
import Mathlib.Analysis.Complex.Norm

/-!
# Regluing along a surface

A two-sided surface in a 3-manifold is given by a collar, an open embedding of its product with the
line.  The manifold may be cut along the middle of the collar and glued again after a homeomorphism
of the surface.  The result is compared with the manifold by a bijection that is continuous off the
surface, so that no choice of a quotient is made.

## Main definitions

* `InstantonKnot.IsReglued u v φ Ψ`: the bijection `Ψ` cuts along the middle of `u` and glues again
  after `φ`.
* `InstantonKnot.IsDual θ u`: the map `θ` to the circle is dual to the middle of `u`.
-/

open Set Topology

namespace FurtherProofs.InstantonKnot

variable {S X Y Z : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The space `Z` is the space `Y` cut along the middle of the collar `u` and glued again after the
homeomorphism `φ`, by the bijection `Ψ`, which is a homeomorphism off the middle. -/
structure IsReglued (u : S × ℝ → Y) (v : S × ℝ → Z) (φ : S ≃ₜ S) (Ψ : Y ≃ Z) : Prop where
  isOpenEmbedding_source : IsOpenEmbedding u
  isOpenEmbedding_target : IsOpenEmbedding v
  apply_of_nonpos : ∀ p, ∀ t ≤ 0, Ψ (u (p, t)) = v (p, t)
  apply_of_pos : ∀ p, ∀ t > 0, Ψ (u (p, t)) = v (φ p, t)
  continuousAt : ∀ y ∉ range fun p => u (p, 0), ContinuousAt Ψ y
  continuousAt_symm : ∀ z ∉ range fun p => v (p, 0), ContinuousAt Ψ.symm z

/-- The map `θ` to the circle is dual to the middle of the collar `u`. -/
structure IsDual (θ : Y → ℂ) (u : S × ℝ → Y) : Prop where
  continuous : Continuous θ
  norm_eq_one : ∀ y, ‖θ y‖ = 1
  eq_one_iff : ∀ y, θ y = 1 ↔ y ∈ range fun p => u (p, 0)
  im_pos : ∀ p, ∀ᶠ t in 𝓝[>] 0, 0 < (θ (u (p, t))).im
  im_neg : ∀ p, ∀ᶠ t in 𝓝[<] 0, (θ (u (p, t))).im < 0

namespace IsReglued

variable {u : S × ℝ → X} {v : S × ℝ → Y} {w : S × ℝ → Z} {φ ψ : S ≃ₜ S} {Ψ : X ≃ Y} {Φ : Y ≃ Z}

theorem refl (hu : IsOpenEmbedding u) : IsReglued u u (.refl S) (.refl X) :=
  ⟨hu, hu, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => continuousAt_id,
    fun _ _ => continuousAt_id⟩

theorem symm (h : IsReglued u v φ Ψ) : IsReglued v u φ.symm Ψ.symm where
  isOpenEmbedding_source := h.isOpenEmbedding_target
  isOpenEmbedding_target := h.isOpenEmbedding_source
  apply_of_nonpos p t ht := by rw [← h.apply_of_nonpos p t ht, Equiv.symm_apply_apply]
  apply_of_pos p t ht := by
    rw [Equiv.symm_apply_eq, h.apply_of_pos _ t ht, Homeomorph.apply_symm_apply]
  continuousAt := h.continuousAt_symm
  continuousAt_symm := h.continuousAt

/-- The middle goes to the middle. -/
theorem apply_mem_iff (h : IsReglued u v φ Ψ) (x : X) :
    Ψ x ∈ range (fun p => v (p, 0)) ↔ x ∈ range fun p => u (p, 0) := by
  simp only [mem_range, ← h.apply_of_nonpos _ 0 le_rfl, Ψ.apply_eq_iff_eq]

theorem trans (h : IsReglued u v φ Ψ) (h' : IsReglued v w ψ Φ) :
    IsReglued u w (φ.trans ψ) (Ψ.trans Φ) where
  isOpenEmbedding_source := h.isOpenEmbedding_source
  isOpenEmbedding_target := h'.isOpenEmbedding_target
  apply_of_nonpos p t ht := by
    rw [Equiv.trans_apply, h.apply_of_nonpos p t ht, h'.apply_of_nonpos p t ht]
  apply_of_pos p t ht := by
    rw [Equiv.trans_apply, h.apply_of_pos p t ht, h'.apply_of_pos _ t ht, Homeomorph.trans_apply]
  continuousAt x hx :=
    (h'.continuousAt _ ((h.apply_mem_iff x).not.2 hx)).comp (h.continuousAt x hx)
  continuousAt_symm z hz :=
    (h.symm.continuousAt _ ((h'.symm.apply_mem_iff z).not.2 hz)).comp (h'.continuousAt_symm z hz)

end IsReglued

end FurtherProofs.InstantonKnot
