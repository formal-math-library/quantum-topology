/-
First Chern classes of spin-c structures on closed three-manifolds are even.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Parity
import Canon.MonopoleFloer.SuturedHomology

/-!
# The first Chern class is even

The value of the first Chern class of a spin-c structure is twice the degree of a map to the product
of the circle and the sphere, and this degree is an integer.

## Main result

* `FurtherProofs.MonopoleKnot.even_of_hasChernValue`: the values are even.
-/

open scoped Manifold ContDiff
open Set MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.Cylinder

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- The first Chern class of a spin-c structure is even. -/
theorem even_of_hasChernValue {s : Manifold.VectorFieldClass (𝓡 3) Y} {θ : Y → ℂ} {k : ℤ}
    (h : HasChernValue oY s θ k) : Even k := by
  borelize Y
  obtain ⟨e, he, u, hu0, ho, -, hu, hθ, hθ1, hk⟩ := h
  have h1 {x : Y} {p : Prop} (hx : x ∉ univ) : p := (hx trivial).elim
  -- a constant map to the sphere has the degree zero
  obtain ⟨m, hm⟩ := exists_int_integral_pairing_sub_of_isOpen he hθ hθ1
    (contMDiff_direction he u hu hu0.2.1) (contMDiff_const (c := ![1, 0, 0]))
    (fun x => dotProduct_direction_self he u (hu0.2.1 x)) (fun x => by simp) isCompact_univ
    (fun x hx => h1 hx) (fun x hx => h1 hx) (by simp)
  have h2 (i j : Fin 3) (x : Y) : areaComponent e (fun _ => ![1, 0, 0]) i j x = 0 :=
    areaComponent_eq_zero_of_horizontal mdifferentiableAt_const (.of_forall fun _ => rfl) i j
  simp only [h2, mul_zero, Finset.sum_const_zero, integral_zero, sub_zero] at hm
  rw [degree_eq_integral_of_horizontal oY he ho he hθ hu hu0.2.1 isCompact_univ fun x hx => h1 hx,
    hm] at hk
  refine ⟨m, Int.cast_injective (α := ℝ) (hk.trans ?_)⟩
  push_cast
  field_simp
  ring

end FurtherProofs.MonopoleKnot
