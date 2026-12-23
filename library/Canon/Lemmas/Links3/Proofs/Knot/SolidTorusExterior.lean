import Canon.Knot.Quandle
import Canon.Other.Proofs.Manifold.Tube

/-!
# Exteriors of tubes and of tubular neighbourhoods

A tube `τ : S¹ × D² → X` is the restriction of an open embedding `ν : S¹ × ℂ → X`.
`Canon.knotExterior τ` removes from `X` the image of the open solid torus under `τ`, and
`Knot.neighbourhoodExterior ν` removes the image of the open unit disc bundle under `ν`. These are
the same subset of `X`.

## Main results

* `knotExterior_eq_neighbourhoodExterior`: the two exteriors are equal whenever
  `ν` extends `τ`.
* `exists_knotExterior_eq_neighbourhoodExterior`: every tube has such an extension.
* `exists_neighbourhoodExterior_eq_knotExterior`: every open embedding of `S¹ × ℂ`
  restricts to a tube.
-/

open Topology

namespace Published3.Links.TubeExterior

variable {X : Type*}

/-- If `ν : S¹ × ℂ → X` extends the map `τ : S¹ × D² → X`, then the exterior of the tube `τ` is the
exterior of the tubular neighbourhood `ν`. -/
theorem knotExterior_eq_neighbourhoodExterior {τ : Canon.SolidTorus → X} {ν : Circle × ℂ → X}
    (h : ∀ p : Canon.SolidTorus, τ p = ν (p.1, p.2)) :
    Canon.knotExterior τ = Knot.neighbourhoodExterior ν := by
  have key : τ '' Canon.SolidTorus.openPart = ν '' {p | ‖p.2‖ < 1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2), hp, (h p).symm⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩), hw, h _⟩
  rw [Canon.knotExterior, Canon.tubeExterior, Set.iUnion_const, key, Knot.neighbourhoodExterior]

variable [TopologicalSpace X]

/-- Every tube extends to an open embedding of `S¹ × ℂ`, and then the two exteriors agree. -/
theorem exists_knotExterior_eq_neighbourhoodExterior {τ : Canon.SolidTorus → X}
    (h : Canon.IsTube τ) :
    ∃ ν : Circle × ℂ → X, IsOpenEmbedding ν ∧ (∀ p : Canon.SolidTorus, τ p = ν (p.1, p.2)) ∧
      Canon.knotExterior τ = Knot.neighbourhoodExterior ν := by
  obtain ⟨ν, hν, hτ⟩ := h
  exact ⟨ν, hν, hτ, knotExterior_eq_neighbourhoodExterior hτ⟩

/-- Every open embedding of `S¹ × ℂ` restricts to a tube on `S¹ × D²`, with the same exterior. -/
theorem exists_neighbourhoodExterior_eq_knotExterior {ν : Circle × ℂ → X}
    (h : IsOpenEmbedding ν) :
    ∃ τ : Canon.SolidTorus → X, Canon.IsTube τ ∧ (∀ p : Canon.SolidTorus, τ p = ν (p.1, p.2)) ∧
      Knot.neighbourhoodExterior ν = Canon.knotExterior τ :=
  ⟨fun p => ν (p.1, p.2), ⟨ν, h, fun _ => rfl⟩, fun _ => rfl,
    (knotExterior_eq_neighbourhoodExterior fun _ => rfl).symm⟩

end Published3.Links.TubeExterior
