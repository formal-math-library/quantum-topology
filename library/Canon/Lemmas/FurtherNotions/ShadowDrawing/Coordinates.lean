/-
The tubes of a drawn graph in coordinates that fit to the truncated tetrahedra at their ends.
-/
import Canon.Lemmas.FurtherNotions.ShadowDrawing.DiscEnds
import Canon.Lemmas.FurtherNotions.ShadowDrawing.TubeFit

/-!
# Coordinates for the tubes of a drawn graph

A 4-valent graph in the 3-sphere is thickened to truncated tetrahedra and tubes, with three strands
in each tube.  The tubes get coordinates that agree with those of the triangles at their ends.

## Main results

* `FurtherNotions.ShadowDrawing.exists_coordinates`.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

/-- **Coordinates for a tube** that joins two triangles of truncated tetrahedra. -/
theorem exists_coordinates {M : Type*} [TopologicalSpace M] [T2Space M] {b b' : C(Block, M)}
    (hb : Function.Injective b) (hb' : Function.Injective b') {c : C(closedBall (0 : ℂ) 1 × I, M)}
    (hc : Function.Injective c) {i i' : Fin 4}
    (h0 : c '' {x | x.2 = 0} = b '' {p | p.1 i = 2 / 3})
    (h1 : c '' {x | x.2 = 1} = b' '' {p | p.1 i' = 2 / 3}) {s : Fin 3 → C(I, closedBall (0 : ℂ) 1)}
    (hs : ∀ k t, ‖(s k t : ℂ)‖ ≤ max (1 / 2) |2 * (t : ℝ) - 1|)
    {θ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1}
    (hθ : ∀ w, ‖(θ w : ℂ)‖ = 1 ↔ ∃ k, w.1 k = 0) :
    ∃ (π π' : Equiv.Perm (Fin 4)) (Ψ : C(closedBall (0 : ℂ) 1 × I, closedBall (0 : ℂ) 1))
      (a : Fin 3 → C(I, closedBall (0 : ℂ) 1)), π 0 = i ∧ π' 0 = i' ∧
        (∀ t, Function.Bijective fun z => Ψ (z, t)) ∧
        (∀ w, c (Ψ (θ w, 0), 0) = b (permBlock π (slab 1 w))) ∧
        (∀ w, c (Ψ (θ w, 1), 1) = b' (permBlock π' (slab 1 w))) ∧
        (∀ (w : Circle) (ζ : closedBall (0 : ℂ) 1),
          (Ψ (TubeSurgery.around w ⟨(ζ : ℂ) / 2, TubeSurgery.half_mem ζ⟩) : ℂ) =
            (3 / 4 + (ζ : ℂ).re / 8 : ℝ) * w) ∧
        ∀ k t, Ψ (a k t, t) = s k t ∧ ‖(a k t : ℂ)‖ ≤ TubeSurgery.waist t := by
  have key : ∀ {b : C(Block, M)} {i : Fin 4} (t : I), Function.Injective b →
      c '' {x | x.2 = t} = b '' {p | p.1 i = 2 / 3} → ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧
        ∃ φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, φ.IsotopicB (.refl _) ∧
          ∀ w, c (φ (θ w), t) = b (permBlock π (slab 1 w)) := by
    intro b i t hb h
    refine exists_end (c := c.comp ⟨fun z => (z, t), by fun_prop⟩) hb
      (fun z z' h => congrArg Prod.fst (hc h)) ?_ hθ
    rw [← h]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, t), rfl, rfl⟩
    · rintro ⟨⟨z, _⟩, rfl, rfl⟩
      exact ⟨z, rfl⟩
  obtain ⟨π, hπ, φ₀, hφ₀, h2⟩ := key 0 hb h0
  obtain ⟨π', hπ', φ₁, hφ₁, h3⟩ := key 1 hb' h1
  obtain ⟨Ψ, a, h4, h5, h6, h7, h8⟩ := exists_tube_coordinates hφ₀ hφ₁ hs
  exact ⟨π, π', Ψ, a, hπ, hπ', h4, fun w => (congrArg (fun z => c (z, 0)) (h5 _)).trans (h2 w),
    fun w => (congrArg (fun z => c (z, 1)) (h6 _)).trans (h3 w), h7, h8⟩

end FurtherNotions.ShadowDrawing
