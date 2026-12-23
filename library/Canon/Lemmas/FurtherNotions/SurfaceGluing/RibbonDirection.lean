import Canon.FurtherNotions.SurfaceGluing.CutAlongCircles

/-!
# The direction of the ribbons in the cobordism of a cut

In the cobordism of a cut, the ribbon that joins the two new marked points of a circle runs from the
point with the sign `-` to the point with the sign `+`.

## Main results

* `FurtherNotions.SurfaceGluing.CutAlongCircles.exists_core_mem_figure`: the cores over the two poles.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole)
open DefectTQFT.RoundSphere (S2 ofSpace)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing.CutAlongCircles

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U : ι → C}

/-- In the cobordism of a cut a ribbon of the colour `U i` leaves the incoming surface at the lower
pole of the `i`-th pair of hemispheres, the source's `(U i, -)`, and comes back to it at the upper
pole, the source's `(U i, +)`: the core points upwards over the lower pole (`b = false`) and
downwards over the upper one (`b = true`). -/
theorem exists_core_mem_figure (K : CutAlongCircles E f ε U Γ) (i : ι) (b : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ w, (⟨K.proj (projIcc (0 : ℝ) 1 zero_le_one t, K.cap i b (ofSpace (pole b))),
        (if b then -1 else 1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => K.proj (projIcc (0 : ℝ) 1 zero_le_one s, K.cap i b (ofSpace (pole b)))) t 1,
        w, U i⟩ : Σ x : K.cobordism.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈
      K.cobordism.graph.figure.1 := by
  obtain ⟨m, hm, hp, hs, hU, -⟩ := K.marks_new i b
  have h := K.ribbons.ge (show _ ∈ (verticalFigure Γ _).1 from
    ⟨m, hm, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩)
  rw [hp, hs, hU, show (1 * if (!b) = true then 1 else -1 : ℝ) = if b then -1 else 1 by
    cases b <;> simp] at h
  exact ⟨_, h.1⟩

end FurtherNotions.SurfaceGluing.CutAlongCircles

end
