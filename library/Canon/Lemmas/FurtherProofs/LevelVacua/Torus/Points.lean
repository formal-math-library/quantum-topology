/-
Glueing data of marked surfaces with other marked points.
-/
import Canon.Bordism.MarkedGlueing

/-!
# Other marked points on a glued surface

Marked points off the seam can be added to glueing data or taken away: the seam and the collapse
stay the same.

## Main definitions and results

* `BordismB.MarkedSurface.withPoints`: the surface with other marked points.
* `BordismB.MarkedSurface.Glueing.exists_withPoints`: the glueing data.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.MarkedSurface

/-- The surface with the marked points `P` in the directions `r`. -/
def withPoints (S : MarkedSurface) (P : Finset S.surface.carrier)
    (r : ∀ x : S.surface.carrier, Module.RaySpace (TangentSpace (𝓡 2) x)) : MarkedSurface :=
  { S with points := P, ray := fun p => r p }

variable {S T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Glueing data with other marked points**, which correspond along the collapse. -/
theorem Glueing.exists_withPoints (G : S.Glueing p q c T) {P : Finset S.surface.carrier}
    {r : ∀ x : S.surface.carrier, Module.RaySpace (TangentSpace (𝓡 2) x)}
    {Q : Finset T.surface.carrier}
    {r' : ∀ y : T.surface.carrier, Module.RaySpace (TangentSpace (𝓡 2) y)}
    (hp : (p : S.surface.carrier) ∈ P) (hq : (q : S.surface.carrier) ∈ P)
    (hrp : r p = S.ray p) (hrq : r q = S.ray q)
    (hQ : ∀ y, y ∈ Q ↔ y ∉ range G.seam ∧ G.collapse y ∈ P)
    (hr : ∀ y ∈ Q, ∃ A : TangentSpace (𝓡 2) y ≃ₗ[ℝ] TangentSpace (𝓡 2) (G.collapse y),
      (∀ v, A v = mfderiv (𝓡 2) (𝓡 2) G.collapse y v) ∧
        Module.Ray.map A (r' y) = r (G.collapse y)) :
    ∃ G' : (S.withPoints P r).Glueing ⟨p.1, hp⟩ ⟨q.1, hq⟩ c (T.withPoints Q r'),
      G'.collapse = G.collapse ∧ G'.seam = G.seam := by
  refine ⟨{
    isGlueingMap := ?_
    seam := G.seam
    collapse := G.collapse
    injective_seam := G.injective_seam
    collapse_seam := G.collapse_seam
    bijOn_collapse := G.bijOn_collapse
    contMDiffOn_collapse := G.contMDiffOn_collapse
    preservesAt_collapse := G.preservesAt_collapse
    exists_polar := G.exists_polar
    continuous_pinch := G.continuous_pinch
    mem_points_iff := hQ
    ray_eq := ?_
    lagrangian_eq := G.lagrangian_eq }, rfl, rfl⟩
  · obtain ⟨hpq, A, hA, hAo, hAr⟩ := G.isGlueingMap
    exact ⟨fun h => hpq (Subtype.ext (congrArg Subtype.val h :)), A, hA, hAo,
      (congrArg c hrp).trans (hAr.trans hrq.symm)⟩
  · rintro ⟨y, hy⟩ ⟨x, hx⟩ rfl
    exact hr y hy

end BordismB.MarkedSurface

end
