/-
The properties of a path on the model that the map to the split model needs.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusBlend
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ZoneChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# The path seen by the map to the split model

The map `Θ` of a long neck carries the path of the disjoint union to a path on the model that is
the product where the point of the torus is near the cross and no other is in the annulus of the
cut-off, is `i` where two points are inside the circle of radius one and none is in the annulus,
and is carried to `i` by the blend of the pair where one point is in the annulus and the others are
those of a tuple of the fixed open set.

## Main definitions

* `FloerAnalysis.Stab.IsThetaPath`: these properties.
-/

open Set Metric SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis.Stab
open FloerAnalysis.PairBlend
open Classical in
/-- The properties of a path `J'` on the model, for the path `J` on the surface, with the neck of
size `l`, the cut-off `β` at the radius `r` and the open set `O` of tuples. -/
structure IsThetaPath {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [Nonempty X] {d : ℕ} (c c₀ : BoundaryCoordinates X 1) (r l : ℝ) (β : ℂ → ℝ)
    (O : Set (SymmetricProductSpace X d))
    (J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J' : ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y) : Prop where
  /-- On the surface the path is `i` where a point is in the fixed disc. -/
  eq_I : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X d,
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin d → ℂ, J s x v = Complex.I • v
  /-- Away from the annulus, near the cross, it is the product with `i`. -/
  eq_prod : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X d,
    (∀ a ∈ points x, a ∈ (c₀.coord 0).source → 2 * r < ‖c₀.coord 0 a‖) →
    ∀ e ∈ crossNbhd 1, ∀ (v : Fin d → ℂ) (b : ℂ),
      J' s (gluePoint (oldMap c) (x, newMap c e))
          (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
            (fun p : SymmetricProductSpace X d × AngleTorus =>
              gluePoint (oldMap c) (p.1, newMap c p.2)) (x, e) ((v, b) : (Fin d → ℂ) × ℂ)) =
        mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
          (fun p : SymmetricProductSpace X d × AngleTorus =>
            gluePoint (oldMap c) (p.1, newMap c p.2)) (x, e)
          ((J s x v, Complex.I * b) : (Fin d → ℂ) × ℂ)
  /-- With two points inside the circle of radius one and none in the annulus it is `i`. -/
  eq_I_of_two : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    (points y).countP (· ∈ innerSide c c₀ 1) = 2 →
    (∀ a ∈ (oldMap c).source, a ∈ (c₀.coord 0).source → r ≤ ‖c₀.coord 0 a‖ →
      ‖c₀.coord 0 a‖ ≤ 2 * r → oldMap c a ∉ points y) →
    ∀ v : Fin (d + 1) → ℂ, J' s y v = Complex.I • v
  /-- With one point in the annulus and the others those of a tuple of `O` at the centre the blend
  of the pair carries it to `i`; here `append` adds a point to a tuple. -/
  eq_zone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ {m : ℕ}
    (append : SymmetricProductSpace X m × X → SymmetricProductSpace X d),
    (∀ p, points (append p) = p.2 ::ₘ points p.1) →
    ∀ q : SymmetricProductSpace X m × (ℂ × AngleTorus), append (q.1, c₀.point 0) ∈ O →
    r ≤ ‖q.2.1‖ → ‖q.2.1‖ ≤ 2 * r → (torusBlend (l / 4) β q.2).2 ∈ crossNbhd 1 →
    ∀ (v : Fin m → ℂ) (a b : ℂ × ℂ),
      (show ℂ × ℂ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
          (torusBlend (l / 4) β) q.2 b) =
        Complex.I • (show ℂ × ℂ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
          (torusBlend (l / 4) β) q.2 a) →
      J' s (gluePoint (oldMap c) (append (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2))
          (mfderiv (zoneModel m) 𝓘(ℝ, Fin (d + 1) → ℂ)
            (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
              gluePoint (oldMap c) (append (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2)) q
            ((v, a) : (Fin m → ℂ) × (ℂ × ℂ))) =
        mfderiv (zoneModel m) 𝓘(ℝ, Fin (d + 1) → ℂ)
          (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
            gluePoint (oldMap c) (append (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2)) q
          ((Complex.I • v, b) : (Fin m → ℂ) × (ℂ × ℂ))

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
