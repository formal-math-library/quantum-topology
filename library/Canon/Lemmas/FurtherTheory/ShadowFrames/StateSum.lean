/-
The state sum of a shadowed polyhedron in any frame and any bases.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.FrameIndependence

/-!
# The state sum in any frame and any bases

## Main result

* `FurtherTheory.ShadowFrames.shadowStateSum_eq_finsum`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry Geometry.SimplicialComplex

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

/-- **The state sum in any frame and any bases**: over a fusion category whose twists are the
squares of the scalars `r` the state sum of a polyhedron is the sum of the contractions of the
vertices along the edges, for any frame `G` and any dual families at the edges, chosen anew for
each colouring of the regions. -/
theorem shadowStateSum_eq_finsum (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
    (hr : ∀ i, r i ≠ 0) (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {ε : T.RegionOrientation} {R : Type*} {region : Finset E → R}
    (hreg : ∀ u s t, T.SameCorner u s t → region s = region t) (χ g : R → ℤ) (F G : T.GermFrame)
    [Fintype (FirstEnds G)] [Fintype (Nodes T)] {κ : (R → ι) → FirstEnds G → Type*}
    [∀ φ e, Fintype (κ φ e)] {b : ∀ φ e, κ φ e → firstSpace V ε G (φ ∘ region) e}
    {b' : ∀ φ e, κ φ e → secondSpace V ε G (φ ∘ region) e}
    (hb : ∀ φ e, IsDualPair (edgeForm k θ V ε G (φ ∘ region) e) (b φ e) (b' φ e)) :
    shadowStateSum k θ V r ε F region χ g =
      ∑ᶠ φ : R → ι, (∏ᶠ Y : R, ribbonScalarDim k θ (V (φ Y)) ^ χ Y * r (φ Y) ^ g Y) *
        ∑ p : ∀ e, κ φ e, ∏ n, nodeValue k θ V ε G (φ ∘ region)
          (germVectorOf k V r ε G (φ ∘ region) (fun e => b φ e (p e)) fun e => b' φ e (p e)) n := by
  refine finsum_congr fun φ => congrArg _ ?_
  rw [← vertexEdgeFactor_eq_sum hval (b φ) (b' φ) (hb φ)]
  exact vertexEdgeFactor_eq_of_frames hθ h hr hT hval
    (fun u s t hst => congrArg φ (hreg u s t hst)) G F

end FurtherTheory.ShadowFrames
