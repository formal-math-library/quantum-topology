/-
The pull back of vanishing cycles and the triangle of nearby cycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PullbackTriangle
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedCycles

/-!
# The pull back of vanishing cycles as a map of triangles

* `FurtherTheory.LagrangianFloer.exists_triangle_vanishingCyclesPullback`: the pull backs of a local
  system, of its nearby cycles and of its vanishing cycles form a map of distinguished triangles.
-/

open CategoryTheory CochainComplex.mappingCone Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [CommRing k] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {U U' : Type} [TopologicalSpace U] [ChartedSpace E U]
  [IsManifold 𝓘(ℂ, E) ω U] [TopologicalSpace U'] [ChartedSpace E' U'] [IsManifold 𝓘(ℂ, E') ω U']
  {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯} {f' : C^ω⟮𝓘(ℂ, E'), U'; 𝓘(ℂ), ℂ⟯}
  {Q Q' : Type} [TopologicalSpace Q] [TopologicalSpace Q'] {p : Q → U} {p' : Q' → U'}
  {hp : IsDoubleCovering p} {hp' : IsDoubleCovering p'} {X : Set U} {X' : Set U'}
  {hX : ∀ x ∈ X, f x = 0} {hX' : ∀ x ∈ X', f' x = 0}

omit [IsManifold 𝓘(ℂ, E) ω U] [IsManifold 𝓘(ℂ, E') ω U'] in
/-- **The pull back of vanishing cycles is a map of triangles.**  Let `L` and `L' = G^* L` be the
local systems of the double covers.  The triangle `L → ψ_f L → φ_f L →` on the zeros of `f`, pulled
back along `G`, is mapped to the triangle `L' → ψ_{f'} L' → φ_{f'} L' →`: the first map is the pull
back of the local systems, the second one is a map `e` of their resolutions on the covers by
logarithms, which extends it, and the third one is the pull back of vanishing cycles. -/
theorem exists_triangle_vanishingCyclesPullback (G : C(U', U)) (m : C(Q', Q))
    (hf : ∀ u, f' u = f (G u)) (hG : MapsTo G X' X) (hm : ∀ y, p (m y) = G (p' y))
    (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) :
    ∃ e, (toCoverDirectImage k (U := TopCat.of U) f).app (localSystem k hp) ≫
          coverHom (G := TopCat.ofHom G) (exp_coverLog hf) e =
        localSystemMap k hp hp' G m hm hm' ≫ (directImageFunctor k (TopCat.ofHom G)).map
          ((toCoverDirectImage k (U := TopCat.of U') f').app (localSystem k hp')) ∧
      ∃ τ : (inverseImageFunctor k (restrictMap G hG)).mapTriangle.obj (triangle
            ((toNearbyCycles k (U := TopCat.of U) f (subsetIncl X)).app (localSystem k hp))) ⟶
          triangle ((toNearbyCycles k (U := TopCat.of U') f' (subsetIncl X')).app
            (localSystem k hp')),
        τ.hom₁ = restrictHom k (i := subsetIncl X) (i' := subsetIncl X') (j := restrictMap G hG)
            (G := TopCat.ofHom G) rfl (localSystemMap k hp hp' G m hm hm') ∧
          τ.hom₂ = restrictHom k (i := subsetIncl X) (i' := subsetIncl X') (j := restrictMap G hG)
              (G := TopCat.ofHom G) rfl (coverHom (exp_coverLog hf) e) ∧
            τ.hom₃ = vanishingCyclesPullback k (hX := hX) (hX' := hX') G m hf hG hm hm' :=
  exists_triangle_vanishingCyclesMap (i := subsetIncl X) (i' := subsetIncl X')
    (j := restrictMap G hG) (G := TopCat.ofHom G) rfl (exp_coverLog hf)
    (localSystemMap k hp hp' G m hm hm')

end FurtherTheory.LagrangianFloer

end
