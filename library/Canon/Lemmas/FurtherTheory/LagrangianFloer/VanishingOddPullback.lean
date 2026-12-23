/-
Odd cochains compute the pull back of vanishing cycles of holomorphic functions.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddCyclesPullback

/-!
# Pull back of vanishing cycles of holomorphic functions and odd cochains

## Main results

* `FurtherTheory.LagrangianFloer.derivedMap_vanishingCyclesOddIso_comp`: the isomorphism of the
  vanishing cycles of a local system with the cone of sheaves of odd cochains is natural for pull
  back.
-/

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [Field k] {U Q U' Q' : Type} [TopologicalSpace U] [TopologicalSpace Q]
  {p : Q → U} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'}
  {hp : IsDoubleCovering p} {hp' : IsDoubleCovering p'} {G : C(U', U)} {m : C(Q', Q)}
  (hm : ∀ y, p (m y) = G (p' y)) (hm' : ∀ y z, p' y = p' z → m y = m z → y = z)
  [MetrizableSpace U] [MetrizableSpace U']
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ω U] [ChartedSpace E' U']
  [IsManifold 𝓘(ℂ, E') ω U'] {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯} {f' : C^ω⟮𝓘(ℂ, E'), U'; 𝓘(ℂ), ℂ⟯}
  {X : Set U} {X' : Set U'} (hX : ∀ x ∈ X, f x = 0) (hX' : ∀ x ∈ X', f' x = 0)
  (h : ∀ u, f' u = f (G u)) (hG : Set.MapsTo G X' X)

/-- Odd cochains compute the pull back of the vanishing cycles of holomorphic functions. -/
theorem derivedMap_vanishingCyclesOddIso_comp :
    derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) (restrictMap G hG))
        (vanishingCyclesOddIso hp f hX).hom ≫
      DerivedCategory.Q.map (oddVanishingCyclesPullback k (j := restrictMap G hG)
        (G := TopCat.ofHom G) rfl h (coverHomOver hm) (coverHomOver_comm hm hm')) =
    DerivedCategory.Q.map (vanishingCyclesPullback k (hX := hX) (hX' := hX') G m h hG hm hm') ≫
      (vanishingCyclesOddIso hp' f' hX').hom :=
  let := NormedSpace.restrictScalars ℝ ℂ E
  let := NormedSpace.restrictScalars ℝ ℂ E'
  derivedMap_oddCyclesIso_comp (k := k) (hp := hp) (hp' := hp') hm hm' h f.contMDiff.continuous
    (fun x => ⟨chartAt E x, mem_chart_source E x⟩) f'.contMDiff.continuous
      (fun x => ⟨chartAt E' x, mem_chart_source E' x⟩) (j := restrictMap G hG) rfl

end FurtherTheory.LagrangianFloer

end
