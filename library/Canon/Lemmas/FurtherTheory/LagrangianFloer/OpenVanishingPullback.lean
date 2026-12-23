/-
Pull back of vanishing cycles of local systems along open embeddings.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenVanishingMap

/-!
# Pull back of vanishing cycles of local systems along open embeddings

## Main results

* `FurtherTheory.LagrangianFloer.quasiIso_vanishingCyclesPullback`: pull back along an open
  embedding is a quasi-isomorphism.
-/

open Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [CommRing k]
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {U U' : Type} [TopologicalSpace U] [ChartedSpace E U]
  [IsManifold 𝓘(ℂ, E) ω U] [TopologicalSpace U'] [ChartedSpace E' U'] [IsManifold 𝓘(ℂ, E') ω U']
  {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯} {f' : C^ω⟮𝓘(ℂ, E'), U'; 𝓘(ℂ), ℂ⟯}
  {Q Q' : Type} [TopologicalSpace Q] [TopologicalSpace Q'] {p : Q → U} {p' : Q' → U'}
  {hp : IsDoubleCovering p} {hp' : IsDoubleCovering p'} {X : Set U} {X' : Set U'}
  {hX : ∀ x ∈ X, f x = 0} {hX' : ∀ x ∈ X', f' x = 0} (G : C(U', U)) (m : C(Q', Q))
  (hf : ∀ u, f' u = f (G u)) (hG : Set.MapsTo G X' X) (hm : ∀ y, p (m y) = G (p' y))
  (hm' : ∀ y z, p' y = p' z → m y = m z → y = z)

/-- **Pull back of vanishing cycles along an open embedding is a quasi-isomorphism.** -/
theorem quasiIso_vanishingCyclesPullback (h : IsOpenEmbedding G) :
    QuasiIso (vanishingCyclesPullback k (hp := hp) (hp' := hp') (hX := hX) (hX' := hX') G m hf hG hm
      hm') :=
  have := isIso_adjunct_localSystemMap (k := k) (hp := hp) hp' G m hm hm'
  quasiIso_vanishingCyclesMap hf _ (G := TopCat.ofHom G) h _ inferInstance

end FurtherTheory.LagrangianFloer

end
