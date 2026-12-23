/-
Vanishing cycles of a double cover and vanishing cycles twisted by square roots.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddDatum
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingOddPullback

/-!
# Vanishing cycles of double covers of square roots

Over a field, the vanishing cycles with coefficients in the local system of a double cover are those
twisted by the square roots of a function, if the double cover consists of these square roots.
-/

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

open FarTopology.SkeinFloer (sqrtCover sqrtDeck sqrtCoverMap twistedVanishingCycles
  twistedVanishingCyclesPullback)

variable {k : Type} [Field k] {U Q U' Q' : Type} [TopologicalSpace U] [TopologicalSpace Q]
  {p : Q → U} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'}
  {hp : IsDoubleCovering p} {hp' : IsDoubleCovering p'} [MetrizableSpace U] [MetrizableSpace U']
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ω U] [ChartedSpace E' U']
  [IsManifold 𝓘(ℂ, E') ω U'] {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯} {f' : C^ω⟮𝓘(ℂ, E'), U'; 𝓘(ℂ), ℂ⟯}
  {Y : Set U} {Y' : Set U'} (hY : ∀ x ∈ Y, f x = 0) (hY' : ∀ x ∈ Y', f' x = 0)
  {φ : U → ℂ} {φ' : U' → ℂ}
  (u : coverOver hp ⟶ sqrtCover (U := TopCat.of U) φ) (hu : coverSwap hp ≫ u = u ≫ sqrtDeck _)
  (u' : coverOver hp' ⟶ sqrtCover (U := TopCat.of U') φ')
  (hu' : coverSwap hp' ≫ u' = u' ≫ sqrtDeck _) [IsIso u] [IsIso u'] (n : ℕ)

/-- The inclusion of a subset. -/
abbrev subsetIncl (Y : Set U) : TopCat.of Y ⟶ TopCat.of U :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The vanishing cycles twisted by square roots are those of the double cover. -/
def twistedCyclesIso :
    DerivedCategory.Q.obj (twistedVanishingCycles k (U := TopCat.of U) f φ (subsetIncl Y) n) ≅
      DerivedCategory.Q.obj ((vanishingCycles k f hp hY)⟦(n : ℤ) - 1⟧) :=
  DerivedCategory.Q.mapIso (twistedVanishingCyclesIso k (subsetIncl Y) u hu n) ≪≫
    (derivedShiftIso (vanishingCyclesOddIso hp f hY) _).symm

variable {G : C(U', U)} {m : C(Q', Q)} (hm : ∀ y, p (m y) = G (p' y))
  (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) (h : ∀ u, f' u = f (G u))
  (hφ : ∀ u, φ' u = φ (G u)) (hG : Set.MapsTo G Y' Y)
  (hmu : (Over.map (TopCat.ofHom G)).map u' ≫ sqrtCoverMap (TopCat.ofHom G) hφ =
    coverHomOver hm ≫ u)

include hmu in
/-- Compatibility for vanishing cycles twisted by square roots and for those of double covers. -/
theorem isCompatible_twistedCycles_iff {X : TopCat.{0}} {x : TopCat.of Y ⟶ X}
    {x' : TopCat.of Y' ⟶ X} {K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}
    (hc : restrictMap G hG ≫ x = x')
    (θ : InverseImageIso k x K (twistedVanishingCycles k (U := TopCat.of U) f φ (subsetIncl Y) n))
    (θ' : InverseImageIso k x' K
      (twistedVanishingCycles k (U := TopCat.of U') f' φ' (subsetIncl Y') n)) :
    θ.IsCompatible θ' (restrictMap G hG) hc (twistedVanishingCyclesPullback k
        (j := restrictMap G hG) (G := TopCat.ofHom G) rfl h hφ n) ↔
      (θ.trans (twistedCyclesIso hY u hu n)).IsCompatible (θ'.trans (twistedCyclesIso hY' u' hu' n))
        (restrictMap G hG) hc (inverseImageShift (vanishingCyclesPullback k (hX := hY) (hX' := hY')
          G m h hG hm hm') ((n : ℤ) - 1)) := by
  have h₁ := isCompatible_twisted_iff k (i := subsetIncl Y) (i' := subsetIncl Y')
    (j := restrictMap G hG) (G := TopCat.ofHom G) rfl h hφ (coverHomOver hm)
      (coverHomOver_comm hm hm') u hu u' hu' hmu n hc θ θ'
  have h₂ := InverseImageIso.isCompatible_shift_iff ((n : ℤ) - 1)
    (θ.trans (twistedCyclesIso hY u hu n)) (θ'.trans (twistedCyclesIso hY' u' hu' n))
    (restrictMap G hG) hc _ _ (derivedMap_vanishingCyclesOddIso_comp (k := k) (hp := hp)
      (hp' := hp') hm hm' hY hY' h hG)
  refine h₁.trans (Iff.trans ?_ h₂.symm)
  rw [twistedCyclesIso, twistedCyclesIso, ← InverseImageIso.trans_trans,
    ← InverseImageIso.trans_trans, InverseImageIso.trans_symm_trans,
    InverseImageIso.trans_symm_trans]

end FurtherTheory.LagrangianFloer

end
