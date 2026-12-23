import Canon.Lemmas.Links2.Proofs.Morse.Adapted
import Canon.Lemmas.Links2.Proofs.TwoDim.Hom
import Canon.Published2.TwoDimBordism.ConnectedElementary

/-!
# Connected elementary bordisms of dimension two

The proofs allow a connected elementary bordism to have a Morse function without critical points, so
they count the cylinders over a circle; the official notion asks for exactly one critical point. The
two differ in nothing else.

## Main results

* `Published2.Links.TwoDim.isElementaryConnected_iff`: for every morphism, the notion of the proofs
  is the official one or the morphism is the cylinder of a diffeomorphism of connected manifolds.
* `Published2.Links.TwoDim.isElementaryConnected_iff_of_card_ne`: the two agree for
  bordisms whose ends have different numbers of components.
-/

open CategoryTheory Set
open scoped Manifold ContDiff
open Canon (Bord)

namespace Published2.Links.TwoDim

open Bordism TwoDimBordism

variable {X Y : Bord 1} {f : X ⟶ Y}

/-- An official connected elementary bordism is one of the proofs. -/
theorem isElementaryConnected_of_official (h : IsConnectedElementary ((toOfficial 1).map f)) :
    Canon.TQFT.IsElementaryConnected f := by
  obtain ⟨V, F, hV, hF, e⟩ := h
  obtain ⟨W, rfl⟩ : ∃ W, official W = V := ⟨ofOfficial V, official_ofOfficial V⟩
  let φ := officialDiffeomorph W
  refine ⟨W, φ.symm.surjective.connectedSpace φ.symm.continuous,
    ⟨F.toFun ∘ officialPoint W, (Morse.isAdaptedMorseFunction_iff W _).2 ⟨F, rfl⟩,
      fun x hx y hy => φ.injective (hF.unique ?_ ?_)⟩, (toOfficial 1).map_injective e⟩
  · exact (Canon.isCriticalPoint_comp_diffeomorph_iff φ).1 hx
  · exact (Canon.isCriticalPoint_comp_diffeomorph_iff φ).1 hy

/-- The cylinder of a diffeomorphism between connected manifolds is a connected elementary bordism
of the proofs. -/
theorem isElementaryConnected_ofDiffeomorph [ConnectedSpace X.manifold.carrier]
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier)
    (hφ : Canon.IsOrientationPreserving X.manifold.orientation Y.manifold.orientation φ) :
    Canon.TQFT.IsElementaryConnected (Bord.ofDiffeomorph φ hφ) :=
  ⟨Canon.Bordism.cylinder φ hφ,
    inferInstanceAs (ConnectedSpace (X.manifold.carrier × Icc (0 : ℝ) 1)),
    ⟨_, Canon.MorseExample.isAdaptedMorseFunction_cylinderHeight φ hφ, fun p hp =>
      (Canon.MorseExample.not_isCriticalPoint_cylinderHeight p hp).elim⟩, rfl⟩

/-- **Connected elementary bordisms.** For every morphism, the notion of the proofs is the official
one, or the morphism is the cylinder of a diffeomorphism between connected manifolds. -/
theorem isElementaryConnected_iff : Canon.TQFT.IsElementaryConnected f ↔
    IsConnectedElementary ((toOfficial 1).map f) ∨
      ConnectedSpace X.manifold.carrier ∧ Canon.TQFT.IsDiffeoHom f := by
  constructor
  · rintro ⟨W, hW, ⟨g, hg, hu⟩, rfl⟩
    rcases hu.eq_empty_or_singleton with h | ⟨z, hz⟩
    · right
      obtain ⟨g', hg', hmod, -⟩ := Canon.Bordism.exists_isStandardMorse_isModification hg isOpen_univ
        (subset_univ _) (subset_univ _) (subset_univ _) finite_empty fun _ _ => notMem_empty _
      obtain ⟨σ, hσ, e⟩ := Canon.TQFT.exists_ofDiffeomorph_of_noCriticalPoint hg' fun z hz =>
        (h ▸ (hmod.isCriticalPoint_iff z).1 hz : z ∈ (∅ : Set W.carrier))
      obtain ⟨φ, -⟩ := Canon.Bord.homMk_eq_iff.1 e
      exact ⟨(Prod.fst_surjective.comp φ.surjective).connectedSpace
        (continuous_fst.comp φ.continuous), σ, hσ, e⟩
    · left
      obtain ⟨F, rfl⟩ := (Morse.isAdaptedMorseFunction_iff W g).1 hg
      let φ := officialDiffeomorph W
      have hc : ∀ x, Canon.IsCriticalPoint (Canon.collarModel 1) (F.toFun ∘ officialPoint W) x ↔
          Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun (φ x) := fun x =>
        Canon.isCriticalPoint_comp_diffeomorph_iff φ
      refine ⟨official W, F, φ.surjective.connectedSpace φ.continuous,
        ⟨φ z, (hc z).1 ((Set.ext_iff.1 hz z).2 rfl), fun y hy => ?_⟩, rfl⟩
      exact φ.symm_apply_eq.1 ((Set.ext_iff.1 hz _).1 ((hc _).2 ((φ.apply_symm_apply y).symm ▸ hy)))
  · rintro (h | ⟨hX, φ, hφ, rfl⟩)
    · exact isElementaryConnected_of_official h
    · exact isElementaryConnected_ofDiffeomorph φ hφ

/-- The two notions agree for bordisms whose ends have different numbers of components. -/
theorem isElementaryConnected_iff_of_card_ne
    (h : Nat.card (ConnectedComponents X.manifold.carrier) ≠
      Nat.card (ConnectedComponents Y.manifold.carrier)) :
    Canon.TQFT.IsElementaryConnected f ↔ IsConnectedElementary ((toOfficial 1).map f) :=
  isElementaryConnected_iff.trans
    (or_iff_left fun hf => h (Canon.TQFT.componentCount_eq_of_isDiffeoHom hf.2))

end Published2.Links.TwoDim
