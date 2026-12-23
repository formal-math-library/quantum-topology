/-
The gluing equations and the developing map of shapes.
-/
import Canon.Lemmas.ComplementaryLemmas.DevelopingHolonomy.Conjugate
import Canon.Lemmas.KnotResurgence.GluingEquations.FaceHolonomy

/-!
# The gluing equations and the developing map

Shapes of the tetrahedra of an oriented ideal triangulation have a developing map exactly when they
solve the gluing equations, and its holonomies are then one class up to conjugation.  This is the
map from the solutions of the gluing equations to the classes of representations.

## Main results

* `TuraevViro.GluedTetrahedra.exists_hasDevelopingHolonomy_iff`
* `TuraevViro.GluedTetrahedra.gluingEquations_iff_exists_conj`
-/

noncomputable section

open Hyperbolic Published3
open UpperHalfSpace (edgeParameters)
open scoped MatrixGroups

namespace TuraevViro.GluedTetrahedra

attribute [local instance] sphereMoebiusAction

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The gluing equations**: the shapes of the tetrahedra of an oriented ideal triangulation have a
developing map, with some holonomy, if and only if none is `0` or `1` and the parameters of the
tetrahedra around each edge multiply to `1`. -/
theorem exists_hasDevelopingHolonomy_iff [PathConnectedSpace M] (h : T.IsOrientedIdeal) (x₀ : M)
    (z : T.Tet → ℂ) :
    (∃ ρ : FundamentalGroup M x₀ →* PSL(2, ℂ), T.HasDevelopingHolonomy z ρ) ↔
      (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
        ∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1 := by
  refine ⟨fun ⟨ρ, hρ⟩ => ⟨hρ.1, ?_⟩, fun ⟨hz, he⟩ => ?_⟩
  · obtain ⟨hz, γ, g, hg⟩ := hρ
    have hv (t : T.Tet) := IdealShapes.injective_idealVertices (hz t)
    have hs (t : T.Tet) : shapeParameter (idealVertices (z t)) = z t :=
      shapeParameter_infty_zero_one _
    have key := (IdealShapes.deckHolonomy_eq_one_iff h hv (deck := fun f =>
      (g (T.side (f, false)).1 : PSL(2, ℂ))⁻¹ * (ρ (T.crossingLoop γ f))⁻¹ *
        (g (T.side (f, true)).1 : PSL(2, ℂ))) fun f b hb => ?_).1
      ((deckHolonomy_eq_one_iff_exists_hom h x₀ _).2 ⟨ρ, γ, fun t => g t, fun f => rfl⟩)
    · simpa only [hs] using key
    · obtain ⟨A, hA, hv⟩ := hg f
      have e : ((A : PSL(2, ℂ)) * (g (T.side (f, false)).1 : PSL(2, ℂ))) •
          idealVertices (z (T.side (f, false)).1) b = (g (T.side (f, true)).1 : PSL(2, ℂ)) •
            idealVertices (z (T.side (f, true)).1) (T.perm f b) := hv b hb
      rw [mul_smul, ← e, ← hA, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
  · have hv (t : T.Tet) := IdealShapes.injective_idealVertices (hz t)
    have hs (t : T.Tet) : shapeParameter (idealVertices (z t)) = z t :=
      shapeParameter_infty_zero_one _
    obtain ⟨deck, hdeck⟩ := IdealShapes.exists_deck T hv
    obtain ⟨ρ, γ, k, hk⟩ := (deckHolonomy_eq_one_iff_exists_hom h x₀ deck).1
      ((IdealShapes.deckHolonomy_eq_one_iff h hv hdeck).2 (by simpa only [hs] using he))
    choose g hg using fun t => QuotientGroup.mk_surjective (k t)
    choose A hA using fun f => QuotientGroup.mk_surjective (ρ (T.crossingLoop γ f))
    refine ⟨ρ, hz, γ, g, fun f => ⟨A f, hA f, fun b hb => ?_⟩⟩
    change ((A f : PSL(2, ℂ)) * (g (T.side (f, false)).1 : PSL(2, ℂ))) •
      idealVertices (z (T.side (f, false)).1) b = (g (T.side (f, true)).1 : PSL(2, ℂ)) •
        idealVertices (z (T.side (f, true)).1) (T.perm f b)
    rw [hg, hg, hA, ← hdeck f b hb, hk f]
    simp only [mul_smul, smul_inv_smul]

/-- **The developing map of shapes.**  Shapes of the tetrahedra of an oriented ideal triangulation
of a path-connected space solve the gluing equations, none being `0` or `1`, if and only if the
holonomies of their developing map are one class of homomorphisms of the fundamental group up to
conjugation. -/
theorem gluingEquations_iff_exists_conj [PathConnectedSpace M] (h : T.IsOrientedIdeal) (x₀ : M)
    (z : T.Tet → ℂ) :
    ((∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
        ∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) ↔
      ∃ ρ₀ : FundamentalGroup M x₀ →* PSL(2, ℂ), ∀ ρ : FundamentalGroup M x₀ →* PSL(2, ℂ),
        T.HasDevelopingHolonomy z ρ ↔ ∃ C, ρ = (MulAut.conj C).toMonoidHom.comp ρ₀ := by
  rw [← exists_hasDevelopingHolonomy_iff h x₀]
  refine exists_congr fun ρ₀ => ⟨fun h₀ ρ => ⟨fun hρ => ?_, fun ⟨C, hC⟩ => ?_⟩, fun hρ => ?_⟩
  · exact ComplementaryLemmas.DevelopingHolonomy.exists_eq_conj h₀ hρ
  · exact hC ▸ ComplementaryLemmas.DevelopingHolonomy.conj h₀ C
  · exact (hρ ρ₀).2 ⟨1, by rw [map_one]; rfl⟩

end TuraevViro.GluedTetrahedra

end
