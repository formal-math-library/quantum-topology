import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Coordinates
import Canon.Lemmas.GeometricCanonicalBasis.LinearForm

/-!
# The zero locus of a linear form

A linear form on a bundle of affine spaces is a function on the total space, so it gives a morphism
from the total space to the affine line over the base. The inverse image of the affine line over the
zero locus of the linear form is the bundle over the zero locus, and there the morphism is the zero
section.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {Q H Z W : Scheme.{u}} {w : Q ⟶ H} {f : Γ(Q, ⊤)} {γ : Z ⟶ H} {n : ℕ}

/-- Over its zero locus a linear form takes its values in the zero section of the affine line. -/
theorem IsLinearForm.isPullback_zero (hf : IsLinearForm w f γ n) {q : W ⟶ Q} {b : W ⟶ Z}
    (sq : IsPullback q b w γ) :
    IsPullback q (affinePoint b 0) (affinePoint w f) (AffineSpace.map PUnit.{u + 1} γ) := by
  have hw : q ≫ affinePoint w f = affinePoint b 0 ≫ AffineSpace.map PUnit.{u + 1} γ := by
    rw [comp_affinePoint, affinePoint_map, sq.w, hf.appTop_eq_zero sq.w]
  have key (s : PullbackCone (affinePoint w f) (AffineSpace.map PUnit.{u + 1} γ)) :
      s.fst ≫ w = (s.snd ≫ AffineLine Z ↘ Z) ≫ γ := by
    have := s.condition =≫ (AffineLine H ↘ H)
    rwa [Category.assoc, Category.assoc, AffineSpace.homOfVector_over, AffineSpace.map_over,
      ← Category.assoc] at this
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s => sq.lift _ _ (key s))
    (fun s => sq.lift_fst _ _ _) (fun s => ?_) fun s t ht ht' => sq.hom_ext ?_ ?_⟩⟩
  · have h := congrArg (fun g => g.appTop.hom (AffineSpace.coord H PUnit.unit)) s.condition
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [affinePoint_appTop, AffineSpace.map_appTop_coord, hf.appTop_eq_zero (key s)] at h
    rw [comp_affinePoint, sq.lift_snd, map_zero, h, ← eq_affinePoint]
  · rw [ht, sq.lift_fst]
  · rw [sq.lift_snd, ← ht', Category.assoc, AffineSpace.homOfVector_over]

end ComparisonTheorems.GeometricCanonicalBasis
