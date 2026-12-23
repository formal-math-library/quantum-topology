import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Forgetting coordinates is smooth

For an injective map of finite sets of variables the projection of affine spaces is smooth, of
relative dimension the number of variables outside the image.

## Main results

* `LanglandsSatake.smoothOfRelativeDimension_rename`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace LanglandsSatake

/-- The projection given by an injective map of variables is smooth of relative dimension the
number of variables outside the image. -/
theorem smoothOfRelativeDimension_rename (R : Type u) [CommRing R] {σ τ : Type u} [Finite σ]
    [Finite τ] {f : σ → τ} (hf : Function.Injective f) {n : ℕ}
    (hn : Nat.card σ + n = Nat.card τ) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (rename (R := R) f).toRingHom)) := by
  classical
  let c : Set τ := (Set.range f)ᶜ
  let e : (c ⊕ σ : Type u) ≃ τ := (Equiv.sumComm _ _).trans
    (((Equiv.ofInjective f hf).sumCongr (Equiv.refl c)).trans (Equiv.Set.sumCompl (Set.range f)))
  have hc : Nat.card c = n := by
    have := Nat.card_congr e
    rw [Nat.card_sum] at this
    omega
  let E : MvPolynomial c (MvPolynomial σ R) ≃ₐ[R] MvPolynomial τ R :=
    (sumAlgEquiv R c σ).symm.trans (renameEquiv R e)
  have h1 := (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2
    (Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial (MvPolynomial σ R) c)
  rw [hc] at h1
  have he : (rename (R := R) f).toRingHom =
      E.toRingEquiv.toRingHom.comp (algebraMap _ (MvPolynomial c (MvPolynomial σ R))) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [E, algebraMap_eq]
    · simp [E, algebraMap_eq, e]
      rfl
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n), CommRingCat.hom_ofHom, he]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ _ h1)

end LanglandsSatake

end
