import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.Smooth
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Scaling

Étale coordinates remain étale coordinates if some of them are multiplied with a unit that is
another coordinate.

## Main result

* `weaklyEtale_eval₂RingHom_of_eq_mul`
-/

universe u

open AlgebraicGeometry MvPolynomial ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {R : Type*} [CommRing R] {σ τ : Type*}

/-- The unit of the Laurent polynomials. -/
def laurentUnit (A : Type*) [CommRing A] : (LaurentPolynomial A)ˣ where
  val := .T 1
  inv := .T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  inv_val := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero

theorem laurentPolynomial_ringHom_ext {A L : Type*} [CommRing A] [CommRing L]
    {f g : LaurentPolynomial A →+* L} (h : f.comp LaurentPolynomial.C = g.comp LaurentPolynomial.C)
    (h' : f (.T 1) = g (.T 1)) : f = g := by
  refine IsLocalization.ringHom_ext (.powers (Polynomial.X : Polynomial A)) ?_
  refine Polynomial.ringHom_ext' ?_ ?_
  · refine RingHom.ext fun a ↦ ?_
    simpa using congr($h a)
  · simpa using h'

/-- Multiplication of some of the variables with a unit of the Laurent polynomials. -/
def scaling (w : (LaurentPolynomial (MvPolynomial (σ ⊕ τ) R))ˣ) :
    LaurentPolynomial (MvPolynomial (σ ⊕ τ) R) →+* LaurentPolynomial (MvPolynomial (σ ⊕ τ) R) :=
  LaurentPolynomial.eval₂ (eval₂Hom (LaurentPolynomial.C.comp C)
    (Sum.elim (fun i ↦ .C (X (.inl i))) fun j ↦ w * .C (X (.inr j)))) (laurentUnit _)

theorem scaling_T_one (w : (LaurentPolynomial (MvPolynomial (σ ⊕ τ) R))ˣ) :
    scaling w (.T 1) = .T 1 :=
  (LaurentPolynomial.eval₂_T ..).trans (by rw [zpow_one]; rfl)

theorem scaling_X_inr (w : (LaurentPolynomial (MvPolynomial (σ ⊕ τ) R))ˣ) (j : τ) :
    scaling w (.C (X (.inr j))) = w * .C (X (.inr j)) :=
  (LaurentPolynomial.eval₂_C ..).trans (by simp)

theorem scaling_comp (w w' : (LaurentPolynomial (MvPolynomial (σ ⊕ τ) R))ˣ)
    (h : scaling w w' * w = 1) : (scaling w).comp (scaling w') = .id _ := by
  refine laurentPolynomial_ringHom_ext (MvPolynomial.ringHom_ext' ?_ ?_)
    (by rw [RingHom.comp_apply, scaling_T_one, scaling_T_one, RingHom.id_apply])
  · ext; simp [scaling]
  · rintro (i | j)
    · simp [scaling]
    · change scaling w (scaling w' (.C (X (.inr j)))) = _
      rw [scaling_X_inr, map_mul, scaling_X_inr, ← mul_assoc, h, one_mul]
      rfl

/-- Multiplication of some of the variables with the unit of the Laurent polynomials. -/
def scalingEquiv :
    LaurentPolynomial (MvPolynomial (σ ⊕ τ) R) ≃+* LaurentPolynomial (MvPolynomial (σ ⊕ τ) R) :=
  have h (w : (LaurentPolynomial (MvPolynomial (σ ⊕ τ) R))ˣ) :
      scaling w (laurentUnit _).1 = (laurentUnit _).1 := scaling_T_one w
  .ofRingHom (scaling (laurentUnit _)) (scaling (laurentUnit _)⁻¹)
    (scaling_comp _ _ ((congr_arg (_ * ·) (h _)).symm.trans (by
      rw [← map_mul, Units.inv_mul, map_one])))
    (scaling_comp _ _ (by rw [h, Units.mul_inv]))

end

/-- Cancellation for weakly étale homomorphisms. -/
theorem weaklyEtale_of_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    {g : B →+* C} [WeaklyEtale (Spec.map (CommRingCat.ofHom f))]
    (h : WeaklyEtale (Spec.map (CommRingCat.ofHom (g.comp f)))) :
    WeaklyEtale (Spec.map (CommRingCat.ofHom g)) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp] at h
  exact .of_comp _ (Spec.map (CommRingCat.ofHom f))

attribute [local instance] Polynomial.algebra in
/-- The polynomial ring over a weakly étale algebra. -/
theorem weaklyEtale_mapRingHom (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.WeaklyEtale A B] :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap A B)))) := by
  have : Algebra.WeaklyEtale (Polynomial A) (Polynomial B) :=
    weaklyEtale_of_algEquiv (Algebra.IsPushout.equiv A (Polynomial A) B (Polynomial B))
  exact (weaklyEtale_SpecMap_iff (Polynomial A) (Polynomial B)).2 this

/-- Weakly étale maps from polynomial rings, if the variable is a unit. -/
theorem weaklyEtale_eval₂_iff {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra.WeaklyEtale A B] {f : B →+* C} {t : Cˣ} :
    WeaklyEtale (Spec.map (CommRingCat.ofHom
      (LaurentPolynomial.eval₂ (f.comp (algebraMap A B)) t))) ↔
        WeaklyEtale (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f t.1))) := by
  have := weaklyEtale_mapRingHom A B
  have hL : Algebra.WeaklyEtale (Polynomial A) (LaurentPolynomial A) :=
    WeaklyEtale.of_isLocalization (.powers Polynomial.X)
  have := (weaklyEtale_SpecMap_iff (Polynomial A) (LaurentPolynomial A)).2 hL
  have h : (LaurentPolynomial.eval₂ (f.comp (algebraMap A B)) t).comp
        (algebraMap (Polynomial A) (LaurentPolynomial A)) =
      (Polynomial.eval₂RingHom f t.1).comp (Polynomial.mapRingHom (algebraMap A B)) :=
    Polynomial.ringHom_ext' (RingHom.ext fun a ↦ by simp) (by simp)
  refine ⟨fun _ ↦ weaklyEtale_of_comp (Polynomial.mapRingHom (algebraMap A B)) (h ▸ ?_),
    fun _ ↦ weaklyEtale_of_comp (algebraMap (Polynomial A) (LaurentPolynomial A)) (h ▸ ?_)⟩ <;>
  · rw [CommRingCat.ofHom_comp, Spec.map_comp]
    infer_instance

/-- Étale coordinates remain étale coordinates if some of them are multiplied with a unit that is
another coordinate. -/
theorem weaklyEtale_eval₂RingHom_of_eq_mul {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    {σ τ : Type u} [Algebra (MvPolynomial (σ ⊕ τ) R) B]
    [Algebra.WeaklyEtale (MvPolynomial (σ ⊕ τ) R) B] {f g : B →+* C} {t : Cˣ}
    (hf : WeaklyEtale (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f t.1))))
    (h₀ : ∀ r : R, g (algebraMap (MvPolynomial (σ ⊕ τ) R) B (MvPolynomial.C r)) =
      f (algebraMap (MvPolynomial (σ ⊕ τ) R) B (MvPolynomial.C r)))
    (h₁ : ∀ i : σ, g (algebraMap (MvPolynomial (σ ⊕ τ) R) B (X (.inl i))) =
      f (algebraMap (MvPolynomial (σ ⊕ τ) R) B (X (.inl i))))
    (h₂ : ∀ j : τ, g (algebraMap (MvPolynomial (σ ⊕ τ) R) B (X (.inr j))) =
      t * f (algebraMap (MvPolynomial (σ ⊕ τ) R) B (X (.inr j)))) :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom g t.1))) := by
  rw [← weaklyEtale_eval₂_iff (A := MvPolynomial (σ ⊕ τ) R)] at hf ⊢
  have h : LaurentPolynomial.eval₂ (g.comp (algebraMap (MvPolynomial (σ ⊕ τ) R) B)) t =
      (LaurentPolynomial.eval₂ (f.comp (algebraMap (MvPolynomial (σ ⊕ τ) R) B)) t).comp
        scalingEquiv.toRingHom := by
    refine laurentPolynomial_ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext fun r ↦ ?_) ?_) ?_
    · simpa [scalingEquiv, scaling] using h₀ r
    · rintro (i | j)
      · simpa [scalingEquiv, scaling] using h₁ i
      · change LaurentPolynomial.eval₂ _ t (.C _) =
          LaurentPolynomial.eval₂ _ t (scaling _ (.C (X (.inr j))))
        rw [scaling_X_inr, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C]
        refine (h₂ j).trans (congr_arg (· * _) ?_)
        exact ((LaurentPolynomial.eval₂_T ..).trans (by rw [zpow_one])).symm
    · change _ = LaurentPolynomial.eval₂ _ t (scaling _ (.T 1))
      rw [scaling_T_one, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
  rw [h, CommRingCat.ofHom_comp, Spec.map_comp]
  have : CategoryTheory.IsIso (CommRingCat.ofHom
    (scalingEquiv (R := R) (σ := σ) (τ := τ)).toRingHom) :=
      scalingEquiv.toCommRingCatIso.isIso_hom
  infer_instance

end FurtherNotions.WebsterWilliamson
