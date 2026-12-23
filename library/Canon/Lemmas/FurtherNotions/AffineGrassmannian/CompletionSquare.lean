import Canon.Lemmas.FurtherNotions.AffineGrassmannian.CompletionRings
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.GluingSquare

/-!
# The gluing square of a completion

Let `T` be a completion of `S` along an element `f` that is not a zero divisor.  Then flat affine
schemes over `Spec S` are glued from schemes over `Spec S[1/f]` and over `Spec T`.

## Main results

* `FurtherNotions.TorsorGluing.isGluingSquare_of_isPowerCompletion`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry BeilinsonDrinfeldGrassmannian CommRingCat

namespace FurtherNotions.TorsorGluing

/-- A map to a spectrum as a map of rings. -/
def ringMap {N : Scheme.{u}} {S : CommRingCat.{u}} (n : N ⟶ Spec S) : S ⟶ Γ(N, ⊤) :=
  (Scheme.ΓSpecIso S).inv ≫ n.appTop

theorem toSpecΓ_ringMap {N : Scheme.{u}} {S : CommRingCat.{u}} (n : N ⟶ Spec S) :
    N.toSpecΓ ≫ Spec.map (ringMap n) = n := by
  rw [ringMap, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

/-- A flat map to a spectrum as a flat map of rings. -/
theorem flat_ringMap {N : Scheme.{u}} [IsAffine N] {S : CommRingCat.{u}} (n : N ⟶ Spec S) [Flat n] :
    (ringMap n).hom.Flat :=
  .comp (.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).inv))
    (HasRingHomProperty.appTop @Flat n ‹_›)

/-- A cartesian square of affine schemes over a map of spectra gives a cocartesian square of
rings. -/
theorem isPushout_ringMap {N P : Scheme.{u}} {S S' : CommRingCat.{u}} {σ : S ⟶ S'}
    {n : N ⟶ Spec S} {a : P ⟶ Spec S'} {p : P ⟶ N} [IsAffine N]
    (h : IsPullback p a n (Spec.map σ)) : IsPushout (ringMap n) σ p.appTop (ringMap a) :=
  (isPushout_appTop_of_isPullback h).of_iso (Scheme.ΓSpecIso S) (Iso.refl _) (Scheme.ΓSpecIso S')
    (Iso.refl _) (by simp [ringMap]) (Scheme.ΓSpecIso_naturality σ) (by simp) (by simp [ringMap])

/-- A cocartesian square of rings gives a cartesian square of affine schemes. -/
theorem isPullback_of_ringMap {P : Scheme.{u}} {S S' A : CommRingCat.{u}} {σ : S ⟶ S'} {α : S ⟶ A}
    {a : P ⟶ Spec S'} [IsAffine P] {p : A ⟶ Γ(P, ⊤)} (h : IsPushout α σ p (ringMap a)) :
    IsPullback (P.toSpecΓ ≫ Spec.map p) a (Spec.map α) (Spec.map σ) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ h).of_iso' P.isoSpec (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp [Scheme.isoSpec]) (by simp [Scheme.isoSpec, toSpecΓ_ringMap]) (by simp)
    (by simp)

variable {S T S' T' : Type u} [CommRing S] [CommRing T] [CommRing S'] [CommRing T'] [Algebra S T]
  [Algebra S S'] {f : S} [IsLocalization.Away f S'] [Algebra T T']
  [IsLocalization.Away (algebraMap S T f) T'] [Algebra S' T'] [Algebra S T'] [IsScalarTower S T T']
  [IsScalarTower S S' T']

omit [IsLocalization.Away (algebraMap S T f) T'] [IsScalarTower S T T'] [IsScalarTower S S' T'] in
/-- Every point of the spectrum of `S` lies off the divisor or comes from the completion. -/
theorem mem_range_of_isPowerCompletion (hT : IsPowerCompletion f T) (y : Spec (.of S)) :
    y ∈ Set.range (Spec.map (ofHom (algebraMap S S'))) ∨
      y ∈ Set.range (Spec.map (ofHom (algebraMap S T))) := by
  by_cases hy : f ∈ y.asIdeal
  · obtain ⟨π⟩ := hT.nonempty_algHom_retraction
    obtain ⟨z, hz⟩ : y ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {f}))) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
      exact (Ideal.span_singleton_le_iff_mem _).2 hy
    refine .inr ⟨PrimeSpectrum.comap π.toRingHom z, ?_⟩
    rw [← hz]
    exact congrArg (fun φ => PrimeSpectrum.comap φ z) (RingHom.ext π.commutes :
      π.toRingHom.comp (algebraMap S T) = Ideal.Quotient.mk (Ideal.span {f}))
  · exact .inl ((PrimeSpectrum.localization_away_comap_range S' f).ge hy)

/-- The spectra of `S`, `S[1/f]` and of a completion along `f` form a gluing square. -/
theorem isGluingSquare_of_isPowerCompletion (hT : IsPowerCompletion f T) (hf : IsSMulRegular S f) :
    IsGluingSquare (Spec.map (ofHom (algebraMap S' T'))) (Spec.map (ofHom (algebraMap T T')))
      (Spec.map (ofHom (algebraMap S S'))) (Spec.map (ofHom (algebraMap S T))) where
  mem_range := mem_range_of_isPowerCompletion hT
  isPullback_appTop {N P Q M n a b m p q m₁ m₂} _ _ hp hq hm w := by
    have : IsAffine N := isAffine_of_isAffineHom n
    have : IsAffine Q := .of_isPullback hq.flip
    exact isPullback_of_isPushout (S' := S') (T' := T') hT hf (flat_ringMap n)
      (isPushout_ringMap hp) (isPushout_ringMap hq) (isPushout_ringMap hm)
      (by rw [← Scheme.Hom.comp_appTop, w, Scheme.Hom.comp_appTop])
  exists_isPullback := by
    intro P Q M a b m m₁ m₂ _ _ _ _ h₁ h₂
    have : IsAffine P := isAffine_of_isAffineHom a
    have : IsAffine Q := isAffine_of_isAffineHom b
    obtain ⟨A, α, p, q, hα, hp, hq, w⟩ := exists_isPushout (S' := S') (T' := T') hT hf
      (flat_ringMap a) (flat_ringMap b) (isPushout_ringMap h₁) (isPushout_ringMap h₂)
    refine ⟨Spec A, Spec.map α, P.toSpecΓ ≫ Spec.map p, Q.toSpecΓ ≫ Spec.map q,
      HasRingHomProperty.Spec_iff.2 hα, inferInstance, isPullback_of_ringMap hp,
      isPullback_of_ringMap hq, ?_⟩
    rw [Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, w,
      Spec.map_comp]

end FurtherNotions.TorsorGluing
