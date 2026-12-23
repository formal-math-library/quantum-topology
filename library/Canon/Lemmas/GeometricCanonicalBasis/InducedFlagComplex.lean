import Canon.Lemmas.GeometricCanonicalBasis.ExteriorProduct
import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.FlagGood
import Canon.Lemmas.GeometricCanonicalBasis.ImageMapSmooth
import Canon.FurtherNotions.GeometricCanonicalBasis.Induction

/-!
# The complex induced from two direct images of constant sheaves

Let `ν` and `ν'` be two sequences of multiples of vertices. Lusztig's induction of the complexes
`L_ν` and `L_ν'` is the complex of the sequence that consists of `ν` and `ν'`.

## Main results

* `isTensorProduct_flagComplex`: the tensor product of the inverse images of `L_ν` and `L_ν'`.
* `isInduced_flagComplex`: the induction.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k]
  [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] {m m' : ℕ} {t w : I → ℕ} {ν : Fin m → I × ℕ}
  {ν' : Fin m' → I × ℕ}
  {ρ : flagScheme out inn k (t + w) (Fin.append (flagType ν) (flagType ν')) ⟶
    flagScheme out inn k (t + w) ![t, w]}

/-- The tensor product of the inverse images of `L_ν` and `L_ν'` on the space of the exact sequences
`0 → W → V → T → 0` comes from the space of the representations with a subrepresentation. -/
theorem isTensorProduct_flagComplex (hℓ : (ℓ : k) ≠ 0) (hν : ∑ r, flagType ν r = t)
    (hν' : ∑ r, flagType ν' r = w)
    (hρ : ρ ≫ flagMap out inn k (t + w) ![t, w] = flagMap out inn k (t + w) _)
    (hρ' : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k (t + w) _) (i : I) (s : T),
      (flagPoint (f ≫ ρ) i).sub s 1 = (flagPoint f i).sub s ⟨m, by omega⟩) :
    AdicComplex.IsTensorProduct
      ((AdicComplex.pullback ℓ (quotMap out inn k t w)).obj (flagComplex out inn k ℓ t ν))
      ((AdicComplex.pullback ℓ (subMap out inn k t w)).obj (flagComplex out inn k ℓ w ν'))
      ((AdicComplex.pullback ℓ (imageMap out inn k t w)).obj
        (((AdicComplex.pushforward ℓ ρ).obj (.constant ℓ _))⟦(Nat.card (ChartIndex out inn
          (flagType ν)) + Nat.card (ChartIndex out inn (flagType ν')) : ℤ)⟧)) := by
  obtain ⟨e⟩ := nonempty_iso_flagComplex out inn k ℓ t ν hν rfl
  obtain ⟨e'⟩ := nonempty_iso_flagComplex out inn k ℓ w ν' hν' rfl
  obtain ⟨P, α, β, c, hα, hβ, hP⟩ := exists_product (flagMap out inn k t (flagType ν))
    (quotMap out inn k t w) (flagMap out inn k w (flagType ν')) (subMap out inn k t w)
  obtain ⟨b, -, hb⟩ := exists_isPullback_coarsening hα hβ hP hρ hρ'
  have := isProper_flagMap out inn k (t + w) ![t, w]
  obtain ⟨f⟩ := (IsGood.of_comp ρ (flagMap out inn k (t + w) ![t, w])
    (hρ ▸ isGood_flagMap hℓ _)).nonempty_pullback_iso hb
      (flagMap out inn k (t + w) ![t, w] ≫ repSpace out inn k (t + w) ↘ Spec (.of k))
  refine ((isGood_flagMap hℓ _).isTensorProduct_pullback (isGood_flagMap hℓ _)
    (repSpace out inn k t ↘ Spec (.of k)) (repSpace out inn k w ↘ Spec (.of k)) hα hβ hP e
    e').of_iso (Iso.refl _) (Iso.refl _) ?_
  exact (shiftFunctor _ _).mapIso f.symm ≪≫
    (((AdicComplex.pullback ℓ (imageMap out inn k t w)).commShiftIso _).app _).symm

/-- Lusztig's induction of `L_ν` and `L_ν'` is the complex of the sequence `ν, ν'`. -/
theorem isInduced_flagComplex (hℓ : (ℓ : k) ≠ 0) (hν : ∑ r, flagType ν r = t)
    (hν' : ∑ r, flagType ν' r = w)
    (hρ : ρ ≫ flagMap out inn k (t + w) ![t, w] = flagMap out inn k (t + w) _)
    (hρ' : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k (t + w) _) (i : I) (s : T),
      (flagPoint (f ≫ ρ) i).sub s 1 = (flagPoint f i).sub s ⟨m, by omega⟩)
    (h : shiftSums AdicComplex.IsSimplePerverse
      ((AdicComplex.pushforward ℓ ρ).obj (.constant ℓ _))) :
    (flagComplex out inn k ℓ t ν).IsInduced (flagComplex out inn k ℓ w ν')
      (flagComplex out inn k ℓ (t + w) (Fin.append ν ν')) := by
  obtain ⟨e⟩ := nonempty_iso_flagComplex out inn k ℓ (t + w) (Fin.append ν ν')
    (by simp [flagType_append, Fin.sum_univ_add, hν, hν']) (flagType_append ν ν').symm
  rw [card_chartIndex_append out inn hν hν', Nat.cast_add, Nat.cast_add] at e
  refine ⟨_, (shiftSums AdicComplex.IsSimplePerverse).le_shift _ _ h,
    isTensorProduct_flagComplex hℓ hν hν' hρ hρ', ?_⟩
  exact ⟨e ≪≫ (shiftFunctor _ _).mapIso (eqToIso (by rw [hρ]) ≪≫
    ((AdicComplex.pushforwardComp ℓ ρ (flagMap out inn k (t + w) ![t, w])).app _).symm) ≪≫
    (shiftFunctorAdd _ _ _).app _ ≪≫
      (shiftFunctor _ _).mapIso (((AdicComplex.pushforward ℓ (flagMap out inn k (t + w)
        ![t, w])).commShiftIso _).app _).symm⟩

end ComparisonTheorems.GeometricCanonicalBasis
