import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.ChartForms
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.LinearMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.StratumSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointChart

/-!
# The lines on which a map of constant rank does not vanish

Let a map from a vector bundle have constant rank on a locally closed substack. For the sheaves on
this substack, the powers of the Chern class of the tautological character, below the rank, are a
basis of the classes on the lines on which the map does not vanish. Over charts the map is a
surjection to a trivial bundle, as far as its kernel is concerned.

## Main results

* `FurtherNotions.WebsterWilliamson.isExtBasis_of_rank_eq`
-/

universe w

open CategoryTheory Limits Abelian Matrix Opposite

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson QuotientStack Chart Charts StatementNotions.EtaleCohomology

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [IsAlgClosed F] {S : QuotientStack k} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
  {V : VectorBundle S ι} (τ : V.Matrices ι') {U U' : OpenPart S} {m : ℕ}
  (hm : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ U'.1 L → x ∉ U.1 L →
    (τ.value x).rank = m) (c : ChernClasses.{w} k F ℓ)
  (hl : (V.projection.comp τ.nonzeroPart.inclusion).IsSmooth) (b : ℤ)

include hm

/-- **The lines on which a map of constant rank does not vanish**: the powers of the Chern class of
the tautological character, below the rank, are a basis of the classes. -/
theorem isExtBasis_of_rank_eq {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    (hX : stratumSheaves F ℤ_[ℓ] U U' X) (n : ℕ) :
    IsExtBasis (inverseImage hl ℤ_[ℓ]) (fun i : Fin m ↦ c.inverseImagePow
      (V.lineCharacter.pullback τ.nonzeroPart.inclusion) hl b i) X n := by
  refine isExtBasis_of_stratumSheaves hl (G := fun p ↦ p.point ∈ U.1 p.ring ∨
    ∃ (r : Fin m → ι') (s : Fin m → ι), IsUnit ((τ.value p.point).submatrix r s))
      (fun q hq P ↦ ?_) (fun p hp hp' X s hs n ↦ ?_) hX n
  · let L := P.asIdeal.ResidueField
    let f := IsScalarTower.toAlgHom k q.ring L
    -- étale neighbourhoods where a function is invertible
    have key (a : q.ring) (ha : f a ≠ 0) : ∃ (p : Chart S F) (g : p ⟶ q), IsEtale g ∧
        P ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧ IsUnit (g.algHom a) ∧
          mapPoint g.algHom q.point = p.point := by
      have : Algebra.Etale q.ring (Localization.Away a) := .of_isLocalizationAway a
      exact ⟨_, q.ofEtaleMap (Localization.Away a), q.isEtale_ofEtaleMap _,
        (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).ge
          fun h ↦ ha (Ideal.algebraMap_residueField_eq_zero.2 h),
        IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a, rfl⟩
    by_cases h : mapPoint f q.point ∈ U.1 L
    · obtain ⟨I, hI⟩ := U.2 q.ring q.point
      obtain ⟨a, ha, ha'⟩ : ∃ a ∈ I, f a ≠ 0 := by
        by_contra! h'
        exact top_ne_bot (((hI _ _).1 h).symm.trans ((Ideal.map_eq_bot_iff_le_ker _).2 h'))
      obtain ⟨p, g, hg, hP, hu, hp⟩ := key a ha'
      exact ⟨p, g, hg, hP, .inl (hp ▸ (hI _ _).2
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) hu))⟩
    · obtain ⟨r, s, hrs⟩ := exists_isUnit_submatrix (hm L _ (OpenPart.map f hq) h)
      have hd {A : Type} [CommRing A] [Algebra k A] (g : q.ring →ₐ[k] A) :
          IsUnit ((τ.value (mapPoint g q.point)).submatrix r s) ↔
            IsUnit (g ((τ.value q.point).submatrix r s).det) := by
        rw [isUnit_iff_isUnit_det, ← τ.map_value]
        exact iff_of_eq (congrArg IsUnit (g.toRingHom.map_det _).symm)
      obtain ⟨p, g, hg, hP, hu, hp⟩ := key _ ((hd f).1 hrs).ne_zero
      exact ⟨p, g, hg, hP, .inr ⟨r, s, hp ▸ (hd g.algHom).2 hu⟩⟩
  · obtain hp | ⟨r, s', hrs⟩ := hp
    · have := hs.epi
      exact isExtBasis_of_isZero (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
        (.of_epi_eq_zero s (sectionEquiv.injective (((isZero_restriction_iff_subsingleton X).1
          (isZero_restriction_of_isOpenQuotient hs) p hp).elim _ _))) n
    · let φ := Map.ofPoint p.point
      let σ : (V.pullback φ).Forms m := {
        value x := (τ.value (φ.onPoints x)).submatrix r id
        map_value f x := by
          rw [φ.onPoints_mapPoint, ← τ.map_value]
          rfl
        value_smul {A} _ _ g x := by
          have h : (V.pullback φ).value A g = 1 := map_one (V.value A)
          rw [h]
          exact Matrix.mul_one _ }
      have hσ {A : Type} [CommRing A] [Algebra k A] (x : p.ring →ₐ[k] A) :
          IsUnit ((τ.value (mapPoint x p.point)).submatrix r s') := by
        rw [← τ.map_value]
        exact hrs.map x.toRingHom.mapMatrix
      obtain ⟨p₀, hp₀⟩ := exists_chartMap_ofPoint p
      have key (q : Chart S F) (hq : (chartMap p.isSmooth.ofPoint).obj p₀ = q)
          (s : freeSheaf ℤ_[ℓ] q ⟶ X) (hs : IsOpenQuotient (openSubstack_of_hom F U) s) :
          IsExtBasis (inverseImage hl ℤ_[ℓ]) (fun i : Fin m ↦ c.inverseImagePow
            (V.lineCharacter.pullback τ.nonzeroPart.inclusion) hl b i) X n := by
        subst hq
        refine isExtBasis_of_forms p.isSmooth.ofPoint V σ (fun {A} _ _ x ↦ ?_)
          (D' := τ.nonzeroPart) rfl (fun L _ _ x hx ↦ ?_) c p₀ hs hl b n
        · obtain ⟨N, hN⟩ := (hσ x).exists_right_inv
          refine ⟨(1 : Matrix ι ι A).submatrix id s' * N, ?_⟩
          rw [← Matrix.mul_assoc, ← hN]
          refine congrArg (· * N) ((submatrix_mul _ _ r id s' Function.bijective_id).symm.trans ?_)
          rw [Matrix.mul_one]
          rfl
        · obtain ⟨y, q⟩ : (spectrum k p.ring).Points L × LinePair ι L := x
          have h₁ := mulVec_eq_zero_iff_of_isUnit (hσ y) (hm L _ (OpenPart.map y hp') hx).le
            q.vector
          refine Iff.trans ?_ ((not_congr h₁).trans
            (τ.mem_nonzeroPart_iff (mapPoint y p.point) q).symm)
          exact exists_dotProduct_eq_one_iff
      exact key p hp₀ s hs

end FurtherNotions.WebsterWilliamson
