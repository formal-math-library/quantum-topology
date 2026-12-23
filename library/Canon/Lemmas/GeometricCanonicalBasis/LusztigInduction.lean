import Canon.Lemmas.GeometricCanonicalBasis.FlagPairDimension
import Canon.Lemmas.GeometricCanonicalBasis.FrameDimension
import Canon.Lemmas.GeometricCanonicalBasis.InducedComplex
import Canon.Lemmas.GeometricCanonicalBasis.InducedFlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.InducedSummands
import Canon.Lemmas.GeometricCanonicalBasis.InductionLaws
import Canon.Lemmas.GeometricCanonicalBasis.UnionComplex

/-!
# The laws of Lusztig's induction hold

Let the complexes `L_ν` of the disjoint union of two copies of a quiver be direct sums of shifts of
stout perverse sheaves. The exterior tensor product of `L_ν` and `L_ν'` is one of these complexes.
So it comes from a direct sum of shifts of stout perverse sheaves on the variety of representations
with a stable subrepresentation. This gives the laws of the induction.

## Main results

* `shiftSums_isStout_of_flagComplex`: the complex with this exterior tensor product.
* `inductionLaws_of_isStout`: the laws.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k]
  [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) {m m' : ℕ} {t w d : I → ℕ}
  {ν : Fin m → I × ℕ} {ν' : Fin m' → I × ℕ}

include hℓ

/-- The complexes `L_ν` are constructible. -/
theorem isConstructible_flagComplex : (flagComplex out inn k ℓ d ν).IsConstructible :=
  isConstructible_shift ((isGood_flagMap hℓ _).isConstructible_pushforward
    (IsPullback.id_horiz _) (repSpace out inn k d ↘ Spec (.of k)) isConstructible_constant) _

/-- The complexes `L_ν` have no endomorphisms of odd degree. -/
theorem flagComplex_eq_zero_of_odd (h : ∑ r, flagType ν r = d) {n : ℤ} (hn : Odd n)
    (f : flagComplex out inn k ℓ d ν ⟶ (flagComplex out inn k ℓ d ν)⟦n⟧) : f = 0 := by
  obtain ⟨e⟩ := nonempty_iso_flagComplex out inn k ℓ d _ h rfl
  let L := flagImage ℓ out inn k d (flagType ν)
  obtain ⟨g, hg⟩ := (homShiftEquiv (PadicAlgCl ℓ) L L (add_comm n _)).surjective
    (e.inv ≫ f ≫ e.hom⟦n⟧' )
  rw [hom_flagImage_eq_zero hℓ (fun i => by rw [← h, Finset.sum_apply]) hn g, map_zero] at hg
  rw [← cancel_epi e.inv, ← cancel_mono (e.hom⟦n⟧' ), Category.assoc, ← hg, comp_zero, zero_comp]

variable
  (hl : ∀ {S : Scheme.{u}} (f : S ⟶ Spec (.of k)) [LocallyOfFiniteType f] [CompactSpace S]
    {L : AdicComplex ℓ S} (J : Type u) [Finite J], L.IsStout →
      (((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L)⟦(Nat.card J : ℤ)⟧).IsStout)
  (hstout : ∀ {t w : I → ℕ} {m : ℕ} (ν : Fin m → (I ⊕ I) × ℕ), ∑ r, flagType ν r = Sum.elim t w →
    shiftSums AdicComplex.IsStout
      (flagComplex (Sum.map out out) (Sum.map inn inn) k ℓ (Sum.elim t w) ν))

include hl hstout

/-- If the inverse image of `M` is the exterior tensor product of `L_ν` and `L_ν'`, then `M` is a
direct sum of shifts of stout perverse sheaves. -/
theorem shiftSums_isStout_of_flagComplex (hν : ∑ r, flagType ν r = t)
    (hν' : ∑ r, flagType ν' r = w) {M : AdicComplex ℓ (flagScheme out inn k (t + w) ![t, w])}
    (hM : ((AdicComplex.pullback ℓ (quotMap out inn k t w)).obj
      (flagComplex out inn k ℓ t ν)).IsTensorProduct
        ((AdicComplex.pullback ℓ (subMap out inn k t w)).obj (flagComplex out inn k ℓ w ν'))
        ((AdicComplex.pullback ℓ (imageMap out inn k t w)).obj M)) :
    shiftSums AdicComplex.IsStout M :=
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  have h : ∑ r, flagType (Fin.append (Prod.map Sum.inl id ∘ ν) (Prod.map Sum.inr id ∘ ν')) r =
      Sum.elim t w := by
    rw [flagType_union, sum_unionType, hν, hν']
  shiftSums_isStout_of_isTensorProduct hl (isConstructible_flagComplex hℓ)
    (isConstructible_flagComplex hℓ) (isPullback_restrict out inn out inn k t w)
    (isTensorProduct_flagComplex_union hℓ hν hν') (hstout _ h)
    (fun c f _ => flagComplex_eq_zero_of_odd hℓ h ⟨-c, by ring⟩ f) hM

/-- **The laws of Lusztig's induction.** -/
theorem inductionLaws_of_isStout : InductionLaws out inn k ℓ where
  exists_isInduced {t w P P'} hP hP' := by
    have : NeZero (ℓ : k) := ⟨hℓ⟩
    obtain ⟨-, m, ν, hν, n, R, ⟨e⟩⟩ := lusztigSheaves_iff.1 hP
    obtain ⟨-, m', ν', hν', n', R', ⟨e'⟩⟩ := lusztigSheaves_iff.1 hP'
    obtain ⟨ρ, hρ, hρ'⟩ := exists_coarsening (out := out) (inn := inn) (k := k) hν hν'
    have hM := isTensorProduct_flagComplex hℓ hν hν' hρ hρ'
    obtain ⟨D, hD⟩ := exists_isInduced_of_biprod hl (isConstructible_flagComplex hℓ)
      (isConstructible_flagComplex hℓ) e e' hM
      (shiftSums_isStout_of_flagComplex hℓ hl hstout hν hν' hM)
    exact ⟨_, ((hD.shift_left (-n)).shift_right (-n')).of_iso (shiftShiftNeg _ _)
      (shiftShiftNeg _ _) (Iso.refl _)⟩
  nonempty_iso {t w A B D D'} hA hB h h' := by
    have : NeZero (ℓ : k) := ⟨hℓ⟩
    have hc (d : I → ℕ) : lusztigCategory out inn k ℓ d ≤ AdicComplex.IsConstructible :=
      have := noetherianSpace_of_locallyOfFiniteType (repSpace out inn k d ↘ Spec (.of k))
      shiftSums_le _ fun P hP => hP.1.isPerverse.isConstructible
    exact h.nonempty_iso (hc t _ hA) (hc w _ hB) h'
  flagComplex {m m'} ν ν' := by
    obtain ⟨ρ, hρ, hρ'⟩ := exists_coarsening (out := out) (inn := inn) (k := k) (m := m) (m' := m')
      (ν := flagType ν) (ν' := flagType ν') rfl rfl
    refine isInduced_flagComplex hℓ rfl rfl hρ hρ' ?_
    obtain ⟨m, P, s, hP, e⟩ := shiftSums_isStout_of_flagComplex hℓ hl hstout rfl rfl
      (isTensorProduct_flagComplex hℓ rfl rfl hρ hρ')
    exact (ObjectProperty.prop_shift_iff_of_isStableUnderShift _ _ _).1
      ⟨m, P, s, fun r => (hP r).isSimplePerverse, e⟩

end ComparisonTheorems.GeometricCanonicalBasis
