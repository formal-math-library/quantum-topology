import Canon.Lemmas.GeometricCanonicalBasis.CellDimension
import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.FrameDimension
import Canon.Lemmas.GeometricCanonicalBasis.WordMap
import Canon.Lemmas.GeometricCanonicalBasis.WordPaving

/-!
# Morphisms between the complexes of complete flags

The spaces of morphisms between the complexes `L_w` of complete flags, and between the corresponding
complexes on the scheme of the representations with a subrepresentation, have the dimensions given
by the cells of pairs of flags.

## Main results

* `finrank_hom_flagComplex`: the complexes `L_w`.
* `finrank_hom_wordComplex`: the complexes on the scheme of representations with a
  subrepresentation.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I : Type u} {m m' n s : ℕ} {w w' : Fin n → I} {N d t : I → ℕ}

/-- The type of the flags that belong to a word consists of lines from the start on. -/
theorem isWordType_flagType (w : Fin n → I) : IsWordType 0 w (flagType fun r => (w r, 1)) where
  length_eq := (zero_add n).symm
  apply_self r q h := by
    obtain rfl : r = q := Fin.ext (by omega)
    simp [flagType]
  apply_of_ne r q i h hi := by
    obtain rfl : r = q := Fin.ext (by omega)
    simp [flagType, hi]

/-- After its first proper step the type of these flags consists of lines. -/
theorem isWordType_wordType (t : I → ℕ) (w : Fin n → I) : IsWordType 1 w (wordType t w) where
  length_eq := add_comm _ _
  apply_self r q h := by
    obtain rfl : r = q.succ := Fin.ext (by rw [h, Fin.val_succ, add_comm])
    simp [wordType, flagType]
  apply_of_ne r q i h hi := by
    obtain rfl : r = q.succ := Fin.ext (by rw [h, Fin.val_succ, add_comm])
    simp [wordType, flagType, hi]

variable {Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u}
  [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) (hloop : ∀ h, out h ≠ inn h)

include hℓ hloop

open Classical in
/-- The dimensions of the spaces of morphisms between direct images of constant sheaves of schemes
of flags with a common step whose blocks from there on are lines. -/
theorem finrank_hom_of_isWordType {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {Y : Scheme.{u}}
    {q : flagScheme out inn k N ν ⟶ Y} {q' : flagScheme out inn k N ν' ⟶ Y}
    (hN : ∀ i, ∑ r, ν r i = N i) (hN' : ∀ i, ∑ r, ν' r i = N i) (hs : s ≤ 1)
    (hν : IsWordType s w ν) (hν' : IsWordType s w' ν') (hm : s < m + 1) (hm' : s < m' + 1)
    (hq : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k N ν)
      (f' : T ⟶ flagScheme out inn k N ν'), f ≫ q = f' ≫ q' ↔
        f ≫ flagMap out inn k N ν = f' ≫ flagMap out inn k N ν' ∧
          ∀ i t, (flagPoint f i).sub t ⟨s, hm⟩ = (flagPoint f' i).sub t ⟨s, hm'⟩)
    (hgood : IsGood ℓ k q) (y : Y ⟶ Spec (.of k)) [LocallyOfFiniteType y] [QuasiCompact y]
    [LocallyOfFiniteType q'] [QuasiCompact q'] {A B : AdicComplex ℓ Y}
    (eA : A ≅ ((AdicComplex.pushforward ℓ q).obj (AdicComplex.constant ℓ _))⟦(Nat.card
      (ChartIndex out inn ν) : ℤ)⟧)
    (eB : B ≅ ((AdicComplex.pushforward ℓ q').obj (AdicComplex.constant ℓ _))⟦(Nat.card
      (ChartIndex out inn ν') : ℤ)⟧) (a : ℤ) :
    Module.Finite (PadicAlgCl ℓ) (A ⟶ B⟦a⟧) ∧ Module.finrank (PadicAlgCl ℓ) (A ⟶ B⟦a⟧) =
      Nat.card (flagCells (graphCartanDatum out inn hloop).pairing N w w' a) := by
  have := Fintype.ofFinite I
  obtain ⟨ι, E, ψ, hψ, hE, hcount⟩ := exists_wordPaving hloop hN hN' hs hν hν'
    (IsPullback.of_hasPullback q q') hq
  obtain ⟨h₁, h₂⟩ := finrank_hom_pushforward_constant hℓ (IsPullback.of_hasPullback q q') hgood y
    hψ (D := fun _ => ChartIndex out inn ν') (fun i => by
      obtain ⟨h, φ, g, hφ, hg, hg'⟩ := hE i
      exact ⟨h, inferInstance, φ, g, hφ, hg, hg'⟩)
    (Nat.card (ChartIndex out inn ν') + a - Nat.card (ChartIndex out inn ν))
  let e := (homShiftEquiv (PadicAlgCl ℓ) _ _ (sub_add_cancel _ _)).trans
    (Linear.homCongr (PadicAlgCl ℓ) eA.symm ((shiftFunctor _ a).mapIso eB.symm))
  refine ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans (h₂.trans ((Nat.card_congr
    (Equiv.subtypeEquivRight fun i => ?_)).trans (hcount a)))⟩
  omega

variable (hw : ∑ r, flagType (fun r => (w r, 1)) r = d)
  (hw' : ∑ r, flagType (fun r => (w' r, 1)) r = d)

include hw hw'

open Classical in
/-- **The dimensions of the spaces of morphisms between the complexes `L_w`** of complete flags. -/
theorem finrank_hom_flagComplex (a : ℤ) :
    Module.Finite (PadicAlgCl ℓ) (flagComplex out inn k ℓ d (fun r => (w r, 1)) ⟶
        (flagComplex out inn k ℓ d fun r => (w' r, 1))⟦a⟧) ∧
      Module.finrank (PadicAlgCl ℓ) (flagComplex out inn k ℓ d (fun r => (w r, 1)) ⟶
        (flagComplex out inn k ℓ d fun r => (w' r, 1))⟦a⟧) =
        Nat.card (flagCells (graphCartanDatum out inn hloop).pairing d w w' a) := by
  obtain ⟨eA⟩ := nonempty_iso_flagComplex out inn k ℓ d _ hw rfl
  obtain ⟨eB⟩ := nonempty_iso_flagComplex out inn k ℓ d _ hw' rfl
  have := isProper_flagMap out inn k d (flagType fun r => (w' r, 1))
  refine finrank_hom_of_isWordType hℓ hloop (fun i => by rw [← hw, Finset.sum_apply])
    (fun i => by rw [← hw', Finset.sum_apply]) zero_le_one (isWordType_flagType w)
    (isWordType_flagType w') n.succ_pos n.succ_pos (fun T f f' => ⟨fun h => ⟨h, fun i x => ?_⟩,
      And.left⟩) (isGood_flagMap hℓ _) (repSpace out inn k d ↘ Spec (.of k)) eA eB a
  exact ((flagPoint f i).sub_zero x).trans ((flagPoint f' i).sub_zero x).symm

open Classical in
/-- The dimensions of the spaces of morphisms between the complexes of complete flags of a
subrepresentation. -/
theorem finrank_hom_wordComplex (hN : t + d = N)
    {q : flagScheme out inn k N (wordType t w) ⟶ flagScheme out inn k N ![t, d]}
    {q' : flagScheme out inn k N (wordType t w') ⟶ flagScheme out inn k N ![t, d]}
    (hq : IsWordMap q) (hq' : IsWordMap q') (a : ℤ) :
    Module.Finite (PadicAlgCl ℓ) (wordComplex ℓ q ⟶ (wordComplex ℓ q')⟦a⟧) ∧
      Module.finrank (PadicAlgCl ℓ) (wordComplex ℓ q ⟶ (wordComplex ℓ q')⟦a⟧) =
        Nat.card (flagCells (graphCartanDatum out inn hloop).pairing N w w' a) := by
  have := isProper_flagMap out inn k N ![t, d]
  have hgood' {w : Fin n → I} {q : flagScheme out inn k N (wordType t w) ⟶
      flagScheme out inn k N ![t, d]} (hq : IsWordMap q) : IsGood ℓ k q :=
    .of_comp q (flagMap out inn k N ![t, d]) (hq.comp_flagMap ▸ isGood_flagMap hℓ _)
  have hsum {w : Fin n → I} (hw : ∑ r, flagType (fun r => (w r, 1)) r = d) (i : I) :
      ∑ r, wordType t w r i = N i := by
    rw [← hN, ← hw, Pi.add_apply, Finset.sum_apply, Fin.sum_univ_succ]
    simp [wordType]
  have := (hgood' hq').isProper
  refine finrank_hom_of_isWordType hℓ hloop (hsum hw) (hsum hw') le_rfl (isWordType_wordType t w)
    (isWordType_wordType t w') (by omega) (by omega) (fun T f f' => ⟨fun h => ⟨?_, fun i x => ?_⟩,
      fun h => hom_flagScheme_ext ?_ fun i => BundleFlag.ext_two_step fun x => ?_⟩) (hgood' hq)
    (flagMap out inn k N ![t, d] ≫ repSpace out inn k N ↘ Spec (.of k))
    (Iso.refl _) (Iso.refl _) a
  · rw [← hq.comp_flagMap, ← hq'.comp_flagMap, reassoc_of% h]
  · exact (hq.sub_one f i x).symm.trans ((h ▸ rfl : _ = _).trans (hq'.sub_one f' i x))
  · rw [Category.assoc, Category.assoc, hq.comp_flagMap, hq'.comp_flagMap, h.1]
  · rw [hq.sub_one, hq'.sub_one]
    exact h.2 i x

end ComparisonTheorems.GeometricCanonicalBasis
