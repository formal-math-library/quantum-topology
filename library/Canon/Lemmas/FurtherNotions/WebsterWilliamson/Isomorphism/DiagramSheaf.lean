import Canon.Lemmas.FurtherNotions.WebsterWilliamson.ClosedBraid
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.HalfTwist
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.OpenExtension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.WeightFiltration
import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingCells

/-!
# The sheaf of the closure of a braid word

The diagram of the closure of a braid word, with all labels equal to one, has the quotient stack of
the braid word. There its sheaf is a twisted extension of the constant sheaf from the open cells of
the letters.

## Main definitions

* `FurtherNotions.WebsterWilliamson.twistedExtension`: the twisted extensions of constant sheaves.
* `FurtherNotions.WebsterWilliamson.letterCell w k s`: the open cells of the letters.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_inverseImage_diagramSheaf_iso`,
  `FurtherNotions.WebsterWilliamson.nonempty_inverseImage_twistedExtension_iso`: the sheaf of the
  diagram.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack
open Supplements.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] {S T : QuotientStack k} {φ : Map S T}

/-- The inverse of an isomorphism takes the corresponding open substacks back. -/
theorem openPreimage_inverseMap (hφ : IsIsomorphism φ) (U : OpenPart T) :
    openPreimage (inverseMap hφ) (openPreimage φ U) = U :=
  Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦
    iff_of_eq (congrArg (· ∈ U.1 A) ((Equiv.ofBijective _ (hφ A).2).apply_symm_apply x)))

variable [Fintype k] [S.IsAlgebraic] [T.IsAlgebraic] {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The extension of the constant sheaf from two open substacks, with a half twist and a shift. -/
def twistedExtension (r : SquareRoot E k) (d : ℤ) {U U' : OpenPart S}
    (h : Adic.constructibleComplex S F E (Adic.openExtension F E U U')) :
    Adic.RationalComplex S F E :=
  (Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj ⟨_, h⟩)

variable [Fact φ.IsEquivalence] (hφ : φ.IsSmooth) {U U' : OpenPart T}

include hφ in
/-- The extension from the corresponding open substacks is constructible. -/
theorem constructibleComplex_openPreimage
    (h : Adic.constructibleComplex T F E (Adic.openExtension F E U U')) :
    Adic.constructibleComplex S F E
      (Adic.openExtension F E (openPreimage φ U) (openPreimage φ U')) := by
  have : (Adic.constructibleComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  obtain ⟨e⟩ := nonempty_openExtension_map_iso hφ F E U U'
  exact (Adic.constructibleComplex S F E).prop_of_iso e
    (constructibleComplex_inverseImage hφ ⟨_, h⟩)

/-- The inverse image of a twisted extension is that from the corresponding open substacks. -/
theorem nonempty_twistedExtension_map_iso (r : SquareRoot E k) (d : ℤ) {V V' : OpenPart S}
    (hV : openPreimage φ U = V) (hV' : openPreimage φ U' = V')
    (h : Adic.constructibleComplex T F E (Adic.openExtension F E U U'))
    (h' : Adic.constructibleComplex S F E (Adic.openExtension F E V V')) :
    Nonempty ((complexInverseImage F hφ E).obj (twistedExtension r d h) ≅
      twistedExtension r d h') := by
  subst hV hV'
  obtain ⟨e⟩ := nonempty_openExtension_map_iso hφ F E U U'
  exact ⟨(twistShiftMapIso hφ F r d).app _ ≪≫ (Adic.twistShift S F r d).mapIso
    ((ofLatticeInverseImageIso F hφ E).app _ ≪≫
      (Adic.ofLattice S F E).mapIso (ObjectProperty.isoMk _ e))⟩

end

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Type)

section

variable [CommRing k]

/-- The quotient stack of a braid word is that of the diagram of its closure. -/
theorem isIsomorphism_closedBraidMap : IsIsomorphism (closedBraidMap w k) := fun _ _ _ ↦
  ⟨bijective_closedBraidMap_onGroup w k, bijective_closedBraidMap_onPoints w k⟩

instance : Fact (closedBraidMap w k).IsEquivalence :=
  ⟨(isIsomorphism_closedBraidMap w k).isEquivalence⟩

/-- The open substack of the quotient stack of a braid word where the entries of the letters in the
set `s` are invertible. -/
def letterCell (s : Set (Fin w.length)) : OpenPart (braidStack w k) :=
  openPreimage (closedBraidMap w k) (crossingCells (closedBraid w 1) k s)

/-- The points of the open cells of the letters. -/
theorem mem_letterCell {s : Set (Fin w.length)} {A : Type} [CommRing A] [Algebra k A]
    {x : (braidStack w k).Points A} :
    x ∈ (letterCell w k s).1 A ↔ ∀ a ∈ s, IsUnit (braidStack.entry a x) :=
  mem_crossingCells_iff.trans <|
    forall₂_congr fun a _ ↦ iff_of_eq (congrArg IsUnit (minor_closedBraidMap w k a x))

end

variable {w k} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] (r : SquareRoot E k)
  (h : Adic.constructibleComplex _ F E (Adic.openExtension F E
    (letterCell w k {a | (w.get a).2}) (letterCell w k {a | ¬ (w.get a).2})))

include h

/-- The sheaf of the diagram of the closure of a braid word is a twisted extension. -/
theorem exists_diagramSheaf_eq : ∃ h' : Adic.constructibleComplex _ F E (Adic.openExtension F E
    (crossingCells (closedBraid w 1) k {a | (w.get a).2})
      (crossingCells (closedBraid w 1) k {a | ¬ (w.get a).2})),
    Adic.diagramSheaf F (closedBraid w 1) r = twistedExtension r w.length h' := by
  have hφ := isIsomorphism_inverseMap (isIsomorphism_closedBraidMap w k)
  have h' := constructibleComplex_openPreimage hφ.isEquivalence.isSmooth h
  rw [letterCell, letterCell, openPreimage_inverseMap, openPreimage_inverseMap] at h'
  have hd : ∑ᶠ _ : Fin w.length, 1 * 1 = w.length := by simp [finsum_eq_sum_of_fintype]
  exact ⟨h', (dif_pos h').trans (congrArg (fun d : ℕ ↦ twistedExtension r d h') hd)⟩

/-- On the quotient stack of a braid word, the sheaf of the diagram of its closure is a twisted
extension. -/
theorem nonempty_inverseImage_diagramSheaf_iso (hφ : (closedBraidMap w k).IsSmooth) :
    Nonempty ((complexInverseImage F hφ E).obj (Adic.diagramSheaf F (closedBraid w 1) r) ≅
      twistedExtension r w.length h) := by
  obtain ⟨h', e⟩ := exists_diagramSheaf_eq r h
  rw [e]
  exact nonempty_twistedExtension_map_iso _ r w.length rfl rfl h' h

/-- On the quotient stack of the diagram, a twisted extension is the sheaf of the diagram. -/
theorem nonempty_inverseImage_twistedExtension_iso
    (hφ : (inverseMap (isIsomorphism_closedBraidMap w k)).IsSmooth) :
    Nonempty ((complexInverseImage F hφ E).obj (twistedExtension r w.length h) ≅
      Adic.diagramSheaf F (closedBraid w 1) r) := by
  obtain ⟨h', e⟩ := exists_diagramSheaf_eq r h
  rw [e]
  exact nonempty_twistedExtension_map_iso hφ r w.length (openPreimage_inverseMap _ _)
    (openPreimage_inverseMap _ _) h h'

end FurtherNotions.WebsterWilliamson
