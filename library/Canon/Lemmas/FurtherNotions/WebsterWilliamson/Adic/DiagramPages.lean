import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidPages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidPerverse
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.DiagramSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DiagramSmooth

/-!
# Pages of filtrations of the sheaf of the closure of a braid word

The sheaf of the closure of a braid word, with all labels equal to one, has exactly one finite
filtration whose graded pieces are pure, and perverse after a common shift. The second page of its
spectral sequence is the triply graded homology of the braid.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isFiltration_diagramSheaf`
* `FurtherNotions.WebsterWilliamson.nonempty_iso_of_isFiltration_diagramSheaf`
* `FurtherNotions.WebsterWilliamson.nonempty_page_equiv_of_isFiltration_diagramSheaf`
-/

open CategoryTheory Triangulated WebsterWilliamson WebsterWilliamson.SpectralObject

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {r : SquareRoot E k}

variable (w k F E) in
/-- The extension of the constant sheaf from the open cells of the letters is constructible. -/
theorem constructibleComplex_letterCell : Adic.constructibleComplex _ F E (Adic.openExtension F E
    (letterCell w k {a | (w.get a).2}) (letterCell w k {a | ¬ (w.get a).2})) :=
  (exists_openExtension_braidStack_iso (fun _ _ _ _ ↦ mem_letterCell w k)
    fun _ _ _ _ ↦ mem_letterCell w k).1

variable (w F r) in
/-- With half twists and a shift, this extension is perverse, and it corresponds to the complex of
Weil systems of a closed braid. -/
theorem isPerverse_letterCell :
    Nonempty ((toWeilRational _ F E).obj
      (twistedExtension r w.length (constructibleComplex_letterCell w k F E)) ≅
        Weil.braidSheaf w F r) ∧
    Adic.IsPerverse ((twistedExtension r w.length
      (constructibleComplex_letterCell w k F E))⟦(w.length * (n + 1) + n : ℤ)⟧) :=
  ⟨nonempty_toWeilRational_openExtension_iso r (fun _ _ _ _ ↦ mem_letterCell w k)
    (fun _ _ _ _ ↦ mem_letterCell w k) _, isPerverse_openExtension r
      (fun _ _ _ _ ↦ mem_letterCell w k) (fun _ _ _ _ ↦ mem_letterCell w k) _⟩

variable (w F r) in
/-- The sheaf of the closure of a braid word has a finite filtration whose graded pieces are pure,
and perverse after a common shift. -/
theorem exists_isFiltration_diagramSheaf :
    ∃ W, IsFiltration Adic.IsPerverse Adic.IsPure (Adic.diagramSheaf F (closedBraid w 1) r) W := by
  obtain ⟨e, hK⟩ := isPerverse_letterCell w F r
  obtain ⟨W, hW⟩ := exists_isFiltration e hK
  have hφ := isIsomorphism_inverseMap (isIsomorphism_closedBraidMap w k)
  obtain ⟨i⟩ := nonempty_inverseImage_twistedExtension_iso r
    (constructibleComplex_letterCell w k F E) hφ.isEquivalence.isSmooth
  exact ⟨_, isFiltration_inverseImage _
    (fun _ ↦ isPerverse_inverseImage_of_isIsomorphism _ hφ) i hW⟩

variable {W W' : SpectralObject (Adic.RationalComplex (diagramStack (closedBraid w 1) k) F E) EInt}
  (hW : IsFiltration Adic.IsPerverse Adic.IsPure (Adic.diagramSheaf F (closedBraid w 1) r) W)

include hW

/-- The sheaf of the closure of a braid word has only one such filtration. -/
theorem nonempty_iso_of_isFiltration_diagramSheaf
    (hW' : IsFiltration Adic.IsPerverse Adic.IsPure (Adic.diagramSheaf F (closedBraid w 1) r) W') :
    Nonempty (W ≅ W') := by
  obtain ⟨e, hK⟩ := isPerverse_letterCell w F r
  have hφ := isIsomorphism_closedBraidMap w k
  have hφ' : (closedBraidMap w k).IsSmooth := hφ.isEquivalence.isSmooth
  obtain ⟨i⟩ :=
    nonempty_inverseImage_diagramSheaf_iso r (constructibleComplex_letterCell w k F E) hφ'
  have h (L : Adic.RationalComplex _ F E) :=
    isPerverse_inverseImage_of_isIsomorphism hφ' hφ (K := L)
  exact (nonempty_iso_of_isFiltration_braid e hK (isFiltration_inverseImage _ h i hW)
    (isFiltration_inverseImage _ h i hW')).map
      ((complexInverseImage F hφ' E).mapTriangulatedSpectralObject EInt).preimageIso

/-- **The second page** of the spectral sequence of this filtration is the triply graded homology of
the braid. -/
theorem nonempty_page_equiv_of_isFiltration_diagramSheaf (j a l : ℤ) :
    Nonempty ((weightFunctor (Nat.card k) (j - a)).obj (((filtrationSpectralSequence W hW.2.1
      (Adic.hypercohomology _ F E 0)).1.page 2).X (-l, j)) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        Soergel.tripleHomology (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-a)
          (j + a - Multiplicative.toAdd
            (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) := by
  obtain ⟨e, hK⟩ := isPerverse_letterCell w F r
  have hφ := isIsomorphism_closedBraidMap w k
  have hφ' : (closedBraidMap w k).IsSmooth := hφ.isEquivalence.isSmooth
  obtain ⟨i⟩ :=
    nonempty_inverseImage_diagramSheaf_iso r (constructibleComplex_letterCell w k F E) hφ'
  obtain ⟨e₁⟩ := nonempty_page_iso (complexInverseImage F hφ' E) W
    (nonempty_hypercohomology_map_iso hφ' F E 0).some 2 (-l, j)
  obtain ⟨e₂⟩ := nonempty_page_equiv_of_isFiltration e hK
    (isFiltration_inverseImage _ (fun _ ↦ isPerverse_inverseImage_of_isIsomorphism _ hφ) i hW) j a l
  exact ⟨((weightFunctor (Nat.card k) (j - a)).mapIso e₁).toLinearEquiv.trans e₂⟩

end FurtherNotions.WebsterWilliamson
