/-
The associativity isomorphism of stacked complexes of tangles, as data.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexAssoc

/-!
# The associator of stacking of complexes

`BarNatan.nonempty_stackComplex_assoc` says that the two bracketings of a threefold product of
complexes of tangles are isomorphic.  Maps between pieces of a tower of complexes are moved
through this isomorphism, so it is given here as data: on every choice of three summands it is
`BarNatan.stackAssoc`.

## Main definitions

* `FoamCat.stackComplexAssocIso`: the isomorphism.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c d : ℕ}

/-- The two bracketings of a threefold product of complexes of tangles, identified summand by
summand by the associativity of stacking of smoothings. -/
def stackComplexAssocIso (hc : StepsByOne sh)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (c + d))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Z : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) (hZ : boundedAbove Z) :
    stackComplex hc X (stackComplex hc Y Z hY hZ) hX (boundedAbove_stackComplex hc hY hZ) ≅
      stackComplex hc (stackComplex hc X Y hX hY) Z (boundedAbove_stackComplex hc hX hY) hZ := by
  classical
  refine HomologicalComplex.isoOfSummandCorrespondence
    (T := TripleSummand X Y Z) (O := fun r t => tripleObj t)
    (fun r z => ⟨(upperSummand z.1, upperSummand (lowerSummand z.1).2.1,
      lowerSummand (lowerSummand z.1).2.1), ?_⟩)
    (fun r z => ⟨(upperSummand (upperSummand z.1).2.1, lowerSummand (upperSummand z.1).2.1,
      lowerSummand z.1), ?_⟩)
    (fun r z w h => ?_) (fun r z w h => ?_)
    (fun r z => stackSummandIso z.1 ≪≫
      stackIso (Iso.refl _) (stackSummandIso (lowerSummand z.1).2.1))
    (fun r z => stackSummandIso z.1 ≪≫
      stackIso (stackSummandIso (upperSummand z.1).2.1) (Iso.refl _) ≪≫ (stackAssoc _ _ _).symm)
    (fun r t ht => ?_) (fun r t ht => ?_) tripleEntry (fun r s _ z w => ?_) (fun r s _ z w => ?_)
  · have e₁ := upperSummand_add_lowerSummand z
    have e₂ := upperSummand_add_lowerSummand (lowerSummand z.1).2
    change ((upperSummand z.1).1 : ℤ) + (upperSummand (lowerSummand z.1).2.1).1 +
      (lowerSummand (lowerSummand z.1).2.1).1 = r
    omega
  · have e₁ := upperSummand_add_lowerSummand z
    have e₂ := upperSummand_add_lowerSummand (upperSummand z.1).2
    change ((upperSummand (upperSummand z.1).2.1).1 : ℤ) +
      (lowerSummand (upperSummand z.1).2.1).1 + (lowerSummand z.1).1 = r
    omega
  · have e := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at e
    exact Subtype.ext (summands_ext e.1 (complexSummand_stack_ext e.2.1 e.2.2))
  · have e := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at e
    exact Subtype.ext (summands_ext (complexSummand_stack_ext e.1 e.2.1) e.2.2)
  · obtain ⟨⟨x, y, w⟩, rfl⟩ := t
    let v : AboveIndex (stackFamily Y Z) ((y.1 : ℤ) + w.1) := ⟨pairSummand y w, Fin.sum_univ_two _⟩
    by_cases h : IsZero ((stackComplex hc Y Z hY hZ).X ((y.1 : ℤ) + w.1))
    · exact (stackTop a ((X.X x.1).X x.2)).map_isZero
        ((Mat_.isZero_summand h v).of_iso (stackSummandIso v.1).symm)
    · exact (ht ⟨pairSummand x ⟨⟨_, h⟩, v⟩,
        (Fin.sum_univ_two _).trans (add_assoc _ _ _).symm⟩ rfl).elim
  · obtain ⟨⟨x, y, w⟩, rfl⟩ := t
    let v : AboveIndex (stackFamily X Y) ((x.1 : ℤ) + y.1) := ⟨pairSummand x y, Fin.sum_univ_two _⟩
    by_cases h : IsZero ((stackComplex hc X Y hX hY).X ((x.1 : ℤ) + y.1))
    · exact ((stackBot d ((Z.X w.1).X w.2)).map_isZero
        ((Mat_.isZero_summand h v).of_iso (stackSummandIso v.1).symm)).of_iso (stackAssoc _ _ _)
    · exact (ht ⟨pairSummand ⟨⟨_, h⟩, v⟩ w, Fin.sum_univ_two _⟩ rfl).elim
  · refine comp_trans_hom_eq (stackComplex_d_apply z w) ?_
    rw [stackEntry, tripleEntry]
    simp only [stackIso, Iso.refl_hom, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.zsmul_comp, Preadditive.comp_zsmul, stackMap_comp,
      Category.comp_id, Category.id_comp]
    congr 1
    · exact congrArg (stackMap _) (summandId_stackComplex _ _)
    · exact congrArg (fun u => _ • stackMap _ u)
        (stackComplex_d_apply (lowerSummand z.1).2 (lowerSummand w.1).2)
  · refine comp_trans_hom_eq (stackComplex_d_apply z w) (comp_trans_hom_eq
      (v := stackMap (stackEntry (upperSummand (upperSummand z.1).2.1)
          (upperSummand (upperSummand w.1).2.1) (lowerSummand (upperSummand z.1).2.1)
          (lowerSummand (upperSummand w.1).2.1)) (summandId Z (lowerSummand z.1) (lowerSummand w.1))
        + (((upperSummand z.1).1 : ℤ).negOnePow : ℤ) • stackMap
          (stackMap (summandId X (upperSummand (upperSummand z.1).2.1)
              (upperSummand (upperSummand w.1).2.1))
            (summandId Y (lowerSummand (upperSummand z.1).2.1)
              (lowerSummand (upperSummand w.1).2.1)))
          (summandD Z (lowerSummand z.1) (lowerSummand w.1))) ?_ ?_)
    · rw [stackEntry]
      simp only [stackIso, Iso.refl_hom, Preadditive.add_comp,
        Preadditive.comp_add, Preadditive.zsmul_comp, Preadditive.comp_zsmul, stackMap_comp,
        Category.comp_id, Category.id_comp]
      congr 1
      · exact congrArg (stackMap · _)
          (stackComplex_d_apply (upperSummand z.1).2 (upperSummand w.1).2)
      · exact congrArg (fun u => _ • stackMap u _) (summandId_stackComplex _ _)
    · have hs : (((upperSummand z.1).1 : ℤ).negOnePow : ℤ) =
          ((upperSummand (upperSummand z.1).2.1).1 : ℤ).negOnePow *
            ((lowerSummand (upperSummand z.1).2.1).1 : ℤ).negOnePow := by
        rw [← Units.val_mul, ← Int.negOnePow_add,
          upperSummand_add_lowerSummand (upperSummand z.1).2]
      rw [hs]
      exact stackAssoc_inv_naturality_signs _ _ _ _ _ _ _ _

end FoamCat

end
