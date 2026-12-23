/-
Jacobi diagrams of degree four on the circle modulo the one-term relation.
-/
import Canon.Lemmas.Jacobi.Universality.Triangular
import Canon.Lemmas.Jacobi.ChordDegreeSpan
import Canon.Lemmas.ChordDiagram.ReducedDegreeFour

/-!
# Jacobi diagrams of degree four modulo the one-term relation

The classes in `Ā_4` of the eighteen chord diagrams with four chords: the eleven diagrams with an
isolated chord have class zero, and the three diagrams with the Gauss codes `0 1 0 2 1 3 2 3`,
`0 1 0 2 3 1 2 3` and `0 1 2 0 3 1 2 3` form a basis when `2` is invertible.

## Main results

* `Jacobi.oneTermChordClass_fourDiagram_eq_zero`
* `Jacobi.oneTermChordClass_fourDiagram_relations`
* `Jacobi.linearIndependent_oneTermChordClass_four`
* `Jacobi.span_oneTermChordClass_four`
* `Jacobi.finrank_FIQuotient_four`: `dim Ā_4 = 3`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram ChordDiagram

variable (k : Type*) [CommRing k]

/-- A chord diagram with four chords one of which is isolated has class zero in `Ā_4`. -/
theorem oneTermChordClass_fourDiagram_eq_zero {i : Fin 18} (hi : i.val ≤ 10) :
    oneTermChordClass k 4 ⟨fourDiagram i, order_fourDiagram i⟩ = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span
    ⟨chordTangle (fourCode i) (count_eq_two_of_isCode (isCode_fourCode i)), ?_, ?_, ?_⟩)
  · fin_cases i <;> rfl
  · fin_cases i <;> first
      | exact absurd hi (by decide)
      | exact ⟨(0 : Fin 8), (1 : Fin 8), ([2, 3, 4, 5, 6, 7] : List (Fin 8)), by decide,
          List.IsRotated.refl _⟩
  · change ofChordSpace k (ChordDiagram.Space.of k (fourDiagram i)) = _
    rw [ofChordSpace_of, fourDiagram, ofChordDiagram_eq_of_chordTangle]

/-- The other diagrams with four chords outside the basis, in terms of the basis. -/
theorem oneTermChordClass_fourDiagram_relations :
    let c := fun i => oneTermChordClass k 4 ⟨fourDiagram i, order_fourDiagram i⟩
    c 11 = (2 : ℤ) • c 12 - c 13 ∧ c 14 = -c 12 + c 13 ∧ c 16 = c 12 - c 13 + c 15 ∧
      c 17 = c 13 + c 15 := by
  intro c
  have h1 : c 1 = 0 := oneTermChordClass_fourDiagram_eq_zero k (by decide)
  have h3 : c 3 = 0 := oneTermChordClass_fourDiagram_eq_zero k (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ClosedSpace.FIQuotient.mk k 4 _ = _ • ClosedSpace.FIQuotient.mk k 4 _ -
      ClosedSpace.FIQuotient.mk k 4 _
    rw [← map_zsmul, ← map_sub]
    refine congrArg _ (Subtype.ext ?_)
    show ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 11)) =
      (2 : ℤ) • ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 12)) -
        ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 13))
    rw [ChordDiagram.Space.of_fourDiagram_eleven, map_sub, map_zsmul]
  · rw [← zero_sub, ← h3]
    show ClosedSpace.FIQuotient.mk k 4 _ = ClosedSpace.FIQuotient.mk k 4 _ -
      ClosedSpace.FIQuotient.mk k 4 _ + ClosedSpace.FIQuotient.mk k 4 _
    rw [← map_sub, ← map_add]
    refine congrArg _ (Subtype.ext ?_)
    show ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 14)) =
      ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 3)) -
        ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 12)) +
          ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 13))
    rw [ChordDiagram.Space.of_fourDiagram_fourteen, map_add, map_sub]
  · show ClosedSpace.FIQuotient.mk k 4 _ = ClosedSpace.FIQuotient.mk k 4 _ -
      ClosedSpace.FIQuotient.mk k 4 _ + ClosedSpace.FIQuotient.mk k 4 _
    rw [← map_sub, ← map_add]
    refine congrArg _ (Subtype.ext ?_)
    show ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 16)) =
      ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 12)) -
        ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 13)) +
          ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 15))
    rw [ChordDiagram.Space.of_fourDiagram_sixteen, map_add, map_sub]
  · have h : c 17 = c 1 - (2 : ℤ) • c 3 + c 13 + c 15 := by
      show ClosedSpace.FIQuotient.mk k 4 _ = ClosedSpace.FIQuotient.mk k 4 _ -
        (2 : ℤ) • ClosedSpace.FIQuotient.mk k 4 _ + ClosedSpace.FIQuotient.mk k 4 _ +
          ClosedSpace.FIQuotient.mk k 4 _
      rw [← map_zsmul, ← map_sub, ← map_add, ← map_add]
      refine congrArg _ (Subtype.ext ?_)
      show ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 17)) =
        ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 1)) -
          (2 : ℤ) • ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 3)) +
            ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 13)) +
              ofChordSpace k (ChordDiagram.Space.of k (fourDiagram 15))
      rw [ChordDiagram.Space.of_fourDiagram_seventeen, map_add, map_add, map_sub, map_zsmul]
    rw [h, h1, h3, smul_zero, sub_zero, zero_add]

/-- The three classes of the basis span `Ā_4`, over any commutative ring. -/
theorem span_oneTermChordClass_four :
    Submodule.span k (Set.range fun j : Fin 3 =>
      oneTermChordClass k 4 ⟨fourDiagram (reducedFourBasisIndex j), order_fourDiagram _⟩) = ⊤ := by
  set S := Submodule.span k (Set.range fun j : Fin 3 =>
    oneTermChordClass k 4 ⟨fourDiagram (reducedFourBasisIndex j), order_fourDiagram _⟩)
  set c := fun i => oneTermChordClass k 4 ⟨fourDiagram i, order_fourDiagram i⟩
  have hB : ∀ j : Fin 3, c (reducedFourBasisIndex j) ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
  have h12 : c 12 ∈ S := hB 0
  have h13 : c 13 ∈ S := hB 1
  have h15 : c 15 ∈ S := hB 2
  obtain ⟨h11, h14, h16, h17⟩ := oneTermChordClass_fourDiagram_relations k
  have hc : ∀ i, c i ∈ S := by
    intro i
    by_cases hi : i.val ≤ 10
    · rw [show c i = 0 from oneTermChordClass_fourDiagram_eq_zero k hi]
      exact zero_mem _
    · rcases (show i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show c 11 = (2 : ℤ) • c 12 - c 13 from h11]
        exact sub_mem (zsmul_mem h12 _) h13
      · exact h12
      · exact h13
      · rw [show c 14 = -c 12 + c 13 from h14]
        exact add_mem (neg_mem h12) h13
      · exact h15
      · rw [show c 16 = c 12 - c 13 + c 15 from h16]
        exact add_mem (sub_mem h12 h13) h15
      · rw [show c 17 = c 13 + c 15 from h17]
        exact add_mem h13 h15
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨f, hf⟩ := exists_finsupp_ofChordDiagram_eq k hy
  have he : (⟨y, hy⟩ : degreePart k (fun _ : Unit => SiteKind.circle) 4) =
      f.sum fun D r => r • ⟨ofChordSpace k (ChordDiagram.Space.of k D.1),
        ofChordSpace_mem_degreePart k 4 _ (by
          have h := ChordDiagram.Space.of_mem_degree k D.1
          rwa [D.2] at h)⟩ := by
    refine Subtype.ext ?_
    simp only [Finsupp.sum, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ofChordSpace_of]
    exact hf.symm
  change ClosedSpace.FIQuotient.mk k 4 ⟨y, hy⟩ ∈ S
  rw [he, map_finsuppSum]
  refine Submodule.sum_mem _ fun D _ => ?_
  show ClosedSpace.FIQuotient.mk k 4 (_ • _) ∈ S
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨D, hD⟩ := D
  obtain ⟨i, rfl⟩ := (OnCircles.order_eq_four_iff D).1 hD
  exact hc i

variable [Invertible (2 : k)]

/-- The three classes of the basis are linearly independent in `Ā_4`. -/
theorem linearIndependent_oneTermChordClass_four :
    LinearIndependent k fun j : Fin 3 =>
      oneTermChordClass k 4 ⟨fourDiagram (reducedFourBasisIndex j), order_fourDiagram _⟩ := by
  set e := LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)
  set ψ := ((ChordDiagram.Space.toReduced k 1).comp e.symm.toLinearMap).domRestrict
    (degreePart k (fun _ : Unit => SiteKind.circle) 4)
  have hker : ClosedSpace.isolatedChordSpan k 4 ≤ LinearMap.ker ψ := by
    refine Submodule.span_le.2 ?_
    rintro a ⟨D, -, hD, ha⟩
    exact toReduced_eq_zero_of_hasIsolatedChord k hD ((e.apply_symm_apply _).trans ha)
  set Φ : ClosedSpace.FIQuotient k 4 →ₗ[k] ChordDiagram.ReducedSpace k 1 :=
    Submodule.liftQ _ ψ hker
  refine LinearIndependent.of_comp Φ ?_
  have h : (Φ ∘ fun j : Fin 3 =>
      oneTermChordClass k 4 ⟨fourDiagram (reducedFourBasisIndex j), order_fourDiagram _⟩) =
      fun j => ChordDiagram.ReducedSpace.of k (fourDiagram (reducedFourBasisIndex j)) := ?_
  · rw [h]
    exact ChordDiagram.ReducedSpace.linearIndependent_fourDiagram k
  funext j
  show ChordDiagram.Space.toReduced k 1
      (e.symm (e (ChordDiagram.Space.of k (fourDiagram (reducedFourBasisIndex j))))) = _
  rw [e.symm_apply_apply, ChordDiagram.Space.toReduced_of]

/-- `dim Ā_4 = 3`. -/
theorem finrank_FIQuotient_four [Nontrivial k] :
    Module.finrank k (ClosedSpace.FIQuotient k 4) = 3 := by
  rw [← finrank_top k (ClosedSpace.FIQuotient k 4), ← span_oneTermChordClass_four k,
    finrank_span_eq_card (linearIndependent_oneTermChordClass_four k), Fintype.card_fin]

end Jacobi

end
