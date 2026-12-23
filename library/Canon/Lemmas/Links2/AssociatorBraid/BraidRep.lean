/-
The representation of a Drinfeld associator, read in the algebra of all chord diagrams on strands.
-/
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Canon.Published2.AssociatorBraid.Representation
import Canon.Published2.HorizontalChords

/-!
# The representation of a Drinfeld associator in the algebra of all chord diagrams

The horizontal chord diagrams on `n` strands are chord diagrams on `n` strands.  Under this map the
braid group representation of a Drinfeld associator `Φ(A, B)` becomes the representation of the
associator `Φ(t₀₁, t₁₂)` of chord diagrams on three strands.

## Main results

* `Published2.AssociatorBraid.toCompletedChordAlgebra_representation`
-/

namespace Published2.AssociatorBraid

open ChordDiagram ChordDiagram.HorizontalAlgebra StrandChord Braid.BraidGroup

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The image of a chord. -/
theorem toChordAlgebra_chord {i j : Fin n} (h : i ≠ j) :
    HorizontalChords.toChordAlgebra k n (chord k i j h) =
      ChordAlgebra.of k (Fin n) (Diagram.chord i j) :=
  liftFamily_chord _ _ _ _ i j h

/-- The image of the sum of the chords between two disjoint sets of strands. -/
theorem toChordAlgebra_chordSum {A B : Finset (Fin n)} (h : Disjoint A B) :
    HorizontalChords.toChordAlgebra k n (chordSum k A B) =
      ∑ a ∈ A, ∑ b ∈ B, ChordAlgebra.of k (Fin n) (Diagram.chord a b) := by
  rw [coe_chordSum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [coe_pairChord (Finset.disjoint_iff_ne.mp h a ha b hb)]
  exact toChordAlgebra_chord _

/-- A permutation of the strands, in both algebras. -/
theorem toCompletedChordAlgebra_relabel (π : Equiv.Perm (Fin n))
    (x : GradedCompletion (gradedPart k n)) :
    HorizontalChords.toCompletedChordAlgebra k n (relabel k π x) =
      CompletedChordAlgebra.pull k (fun a => some (π.symm a))
        (HorizontalChords.toCompletedChordAlgebra k n x) := by
  have h : (HorizontalChords.toChordAlgebra k n).comp (permute k π) =
      (ChordAlgebra.pull k fun a => some (π.symm a)).comp
        (HorizontalChords.toChordAlgebra k n) := by
    refine algHom_ext fun c => ?_
    obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
    change HorizontalChords.toChordAlgebra k n (permute k π (chord k i j hij)) =
      ChordAlgebra.pull k _ (HorizontalChords.toChordAlgebra k n (chord k i j hij))
    rw [permute_chord, toChordAlgebra_chord, toChordAlgebra_chord]
    exact (ChordAlgebra.pull_symm_of_chord k π hij).symm
  refine GradedCompletion.ext fun d => ?_
  rw [CompletedChordAlgebra.component_pull, HorizontalChords.toCompletedChordAlgebra,
    GradedCompletion.component_map, GradedCompletion.component_map, relabel,
    GradedCompletion.component_map]
  exact AlgHom.congr_fun h _

variable [Algebra ℚ k] {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- The image of the value of an associator at the chords between three sets of strands, those over
the strands `0`, `1` and `2` of a cabling map. -/
theorem toCompletedChordAlgebra_value (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ)
    {A B C : Finset (Fin n)} (f : Fin n → Option (Fin 3))
    (hA : Finset.univ.filter (fun a => f a = some 0) = A)
    (hB : Finset.univ.filter (fun a => f a = some 1) = B)
    (hC : Finset.univ.filter (fun a => f a = some 2) = C) :
    HorizontalChords.toCompletedChordAlgebra k n (value hΦ (chordSum k A B) (chordSum k B C)).val =
      CompletedChordAlgebra.pull k f (CompletedChordAlgebra.evalChords k 1 Φ) := by
  have hd : ∀ {i j : Fin 3}, i ≠ j → Disjoint (Finset.univ.filter fun a => f a = some i)
      (Finset.univ.filter fun a => f a = some j) := fun hij =>
    Finset.disjoint_filter.mpr fun a _ h1 h2 => hij (Option.some_injective _ (h1.symm.trans h2))
  refine Subtype.ext ((Associator.map_eval (HorizontalChords.toChordAlgebra k n) Φ _ _).trans
    (coe_pull_evalChords f ?_ ?_).symm)
  · rw [pull_chord_of_filter f (by decide) hA hB,
      toChordAlgebra_chordSum (hA ▸ hB ▸ hd (by decide))]
  · rw [pull_chord_of_filter f (by decide) hB hC,
      toChordAlgebra_chordSum (hB ▸ hC ▸ hd (by decide))]

/-- The image of the exponential of half a chord. -/
theorem toCompletedChordAlgebra_expHalf {a b : Fin n} (h : a ≠ b) :
    HorizontalChords.toCompletedChordAlgebra k n (expHalf (chordSum k {a} {b})).val =
      (CompletedChordAlgebra.rMatrix k a b).val := by
  rw [chordSum_singleton h]
  refine (GradedCompletion.map_exp _ _ _).trans (congrArg GradedCompletion.exp ?_)
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, CompletedChordAlgebra.component_halfChord, map_smul,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · rw [map_smul, toChordAlgebra_chord]
  · rw [smul_zero, map_zero]

/-- **The representation in the algebra of all chord diagrams.**  The series of a braid for the
Drinfeld associator `Φ(A, B)`, read in the algebra of all chord diagrams on `n` strands, is the
series of the braid for the associator `Φ(t₀₁, t₁₂)` of chord diagrams on three strands. -/
theorem toCompletedChordAlgebra_representation (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ)
    (β : Braid.BraidGroup n) :
    HorizontalChords.toCompletedChordAlgebra k n (representation hΦ n β).left.val =
      (braidRep (isAssociator_evalChords hΦ) n β).left.val := by
  obtain ⟨T, hT⟩ : ∃ T : (GradedCompletion (gradedPart k n))ˣ →* (CompletedChordAlgebra k (Fin n))ˣ,
      ∀ x, (T x).val = HorizontalChords.toCompletedChordAlgebra k n x.val :=
    ⟨Units.map (HorizontalChords.toCompletedChordAlgebra k n).toRingHom.toMonoidHom, fun _ => rfl⟩
  have hc : ∀ π : Equiv.Perm (Fin n), T.comp (relabelUnits k n π).toMonoidHom =
      (permAut k (Fin n) (MonoidHom.id _ π)).toMonoidHom.comp T := fun π =>
    MonoidHom.ext fun x => Units.ext <| (hT _).trans <|
      (toCompletedChordAlgebra_relabel π x.val).trans (congrArg _ (hT x).symm)
  have key : (SemidirectProduct.map T (MonoidHom.id _) hc).comp (representation hΦ n) =
      braidRep (isAssociator_evalChords hΦ) n := by
    refine hom_ext fun i => ?_
    have h0 : i.val < n := by omega
    have h1 : i.val + 1 < n := by omega
    have hv : T (value hΦ (chordSum k (Finset.Iio ⟨i.val, h0⟩) {⟨i.val, h0⟩})
        (chordSum k {⟨i.val, h0⟩} {⟨i.val + 1, h1⟩})) =
          pullU k (BraidRep.cab n i.val) (isAssociator_evalChords hΦ).unit := by
      refine Units.ext ((hT _).trans (toCompletedChordAlgebra_value hΦ _ ?_ ?_ ?_)) <;> ext c
      · rw [Finset.mem_filter_univ, Finset.mem_Iio, Fin.lt_def, BraidRep.cab]
        split_ifs <;> simp_all
      · rw [Finset.mem_filter_univ, Finset.mem_singleton, Fin.ext_iff, BraidRep.cab]
        split_ifs <;> simp_all
        omega
      · rw [Finset.mem_filter_univ, Finset.mem_singleton, Fin.ext_iff, BraidRep.cab]
        split_ifs <;> simp_all
        omega
    have he : T (expHalf (chordSum k {⟨i.val, h0⟩} {⟨i.val + 1, h1⟩})) =
        pullU k (BraidRep.pair n i.val) (CompletedChordAlgebra.rMatrix k (0 : Fin 2) 1) := by
      rw [pullU_rMatrix_of_filter k _ (by decide) (a := ⟨i.val, h0⟩) (b := ⟨i.val + 1, h1⟩)]
      · exact Units.ext ((hT _).trans (toCompletedChordAlgebra_expHalf (by simp)))
      all_goals
        ext c
        rw [Finset.mem_filter_univ, Finset.mem_singleton, Fin.ext_iff, BraidRep.pair]
        split_ifs <;> simp_all
    rw [MonoidHom.comp_apply, representation, lift_σ, crossing_eq hΦ i h0 h1, map_mul, map_mul,
      map_mul, map_inv, SemidirectProduct.map_inl, SemidirectProduct.map_inl,
      SemidirectProduct.map_inr, hv, he, braidRep, braidRepOfPair_σ]
    rfl
  exact (hT _).symm.trans (congrArg (fun x => x.left.val) (DFunLike.congr_fun key β))

end Published2.AssociatorBraid
