/-
The dimension of Serre's Lie algebra of a Cartan datum of finite type.
-/
import Canon.Goldman.VerlindeAsymptotic.Proofs.SerreSimple

/-!
# The dimension of Serre's algebra

The piece of degree zero is spanned by the linearly independent `h i`, and the other pieces that
are not zero are lines indexed by the roots.

## Main results

* `FurtherProofs.VerlindeVolume.finrank_toLieAlgebra`: the dimension is the rank plus twice the
  number of positive roots.
-/

open Canon.SerreAlgebra QuantumGroup Module

noncomputable section

namespace FurtherProofs.VerlindeVolume

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- Serre's algebra is finite-dimensional. -/
theorem finiteDimensional_toLieAlgebra (hC : C.IsFiniteType) :
    FiniteDimensional ℂ (Matrix.ToLieAlgebra ℂ C.cartan) := by
  have h : FiniteDimensional ℂ (C.toOther.lieAlgebra ℂ) :=
    finiteDimensional (k := ℂ) (C.isFiniteType_toOther hC)
  exact h

/-- The Killing form of Serre's algebra is nondegenerate. -/
theorem isKilling_toLieAlgebra (hC : C.IsFiniteType) :
    LieAlgebra.IsKilling ℂ (Matrix.ToLieAlgebra ℂ C.cartan) := by
  have h : LieAlgebra.IsKilling ℂ (C.toOther.lieAlgebra ℂ) :=
    isKilling (k := ℂ) (C.isFiniteType_toOther hC)
  exact h

/-- **The dimension of Serre's algebra.** -/
theorem finrank_toLieAlgebra (hC : C.IsFiniteType) :
    finrank ℂ (Matrix.ToLieAlgebra ℂ C.cartan) =
      Fintype.card I + 2 * C.positiveRoots.ncard := by
  classical
  have hD := C.isFiniteType_toOther hC
  have hfd := finiteDimensional (k := ℂ) hD
  let P : Finset (I →₀ ℤ) := hD.finite_positiveRoots.toFinset
  have hP : ∀ γ, γ ∈ P ↔ γ ∈ C.toOther.positiveRoots := fun γ => Set.Finite.mem_toFinset _
  have hpos : ∀ γ ∈ P, γ ≠ 0 ∧ 0 ≤ γ := fun γ hγ => by
    have h := C.mem_positiveRoots_iff_coe.1 ((hP γ).1 hγ)
    refine ⟨fun h0 => ?_, h.2⟩
    have := C.rootNorm_pos_of_mem_roots h.1
    simp [h0, CartanDatum.rootNorm_eq_sum] at this
  let S : Finset (I →₀ ℤ) := insert 0 (P ∪ P.image Neg.neg)
  have hint : DirectSum.IsInternal fun γ : S => piece C.toOther ℂ γ := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((iSupIndep_piece (k := ℂ) hD).comp Subtype.val_injective) (eq_top_iff.2 ?_)
    rw [← iSup_piece (D := C.toOther) (k := ℂ)]
    refine iSup_le fun γ => ?_
    by_cases hγ : γ ∈ S
    · exact le_iSup (fun γ : S => piece C.toOther ℂ (γ : I →₀ ℤ)) ⟨γ, hγ⟩
    · have hb : piece C.toOther ℂ γ = ⊥ := by
        by_contra hne
        refine hγ ?_
        by_cases h0 : γ = 0
        · exact Finset.mem_insert.2 (Or.inl h0)
        refine Finset.mem_insert_of_mem (Finset.mem_union.2 ?_)
        rcases (root_of_piece_ne_bot hD h0 hne).1 with h | h
        · exact Or.inl ((hP _).2 h)
        · exact Or.inr (Finset.mem_image.2 ⟨-γ, (hP _).2 h, neg_neg γ⟩)
      rw [hb]
      exact bot_le
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun γ : S => piece C.toOther ℂ γ) hint
  have hzero : finrank ℂ (piece C.toOther ℂ 0) = Fintype.card I := by
    have h : piece C.toOther ℂ 0 = Submodule.span ℂ (Set.range (genH ℂ (Matrix.of C.toOther.a))) :=
      le_antisymm piece_zero_le (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact genH_mem i))
    rw [h]
    exact finrank_span_eq_card (linearIndependent_genH hD)
  have hone : ∀ γ ∈ P ∪ P.image Neg.neg, finrank ℂ (piece C.toOther ℂ γ) = 1 := by
    intro γ hγ
    have hne : γ ≠ 0 ∧ piece C.toOther ℂ γ ≠ ⊥ := by
      rcases Finset.mem_union.1 hγ with h | h
      · exact ⟨(hpos _ h).1, piece_ne_bot_of_mem_positiveRoots ((hP _).1 h)⟩
      · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
          (piece_ne_bot_of_mem_positiveRoots (k := ℂ) ((hP _).1 hδ))
        refine ⟨neg_ne_zero.2 (hpos _ hδ).1, (Submodule.ne_bot_iff _).2
          ⟨chevalley C.toOther ℂ x, chevalley_mem hx, fun h0 => hx0 ?_⟩⟩
        rw [← chevalley_chevalley x, h0, map_zero]
    obtain ⟨x, hx⟩ := (root_of_piece_ne_bot hD hne.1 hne.2).2
    refine le_antisymm ?_
      (Nat.one_le_iff_ne_zero.2 fun h0 => hne.2 (Submodule.finrank_eq_zero.1 h0))
    exact (Submodule.finrank_mono hx).trans (by simpa using finrank_span_le_card (R := ℂ) {x})
  have hdisj : Disjoint P (P.image Neg.neg) := by
    refine Finset.disjoint_left.2 fun γ hγ hγ' => ?_
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hγ'
    exact (hpos δ hδ).1 (le_antisymm (neg_nonneg.1 (hpos _ hγ).2) (hpos δ hδ).2)
  have h0S : (0 : I →₀ ℤ) ∉ P ∪ P.image Neg.neg := by
    rw [Finset.mem_union, Finset.mem_image]
    rintro (h | ⟨δ, hδ, h⟩)
    · exact (hpos 0 h).1 rfl
    · exact (hpos δ hδ).1 (neg_eq_zero.1 h)
  have hcard : P.card = C.positiveRoots.ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _
      (Finsupp.equivFunOnFinite (M := ℤ) (α := I)).injective]
    congr 1
    ext β
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact C.mem_positiveRoots_iff_coe.1 ((hP γ).1 hγ)
    · intro hβ
      refine ⟨Finsupp.equivFunOnFinite.symm β, (hP _).2 (C.mem_positiveRoots_iff_coe.2 ?_), by simp⟩
      simpa using hβ
  change finrank ℂ (C.toOther.lieAlgebra ℂ) = _
  rw [← e.finrank_eq, Module.finrank_directSum,
    Finset.sum_coe_sort S fun γ => finrank ℂ (piece C.toOther ℂ γ), Finset.sum_insert h0S, hzero,
    Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective, hcard]
  ring

end FurtherProofs.VerlindeVolume

end
