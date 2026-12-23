import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Diagram
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LevelClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ExtendedWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ColouredDegrees

/-!
# The hypercohomology of the pieces of a coloured diagram

Let the cohomology of the pieces of the weight filtration of the sheaf of a coloured diagram be that
of the closed webs. Then the hypercohomology of the complex of the pieces has the coloured triply
graded homology as its homology.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_homology_equiv_colouredHomology`
* `FurtherNotions.WebsterWilliamson.colourTwist_levelLabels`: the twist for a closed braid.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Charts Soergel Soergel.Singular
open _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section ClosedBraid

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  (i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ)

/-- The colours at the end of a closed braid are those at its beginning. -/
theorem endColours_levelLabels : endColours w (levelLabels i 0) = levelLabels i 0 := by
  have h := endColours_take i (Fin.last _)
  rwa [Fin.val_last, List.take_length, levelLabels_last] at h

/-- The twist of the sheaf of the diagram of a closed braid. -/
theorem colourTwist_levelLabels : colourTwist (levelLabels i 0) w = letterTwist i :=
  Finset.sum_congr rfl fun t _ ↦ by
    have h : endColours (w.take t) (levelLabels i 0) = levelLabels i t.castSucc :=
      endColours_take i t.castSucc
    rw [h]
    rfl

end ClosedBraid

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{w} k F ℓ} {hN : ClosedBaseChange (∑ r, μ r) k F ℓ}
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k)
  (hf : IsLetterFamily (letterSign w) (fun I t ↦ ((I t : ℕ) : ℤ)) (wordArrow (IntegerRing E) c hN))

include r

/-- The homology of the parts of one weight of the hypercohomology of the pieces is that of the
cohomology of the closed webs. -/
theorem IsLevelClasses.nonempty_homology_equiv {b j : ℤ} {ε : ℕ} {hε : ε ≤ 1}
    {φ : ∀ I : Levels μ w, ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj (regularSheaf _ F ℓ))
      (DerivedCategory.Plus.ι.obj (adicPiece k F ℓ I)) j →ₗ[ℤ_[ℓ]]
        (c.flagTheory b hε).H ((LevelWebs.closed.web I).stack k)}
    {u : Fin w.length → ℕ → ℤ_[ℓ]ˣ} (h : IsLevelClasses c hN hε φ u) {v a p : ℤ}
    (hp : p + colourTwist μ w = j + a - ε) (l : ℤ) :
    Nonempty ((((derivedPushforward _ F (IntegerRing E) j ⋙
      partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) v).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (totalComplex hf.letterSum_eq_zero
          hf.sum_letterSum_comp)).homology l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (LevelWebs.closed : LevelWebs μ w).homology
        (c.weightPivotImage b (AlgebraicClosure ℚ_[ℓ]) hε v)
          (c.weightGrading b hε (AlgebraicClosure ℚ_[ℓ]) v a) p l) := by
  obtain ⟨θ⟩ := nonempty_scalarExtension_partOfWeight_iso ((colouredWeb μ w).stack k) F r j v
  obtain ⟨ψ, hψ, hr, hψ'⟩ := h.exists_weightMap (AlgebraicClosure ℚ_[ℓ]) v a
  refine nonempty_homology_equiv_levelHomology (derivedPushforward _ F (IntegerRing E) j ⋙
    partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) v) hf
      (fun I ↦ ψ I ∘ₗ (θ.app (adicPiece k F ℓ I)).toLinearEquiv.toLinearMap)
        (fun I ↦ (hψ I).comp (LinearEquiv.injective _)) (fun I ↦ ?_) (fun t I J x ↦ ?_) l
  · refine (LinearEquiv.range_comp _ _).trans ((hr I).trans (congrArg _ ?_))
    have h₁ : ∑ t, (I t : ℤ) * (I t - letterSign w t) = I.shift + colourTwist μ w := by
      rw [I.shift_add_colourTwist]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [letterSign]
      split_ifs <;> simp <;> ring
    omega
  · refine (congrArg (ψ J) congr($(θ.hom.naturality (adicArrow c hN t I J)) x)).trans ?_
    exact hψ' t I J _

/-- **The hypercohomology of the pieces** of a coloured diagram gives its coloured triply graded
homology, if their cohomology is that of the closed webs. -/
theorem nonempty_homology_equiv_colouredHomology (h : endColours w μ = μ)
    (H : ∀ (j b : ℤ) (ε : ℕ) (hε : ε ≤ 1), 2 * b + j = ε →
      ∃ φ, ∃ u : Fin w.length → ℕ → ℤ_[ℓ]ˣ, IsLevelClasses (j := j) (b := b) c hN hε φ u)
    (j a l : ℤ) :
    Nonempty ((((derivedPushforward _ F (IntegerRing E) (colourTwist μ w + j) ⋙
      partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) (j - a + colourTwist μ w)
        ).mapHomologicalComplex (ComplexShape.up ℤ)).obj (totalComplex hf.letterSum_eq_zero
          hf.sum_letterSum_comp)).homology (-l) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      colouredHomology (AlgebraicClosure ℚ_[ℓ]) μ w h (-l) (j - a) (-a)) := by
  obtain ⟨ε, b, hε, hb⟩ : ∃ (ε : ℕ) (b : ℤ), ε ≤ 1 ∧ 2 * b + (colourTwist μ w + j) = ε :=
    ⟨((colourTwist μ w + j) % 2).toNat, -((colourTwist μ w + j) / 2), by omega, by omega⟩
  obtain ⟨φ, u, h'⟩ := H _ b ε hε hb
  obtain ⟨e⟩ := h'.nonempty_homology_equiv r hf (v := j - a + colourTwist μ w) (a := -a + ε)
    (p := j - a) (by omega) (-l)
  obtain ⟨e'⟩ := LevelWebs.nonempty_colouredHomology_equiv_closed c (AlgebraicClosure ℚ_[ℓ]) hε h
    (-l) (a := -a + ε) (b := b) (v := j - a + colourTwist μ w) rfl (by omega) rfl
  exact ⟨e.trans e'.symm⟩

end FurtherNotions.WebsterWilliamson
