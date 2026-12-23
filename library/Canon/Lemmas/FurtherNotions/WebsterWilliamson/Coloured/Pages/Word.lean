import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Vanishing
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Closure
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.SpannedClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.SpaceSupports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.PieceSupports

/-!
# The pieces of the weight filtration of the sheaf of a closed coloured braid

The sheaf of the diagram of a closed coloured braid has the weight filtration of a perverse sheaf,
with the direct images for all levels of the letters as its pieces. So the second page is the
homology of the complex of their hypercohomology.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_levelImage_zero_iso`: the piece for the level zero is the
  constant sheaf.
* `FurtherNotions.WebsterWilliamson.exists_isPerverse_page_wordPiece`: the second page.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack Web
open StatementNotions.WebsterWilliamson

universe v

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Zero

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {σ : ι → ℤˣ} {k : Type}

/-- For the level zero, no columns have to vanish. -/
theorem notMem_levelOpen_zero [CommRing k] {s : ℤˣ} {A : Type} [CommRing A] [Nontrivial A]
    [Algebra k A] (x : ((kernelWeb κ 0).stack k).Points A) : x ∉ (levelOpen k hκ σ 0 s).1 A := by
  intro h
  refine bot_ne_top (α := Ideal A) (.trans (.symm (Ideal.span_eq_bot.2 ?_)) h)
  rintro _ ⟨_, _, ⟨t, -, -, j, hj, -⟩, -⟩
  simp at hj

variable (σ) in
/-- The piece for the level zero is the constant sheaf. -/
theorem nonempty_levelImage_zero_iso [Fintype ι] [Field k] [Fintype k] {F : Type} [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] :
    Nonempty (levelImage k F ℓ hκ σ 0 ≅
      (Plus.singleFunctor _ 0).obj (Charts.constantSheaf F ℓ ∅ 0)) := by
  have h₀ : levelTwist m σ 0 = 0 := Finset.sum_eq_zero fun t _ ↦ by simp
  rw [levelImage, h₀]
  refine ClosedOver.nonempty_image_iso F ℓ (Hom.isEquivalence_map_of_bijective k
    (W.fromRefined (kernelColumns κ 0)) Function.bijective_id Function.bijective_id
      (fun _ _ _ ↦ id) fun x i j h ↦ (refinedBlocks_eq_iff _ _).2 ⟨h, ?_⟩)
        (fun _ _ _ ↦ notMem_levelOpen_zero hκ) fun _ _ _ ↦ notMem_levelOpen_zero hκ
  simp [kernelColumns]

end Zero

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] (r : SquareRoot E k)
  [∀ S : QuotientStack k, HasExt.{v} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{v} k F ℓ} {hN : ClosedBaseChange (∑ r, levelLabels i 0 r) k F ℓ}

-- The many functors between the derived categories make the unification long.
set_option maxHeartbeats 2000000 in
/-- **The second page for a closed coloured braid**, from the pieces for all levels of the letters.
The hypotheses are about the stalks of the cohomology sheaves of the pieces, the exactness of the
maps of the letters on the strata, and the hypercohomology of the pieces. -/
theorem exists_isPerverse_page_wordPiece
    (hB : ∀ I : Levels (levelLabels i 0) w, HasRankBases ℓ
      (fun t ↦ (letterCorner (levelLabels i 0) w t).map k) (fun t ↦ I t)
        (-∑ t, ((I t : ℕ) * ((I t : ℕ) - letterSign w t) : ℤ)) (adicPiece k F ℓ I))
    (hs : ∀ (t : Fin w.length) {U : OpenPart ((colouredWeb (levelLabels i 0) w).stack k)},
      (_root_.WebsterWilliamson.letterCell (levelLabels i 0) w t k).1 ≤ U.1 → U.1 ≠ ⊤ →
        ∃ V : OpenPart _, ¬ V.1 ≤ U.1 ∧ ∀ j, IsExactFamily
          (closedCohomology F (IntegerRing E) U V (w.get t).2 j) (wordArrow (IntegerRing E) c hN t))
    (H : ∀ (j b : ℤ) (ε : ℕ) (hε : ε ≤ 1), 2 * b + j = ε →
      ∃ φ, ∃ u : Fin w.length → ℕ → ℤ_[ℓ]ˣ, IsLevelClasses (j := j) (b := b) c hN hε φ u) :
    ∃ hf : IsLetterFamily (letterSign w) (fun I t ↦ ((I t : ℕ) : ℤ))
        (wordArrow (μ := levelLabels i 0) (F := F) (IntegerRing E) c hN),
      (∃ W : Adic.PureFiltration (Adic.diagramSheaf F (closedBraid w i) r), W.IsPerverse) ∧
      ∀ W : Adic.PureFiltration (Adic.diagramSheaf F (closedBraid w i) r), W.IsPerverse →
        ∀ j a l : ℤ, Nonempty (W.page 2 j a l ≅
          (((Charts.derivedPushforward _ F (IntegerRing E) (letterTwist i + j) ⋙
            partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k)
              (j - a + letterTwist i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (totalComplex hf.letterSum_eq_zero hf.sum_letterSum_comp)).homology (-l)) := by
  have hB' (I) := (hB I).scalarExtension (IntegerRing E)
  have hR (I) := hasRankDegrees_wordPiece (hB' I)
  have hf := isLetterFamily_wordArrow (IntegerRing E) c hN hR
  choose L e using fun I ↦ (hB I).exists_constructibleComplex (E := E)
  refine ⟨hf, ?_⟩
  apply exists_isPerverse_page_closedBraid (fun I ↦ (e I).some) r hf
    ⟨fun hU I J ↦ (hR I).exists_degree (hR J) hU, hs⟩
    (fun I hI n ↦ (hR I).isZero_restriction (fun h ↦ hI (funext fun t ↦ Fin.ext (congrFun h t)))
      (fun L _ _ x hx t ↦ (Matrix.isUnit_iff_isUnit_det _).2 ((mem_webCell i k).1 hx t trivial)) n)
    (nonempty_iso_constantSheaf (e 0).some
      (nonempty_levelImage_zero_iso (injective_letterCorner (levelLabels i 0) w) (letterSign w)))
    (fun I j ↦ (hB' I).hasPointwiseWeights j)
    (fun I ↦ (hasPureSupports_wordPiece E I).hasPureSupport)
  all_goals first
    | exact fun I ↦ hasPerverseDegrees_wordPiece (hB' I)
    | exact fun I ↦ hasPerverseDegrees_inverseImage_wordPiece (hB' I)
    | exact fun I ↦ hasSpannedCohomology_wordPiece (AlgebraicClosure ℚ_[ℓ]) H I

end FurtherNotions.WebsterWilliamson
