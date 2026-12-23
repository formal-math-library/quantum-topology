import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeightTwists
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RenumberedFiltration
import Canon.StatementNotions.WebsterWilliamson.Adic.WeightFiltration

/-!
# The weight filtrations of shifted perverse sheaves, term by term

Webster and Williamson construct a weight filtration of a complex `G` (page 13) from a complex with
perverse terms `F i` that represents `G`: each term is filtered by weight.  If `G` is a shifted
perverse sheaf, as the sheaves of links are, then there is one term `F d = G[d]`.  The graded piece
`i` of the result is `(gr i F)[-d]`, which is pure of weight `i - d` as a complex.  In a
`WebsterWilliamson.Adic.WeightFiltration` it has the number `i - d`.

So the two filtrations have the same steps with other numbers, and their spectral sequences have the
same pages, with all three gradings shifted by `d`.  The invariants of links are defined up to such a
shift.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.IsTermwiseWeightFiltration K d T`: the filtration `T` of `K` is
  constructed in this way.
* `FurtherNotions.WebsterWilliamson.IsTermwiseWeightFiltration.exists_weightFiltration`: it is a weight
  filtration with other numbers, and has the same pages up to a shift.
* `FurtherNotions.WebsterWilliamson.exists_isTermwiseWeightFiltration`: every weight filtration of a
  shifted perverse sheaf arises in this way.
-/

open CategoryTheory Limits WebsterWilliamson WebsterWilliamson.SpectralObject

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {Fq : Type} [Field Fq] [Fintype Fq] {S : QuotientStack Fq} [S.IsAlgebraic] {F : Type}
  [Field F] [Algebra Fq F] [IsAlgClosure Fq F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Fq)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The parts of equal weights of isomorphic representations. -/
def weightIso {q : ℕ} {a b : ℤ} (h : a = b)
    {X Y : Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℤ)} (e : X ≅ Y) :
    (weightFunctor q a).obj X ≅ (weightFunctor q b).obj Y :=
  (weightFunctor q a).mapIso e ≪≫ eqToIso (by rw [h])

/-- If `K[d]` is pure of weight `v`, then `K` is pure of weight `v - d`. -/
theorem isPure_of_shift {K : Adic.RationalComplex S F E} {v d : ℤ} (h : Adic.IsPure v (K⟦d⟧)) :
    Adic.IsPure (v - d) K :=
  (Adic.IsPure (v + -d)).prop_of_iso (shiftShiftNeg K d)
    ⟨(Adic.hasWeight_shift (-d)).1 h.1, (Adic.hasWeight_shift (-d)).2 h.2⟩

/-- Let `K[d]` be perverse, so that `K` is a complex of perverse sheaves with the one term `K[d]`.
The filtration `T` of `K` is **the weight filtration of this term**: after the shift it is a
filtration of `K[d]` by perverse sheaves, and its graded piece `i` is pure of weight `i`.

See more: webster-williamson-geometric-construction-colored p.13
See more: webster-williamson-geometric-construction-colored p.11 -/
structure IsTermwiseWeightFiltration (K : Adic.RationalComplex S F E) (d : ℤ)
    (T : Triangulated.SpectralObject (Adic.RationalComplex S F E) EInt) : Prop where
  iso : Nonempty (T.quotient (bot_le : ⊥ ≤ ⊤) ≅ K)
  finite : ∃ a b : ℤ, (∀ i ≤ a, IsZero (T.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
    ∀ i ≥ b, IsZero (T.quotient (le_top : (i : EInt) ≤ ⊤))
  isPerverse ⦃i j : EInt⦄ (h : i ≤ j) : Adic.IsPerverse ((T.quotient h)⟦d⟧)
  isPure (i : ℤ) : Adic.IsPure i ((T.graded i)⟦d⟧)

namespace IsTermwiseWeightFiltration

variable {K : Adic.RationalComplex S F E} {d : ℤ}
  {T : Triangulated.SpectralObject (Adic.RationalComplex S F E) EInt}

/-- The pages of the chromatographic spectral sequence of this filtration, with their gradings.

See more: webster-williamson-geometric-construction-colored p.16 -/
def page (h : IsTermwiseWeightFiltration K d T) (i j k l : ℤ) (hi : 1 ≤ i := by lia) :
    ModuleCat.{1} (AlgebraicClosure ℚ_[ℓ]) :=
  (weightFunctor (Nat.card Fq) (j - k)).obj
    (((filtrationSpectralSequence T h.finite (Adic.hypercohomology S F E 0)).1.page i).X (-l, j))

/-- **The weight filtration of the terms is a weight filtration with other numbers**, and its pages are
those of the weight filtration with all three gradings shifted by `d`. -/
theorem exists_weightFiltration (h : IsTermwiseWeightFiltration K d T) :
    ∃ W : Adic.WeightFiltration K, W.toSpectralObject = renumber T d ∧
      ∀ (i j k l : ℤ) (hi : 1 ≤ i),
        Nonempty (h.page i j k l hi ≅ W.page i (j - d) (k - d) (l - d) hi) := by
  let W : Adic.PureFiltration K :=
    { toSpectralObject := renumber T d
      iso := quotientRenumberIso T d _ ≪≫ h.iso.some
      finite := finite_renumber d h.finite
      isPure := fun i ↦ (Adic.IsPure i).prop_of_iso (gradedRenumberIso T d i).symm
        (by simpa only [add_sub_cancel_right] using isPure_of_shift (h.isPure (i + d))) }
  refine ⟨⟨W, d, fun i j hij ↦ Adic.IsPerverse.prop_of_iso ((shiftFunctor _ d).mapIso
    (quotientRenumberIso T d hij).symm) (h.isPerverse _)⟩, rfl, fun i j k l hi ↦ ?_⟩
  exact (nonempty_page_renumber_iso d (Adic.hypercohomology S F E 0) h.finite W.finite hi (by lia)
    (by lia)).map fun e ↦ weightIso (by lia) e.symm

end IsTermwiseWeightFiltration

/-- A filtration by perverse sheaves with pure pieces is the weight filtration of its one term. -/
theorem isTermwiseWeightFiltration_renumber {K : Adic.RationalComplex S F E} {d : ℤ}
    (W : Adic.PureFiltration K)
    (hW : ∀ ⦃i j : EInt⦄ (h : i ≤ j), Adic.IsPerverse ((W.quotient h)⟦d⟧)) :
    IsTermwiseWeightFiltration K d (renumber W.toSpectralObject (-d)) where
  iso := ⟨quotientRenumberIso _ (-d) _ ≪≫ W.iso⟩
  finite := finite_renumber (-d) W.finite
  isPerverse _ _ h := Adic.IsPerverse.prop_of_iso ((shiftFunctor _ d).mapIso
    (quotientRenumberIso _ (-d) h).symm) (hW _)
  isPure i := by
    have h := W.isPure (i + -d)
    have h' : Adic.IsPure (i + -d + d) ((W.graded (i + -d))⟦d⟧) :=
      ⟨(Adic.hasWeight_shift d).1 h.1, (Adic.hasWeight_shift d).2 h.2⟩
    rw [neg_add_cancel_right] at h'
    exact (Adic.IsPure i).prop_of_iso ((shiftFunctor _ d).mapIso (gradedRenumberIso _ (-d) i).symm) h'

/-- **Every weight filtration of a shifted perverse sheaf arises in this way.** -/
theorem exists_isTermwiseWeightFiltration {K : Adic.RationalComplex S F E}
    (W : Adic.WeightFiltration K) :
    ∃ d : ℤ, IsTermwiseWeightFiltration K d (renumber W.toSpectralObject (-d)) :=
  W.isPerverse.imp fun _ ↦ isTermwiseWeightFiltration_renumber W.toPureFiltration

end FurtherNotions.WebsterWilliamson

end
