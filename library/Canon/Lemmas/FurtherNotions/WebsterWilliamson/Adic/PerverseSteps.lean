import Canon.Lemmas.Supplements.WebsterWilliamson.PerverseExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Orthogonality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SupportDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.VarietyDegrees
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorFiltrations
import Canon.StatementNotions.WebsterWilliamson.Adic.WeightFiltration

/-!
# Filtrations of perverse complexes by perverse complexes

There are no maps of negative degree between perverse complexes. So a filtration of a perverse
complex by perverse complexes with perverse quotients is determined by its steps. If the graded
pieces are pure, then it is a weight filtration.

## Main results

* `FurtherNotions.WebsterWilliamson.eq_zero_of_isPerverse_shift`: there are no maps of negative degree.
* `FurtherNotions.WebsterWilliamson.exists_weightFiltration_iff`: the functors that consist of the steps
  of a weight filtration of a shifted perverse complex.
* `FurtherNotions.WebsterWilliamson.existsUnique_weightFiltration_iso`: the weight filtration is unique.
-/

open CategoryTheory Limits Pretriangulated WebsterWilliamson QuotientStack
open WebsterWilliamson.SpectralObject Supplements.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- There are no maps of negative degree between perverse complexes. -/
theorem eq_zero_of_isPerverse_shift {K L : Adic.RationalComplex S F E} {a b : ℤ}
    (hK : Adic.IsPerverse (K⟦a⟧)) (hL : Adic.IsPerverse (L⟦b⟧)) (h : a < b) (f : K ⟶ L) :
    f = 0 := by
  let G := toWeilRational S F E
  have hG {K : Adic.RationalComplex S F E} {d : ℤ} (h : Adic.IsPerverse (K⟦d⟧)) :
      Weil.HasLattice (HasPerverseDegrees ℓ) ((G.obj K)⟦d⟧) :=
    (Weil.HasLattice _).prop_of_iso ((G.commShiftIso d).app K) (hasPerverseDegrees_toWeilRational h)
  exact G.map_injective ((eq_zero_of_shift_lt (wellFounded_openPart_of_isAlgebraic S)
    (fun _ hU ↦ exists_isComplementDim_of_ne_top hU.1) (hG hK) (hG hL) h _).trans
      (G.map_zero _ _).symm)

/-- There are no maps of degree `-1` between perverse complexes with the same shift. -/
theorem map_shift_eq_zero_of_isPerverse {d : ℤ} ⦃K L : Adic.RationalComplex S F E⦄
    (hK : Adic.IsPerverse.shift d K) (hL : Adic.IsPerverse.shift d L) (f : K⟦(1 : ℤ)⟧ ⟶ L) :
    f = 0 :=
  eq_zero_of_isPerverse_shift (Adic.IsPerverse.prop_of_iso
    ((shiftFunctorAdd' _ 1 (d - 1) d (by lia)).app K) hK) hL (by lia) f

/-- **Filtrations of perverse complexes**. A finite filtration `T` consists of the steps of a weight
filtration that satisfies `IsPerverse`, if and only if one shift makes all steps perverse, and the
cones of successive steps are perverse after this shift and pure. -/
theorem exists_weightFiltration_iff {T : EInt ⥤ Adic.RationalComplex S F E} :
    (∃ V : Adic.PureFiltration (T.obj ⊤), V.IsPerverse ∧
      Nonempty (steps V.toSpectralObject ≅ T)) ↔
      (IsZero (T.obj ⊥) ∧ ∃ a b : ℤ, (∀ i ≤ a, IsZero (T.obj i)) ∧
        ∀ i ≥ b, IsIso (T.map (homOfLE (le_top : (i : EInt) ≤ ⊤)))) ∧
      ∃ d : ℤ, (∀ i, Adic.IsPerverse ((T.obj i)⟦d⟧)) ∧
        ∀ i : ℤ, (Adic.IsPerverse.shift d ⊓ Adic.IsPure i).trW
          (T.map (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt i).le))) := by
  constructor
  · rintro ⟨V, ⟨d, hd⟩, ⟨e⟩⟩
    obtain ⟨a, b, ha, hb⟩ := V.finite
    exact ⟨⟨((isZero_quotient_iff e le_rfl).2 (inferInstanceAs (IsIso (T.map (𝟙 ⊥))))).of_iso
      (e.app ⊥).symm, a, b, fun i hi ↦ (ha i hi).of_iso (e.app _).symm,
        fun i hi ↦ (isZero_quotient_iff e _).1 (hb i hi)⟩, d,
          fun i ↦ (Adic.IsPerverse.shift d).prop_of_iso (e.app i) (hd _),
            fun i ↦ (trW_map_iff _ e _).2 ⟨hd _, V.isPure i⟩⟩
  · rintro ⟨⟨h₀, a, b, ha, hb⟩, d, hd, h⟩
    obtain ⟨W, ⟨e⟩, hW⟩ := exists_steps_iso_of_trW (P := Adic.IsPerverse.shift d)
      map_shift_eq_zero_of_isPerverse hd h₀ hb
        fun i ↦ ObjectProperty.trW_monotone inf_le_left _ (h i)
    exact ⟨⟨W, e.app ⊤, ⟨a, b, fun i hi ↦ (ha i hi).of_iso (e.app _),
      fun i hi ↦ (isZero_quotient_iff e _).2 (hb i hi)⟩,
        fun i ↦ ((trW_map_iff _ e _).1 (h i)).2⟩, ⟨d, hW⟩, ⟨e⟩⟩

/-- The weight filtration of a shifted perverse complex is determined by its steps. -/
theorem existsUnique_weightFiltration_iso {K K' : Adic.RationalComplex S F E}
    {V : Adic.PureFiltration K} {V' : Adic.PureFiltration K'} (hV : V.IsPerverse)
    (φ : steps V.toSpectralObject ≅ steps V'.toSpectralObject) :
    ∃! ψ : V.toSpectralObject ≅ V'.toSpectralObject,
      ∀ i, ψ.hom.hom.app (step i) = φ.hom.app i :=
  have ⟨d, hd⟩ := hV
  existsUnique_iso (P := Adic.IsPerverse.shift d) map_shift_eq_zero_of_isPerverse hd
    (fun _ _ h ↦ (trW_map_iff _ (Iso.refl _) h).1 ((trW_map_iff _ φ h).2 (hd h))) φ

end FurtherNotions.WebsterWilliamson
