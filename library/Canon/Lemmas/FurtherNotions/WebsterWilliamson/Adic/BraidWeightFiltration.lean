import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DiagramFiltrations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseFiltrations
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.FiltrationUnique
import Canon.StatementNotions.WebsterWilliamson.FiltrationSystem

/-!
# The weight filtration of a closed braid

The sheaf of a closed braid has exactly one weight filtration, on complexes of Weil systems as well
as on complexes of `ℓ`-adic systems. Both filtrations correspond to each other, and the pages of
their chromatographic spectral sequences agree.

## Main results

* `WebsterWilliamson.Weil.WeightFiltration.exists_forall_nonempty_iso`: existence and uniqueness.
* `FurtherNotions.WebsterWilliamson.exists_isPerverse_of_braidSheaf_iso`: the weight filtration of a
  complex of `ℓ`-adic systems.
* `FurtherNotions.WebsterWilliamson.nonempty_weightFiltration_iso`: the filtrations correspond.
* `FurtherNotions.WebsterWilliamson.nonempty_page_weightFiltration_iso`: the pages agree.
-/

open CategoryTheory Triangulated WebsterWilliamson Charts QuotientStack
open StatementNotions.WebsterWilliamson WebsterWilliamson.SpectralObject

noncomputable section

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- **The weight filtration of a closed braid**: the sheaf of a closed braid has a weight
filtration, and every other one is isomorphic to it. -/
theorem WebsterWilliamson.Weil.WeightFiltration.exists_forall_nonempty_iso (r : SquareRoot E k) :
    ∃ W : Weil.WeightFiltration (Weil.braidSheaf w F r),
      ∀ W' : Weil.WeightFiltration (Weil.braidSheaf w F r),
        Nonempty (W'.toSpectralObject ≅ W.toSpectralObject) :=
  (Weil.exists_spectralObject_braidSheaf w F r).elim fun W hW ↦
    ⟨⟨W, hW⟩, fun W' ↦ Weil.nonempty_iso_of_isFiltration W'.2 hW⟩

namespace FurtherNotions.WebsterWilliamson

variable {r : SquareRoot E k} {K : Adic.RationalComplex (braidStack w k) F E}
  (e : Nonempty ((toWeilRational _ F E).obj K ≅ Weil.braidSheaf w F r))

include e

/-- A complex of `ℓ`-adic systems that corresponds to the sheaf of a closed braid is perverse after
a shift. -/
theorem isPerverse_shift_of_braidSheaf_iso :
    Adic.IsPerverse (K⟦(w.length * (n + 1) + n : ℤ)⟧) := by
  obtain ⟨⟨e'⟩, h⟩ := isPerverse_letterCell w F r
  exact Adic.IsPerverse.prop_of_iso
    ((shiftFunctor _ _).mapIso ((toWeilRational _ F E).preimageIso (e' ≪≫ e.some.symm))) h

/-- Such a complex has the weight filtration of a perverse sheaf. -/
theorem exists_isPerverse_of_braidSheaf_iso : ∃ V : Adic.PureFiltration K, V.IsPerverse :=
  (exists_isFiltration e (isPerverse_shift_of_braidSheaf_iso e)).elim fun V h ↦
    ⟨⟨V, h.1.some, h.2.1, h.2.2.2⟩, (isPerverse_iff_forall_graded _).2 h.2.2.1⟩

/-- **The two forms of the weight filtration.** Let `K` be a complex of `ℓ`-adic systems that
corresponds to the sheaf of a closed braid. Then the weight filtration of `K` as a perverse sheaf
corresponds to the weight filtration of this sheaf. -/
theorem nonempty_weightFiltration_iso {V : Adic.PureFiltration K} (hV : V.IsPerverse)
    (W : Weil.WeightFiltration (Weil.braidSheaf w F r)) :
    Nonempty (V.toSpectralObject.mapTriangulatedFunctor (toWeilRational _ F E) ≅
      W.toSpectralObject) := by
  obtain ⟨Ψ, _, _, _, _, ⟨i⟩⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  obtain ⟨W₁, h₁, hb, hg, -⟩ := exists_spectralObject_weightPieces w F r
  have h₂ := isPerverse_isConstantPure_graded hg (isPerverse_isPure_weightPieces w F r)
  have h₃ : IsFiltration Weil.IsPerverse Weil.IsPure (Weil.braidSheaf w F r)
      (W₁.mapTriangulatedFunctor Ψ) :=
    IsFiltration.map (P := Charts.IsPerverse) (Q := IsConstantPure) Ψ
      ⟨h₁, hb, ⟨_, isPerverse_braidSheaf w F r, h₂.1⟩, h₂.2⟩
      (fun X ↦ (isPerverse_obj_iff ⟨i⟩ X).2) (fun v X hX ↦ (isPure_obj_iff ⟨i⟩ v X).2 hX.isDualPure)
        (nonempty_braidSheaf_iso w F r i).some
  obtain ⟨j⟩ := Weil.nonempty_iso_of_isFiltration h₃ W.2
  let G := toWeilRational (braidStack w k) F E
  let P : ObjectProperty (Weil.RationalComplex (braidStack w k) F E) :=
    Weil.HasLattice (HasPerverseDegrees ℓ)
  have hP {X : Adic.RationalComplex (braidStack w k) F E} {Y}
      (h : Adic.IsPerverse (X⟦(w.length * (n + 1) + n : ℤ)⟧)) (i : G.obj X ≅ Y) :
      P (Y⟦(w.length * (n + 1) + n : ℤ)⟧) :=
    P.prop_of_iso ((G.commShiftIso _).app X ≪≫ (shiftFunctor _ _).mapIso i)
      (hasPerverseDegrees_toWeilRational h)
  have hA (v : ℤ) : ∃ A : Adic.RationalComplex (braidStack w k) F E, Adic.IsPure v A ∧
      Adic.IsPerverse (A⟦(w.length * (n + 1) + n : ℤ)⟧) ∧
      HasPureLattice v (G.obj A) ∧
      Nonempty (G.obj A ≅ (W₁.mapTriangulatedFunctor Ψ).graded v) :=
    (exists_weightPieces_iso r i v).imp fun _ h ↦
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.map (· ≪≫ Ψ.mapIso (hg v).some.symm)⟩
  have h₄ : IsFiltration P Weil.HasWeightLE (G.obj K) (W₁.mapTriangulatedFunctor Ψ) :=
    ⟨h₃.1.map (· ≪≫ e.some.symm), h₃.2.1,
      ⟨_, hP (isPerverse_shift_of_braidSheaf_iso e) (.refl _), fun v ↦
        (hA v).elim fun _ h ↦ hP h.2.1 h.2.2.2.some⟩, fun v ↦ (h₃.2.2.2 v).1⟩
  have h₅ : IsFiltration Adic.IsPerverse Adic.IsPure K V.toSpectralObject :=
    ⟨⟨V.iso⟩, V.finite, (isPerverse_iff_forall_graded V).1 hV, V.isPure⟩
  obtain ⟨V₀, hV₀⟩ := exists_openPart_eq_top (braidStack w k)
  obtain ⟨j'⟩ := nonempty_iso_of_isFiltration (braidStack.isAtlas_universalPoint w k)
    (wellFounded_openPart_braidStack w k)
    (fun U hU ↦ exists_isComplementDim (fun _ _ _ ↦ braidStack.existsUnique_mapPoint) hU.1)
    (fun U hU ↦ exists_hasDualStalks_braidStack F E fun h ↦ hU.1 (top_le_iff.1 (hV₀ ▸ h)))
    (h₅.map G (P' := P) (Q' := fun v ↦ Weil.HasWeightLE v ⊓ HasDualWeights v)
      (fun _ ↦ hasPerverseDegrees_toWeilRational) (fun _ _ ↦ isPure_toWeilRational) (.refl _)) h₄
        fun v ↦ (hA v).elim fun _ h ↦ (HasPureLattice v).prop_of_iso h.2.2.2.some h.2.2.1
  exact ⟨j' ≪≫ j⟩

/-- **The two forms of the geometric invariants.** All pages of the chromatographic spectral
sequences of these filtrations agree, with their three gradings. -/
theorem nonempty_page_weightFiltration_iso {V : Adic.PureFiltration K} (hV : V.IsPerverse)
    (W : Weil.WeightFiltration (Weil.braidSheaf w F r)) (i j a l : ℤ) (hi : 1 ≤ i) :
    Nonempty (V.page i j a l ≅ W.page i j a l) := by
  obtain ⟨e₁⟩ := nonempty_page_iso (toWeilRational _ F E) V.toSpectralObject
    (nonempty_hypercohomology_iso _ _ _ 0).some i (-l, j) hi
  obtain ⟨e₂⟩ := nonempty_spectralSequence_iso (Weil.hypercohomology _ _ _ 0)
    (nonempty_weightFiltration_iso e hV W)
  exact ⟨(weightFunctor (Nat.card k) (j - a)).mapIso (e₁ ≪≫ (SpectralSequence.pageFunctor _ _ _ i ⋙
    HomologicalComplex.eval _ _ (-l, j)).mapIso e₂)⟩

end FurtherNotions.WebsterWilliamson
