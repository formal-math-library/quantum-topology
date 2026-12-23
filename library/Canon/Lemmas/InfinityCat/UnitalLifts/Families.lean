import Canon.Lemmas.InfinityCat.FamiliesFromInitial
import Canon.Lemmas.InfinityCat.UnitalLifts.Section

/-!
# Families of sections in subcategories with unital lifts

A family of objects over `{*}` extends to a family of sections with values in `P` that sends every
map to an edge coCartesian relative to `P`, extending one given on a part of the parameters: the
relative left Kan extension along the inclusion of `{*}`.

## Main results

* `InfinityCat.HasUnitalLifts.exists_family`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace HasUnitalLifts

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- A family of objects over `{*}` extends to a family of sections that sends every arrow out of
`{*}` to an edge coCartesian relative to `P`, with any such extension prescribed on a part of the
parameters. -/
theorem exists_family [Quasicategory C] (h : HasUnitalLifts q P) {T : SSet.{u}}
    (A : T.Subcomplex) (x : T ⟶ (fullSubcomplex C P : SSet.{u}))
    (hx : x ≫ restrictTo q P = SSet.const (NFin.pt 0))
    (s : nerve FinPtd.{u} ⊗ (A : SSet.{u}) ⟶ (fullSubcomplex C P : SSet.{u}))
    (hs : s ≫ restrictTo q P = fst _ _) (hsx : atInitial (FinPtd.of.{u} 0) _ ≫ s = A.ι ≫ x)
    (hs₀ : ∀ (n : FinPtd.{u}) (t : (A : SSet.{u}) _⦋0⦌), IsCoCartesianEdge (restrictTo q P)
      (s.app _ (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, (A : SSet.{u}).σ 0 t) :
        (nerve FinPtd.{u} ⊗ (A : SSet.{u})) _⦋1⦌))) :
    ∃ w : nerve FinPtd.{u} ⊗ T ⟶ (fullSubcomplex C P : SSet.{u}),
      w ≫ restrictTo q P = fst _ _ ∧ nerve FinPtd.{u} ◁ A.ι ≫ w = s ∧
      atInitial (FinPtd.of.{u} 0) T ≫ w = x ∧
      ∀ (n : FinPtd.{u}) (t : T _⦋0⦌), IsCoCartesianEdge (restrictTo q P)
        (w.app _ (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, T.σ 0 t) :
          (nerve FinPtd.{u} ⊗ T) _⦋1⦌)) := by
  have hlift : ∀ (y : (fullSubcomplex C P : SSet.{u}) _⦋0⦌) (n : FinPtd.{u}),
      (restrictTo q P).app _ y = NFin.pt 0 → ∃ e : (fullSubcomplex C P : SSet.{u}) _⦋1⦌,
        (fullSubcomplex C P : SSet.{u}).δ 1 e = y ∧
        (restrictTo q P).app _ e = (nerve.edgeMk (FinPtd.isInitialZero.to n)).edge ∧
        IsCoCartesianEdge (restrictTo q P) e := fun y n hy => by
    obtain ⟨e, he₁, he₂, he₃⟩ := h.lift y 0 (nerve.edgeMk (FinPtd.isInitialZero.to n)).edge
      zero_le_one hy ((nerve.edgeMk (FinPtd.isInitialZero.to n)).src_eq.trans hy.symm)
      (FinPtd.isSemiInert_of_card_eq_zero _ rfl)
    exact ⟨e, he₁, he₂, he₃⟩
  obtain ⟨w, hw₁, hw₂, hw₃, hw₄⟩ := exists_family_of_isInitial (p := restrictTo q P)
    FinPtd.isInitialZero (𝟙 _) A x hx s (hs.trans (Category.comp_id _).symm) hsx hs₀ hlift
  exact ⟨w, hw₁.trans (Category.comp_id _), hw₂, hw₃, fun n t => hw₄ _ t⟩

end HasUnitalLifts

end InfinityCat
