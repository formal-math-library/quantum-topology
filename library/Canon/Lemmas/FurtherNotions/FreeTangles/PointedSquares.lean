import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.Pointed
import Canon.Lemmas.HigherFusion.Condensation.FibreSquare

/-!
# Restriction of pointed maps along squares

A square of simplicial spaces restricts the pointed maps into a space `C`.  This restriction is a
weak equivalence when the square becomes a homotopy pullback square of spaces of maps into `C`.

## Main results

* `FurtherNotions.FreeTangles.isWeakEquivalence_map_of_isHomotopyPullback`
* `FurtherNotions.FreeTangles.isWeakEquivalence_map_comp_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace FurtherNotions.FreeTangles

variable {N : ℕ} {A₀ A B₀ B C : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A} {i : B₀ ⟶ B}

/-- A square whose spaces of maps into `C` form a homotopy pullback square restricts the pointed
maps into `C` by a weak equivalence. -/
theorem isWeakEquivalence_map_of_isHomotopyPullback {f₀ : B₀ ⟶ A₀} {f : B ⟶ A}
    (w : i ≫ f = f₀ ≫ j) (hC : ∀ K, SSet.KanComplex (C.obj K))
    (h : IsHomotopyPullback (coherentNat.precomp f C) (coherentNat.precomp j C)
      (coherentNat.precomp i C) (coherentNat.precomp f₀ C)) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.map f₀ f w C x) := by
  have : ∀ E : NUpleSimplicialSpace.{u} N, SSet.KanComplex (coherentNat E C) := fun _ =>
    coherentNat.kanComplex_of_kanComplex hC
  have := kanComplex_stdSimplex_zero.{u}
  exact HigherFusion.Condensation.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback h _ _

/-- Maps that restrict maps into `C` by weak equivalences restrict the pointed ones by a weak
equivalence. -/
theorem isWeakEquivalence_map_of_isWeakEquivalence {f₀ : B₀ ⟶ A₀} {f : B ⟶ A}
    (w : i ≫ f = f₀ ≫ j) (hC : ∀ K, SSet.KanComplex (C.obj K))
    (h₀ : IsWeakEquivalence (coherentNat.precomp f₀ C))
    (h : IsWeakEquivalence (coherentNat.precomp f C)) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.map f₀ f w C x) := by
  have : ∀ E : NUpleSimplicialSpace.{u} N, SSet.KanComplex (coherentNat E C) := fun _ =>
    coherentNat.kanComplex_of_kanComplex hC
  have := kanComplex_stdSimplex_zero.{u}
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence h (isWeakEquivalence_id _) h₀ _ _

/-- Restrictions along squares that are weak equivalences of pointed maps compose. -/
theorem isWeakEquivalence_map_comp {f₀ : B₀ ⟶ A₀} {f : B ⟶ A} {w : i ≫ f = f₀ ≫ j} {x : C.Obj}
    (hf : IsWeakEquivalence (pointedMapSpace.map f₀ f w C x)) {E₀ E : NUpleSimplicialSpace.{u} N}
    {l : E₀ ⟶ E} {g₀ : E₀ ⟶ B₀} {g : E ⟶ B} {v : l ≫ g = g₀ ≫ i}
    (hg : IsWeakEquivalence (pointedMapSpace.map g₀ g v C x)) {h₀ : E₀ ⟶ A₀} {h : E ⟶ A}
    (e₀ : g₀ ≫ f₀ = h₀) (e : g ≫ f = h) (w' : l ≫ h = h₀ ≫ j) :
    IsWeakEquivalence (pointedMapSpace.map h₀ h w' C x) := by
  subst e₀ e
  rw [← pointedMapSpace.map_comp _ _ w _ _ v]
  exact hf.comp hg

/-- A map `g` that restricts maps into `C` by a weak equivalence carries a square to one that
restricts the pointed maps by a weak equivalence exactly when the first one does. -/
theorem isWeakEquivalence_map_comp_iff {f₀ : B₀ ⟶ A₀} {f : B ⟶ A} (w : i ≫ f = f₀ ≫ j)
    (hC : ∀ K, SSet.KanComplex (C.obj K)) {E : NUpleSimplicialSpace.{u} N} {g : A ⟶ E}
    (hg : IsWeakEquivalence (coherentNat.precomp g C)) {j' : A₀ ⟶ E} (ej : j ≫ g = j') {f' : B ⟶ E}
    (ef : f ≫ g = f') (w' : i ≫ f' = f₀ ≫ j') (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.map f₀ f' w' C x) ↔
      IsWeakEquivalence (pointedMapSpace.map f₀ f w C x) := by
  subst ej ef
  have h : IsWeakEquivalence (pointedMapSpace.map (i := j) (j := j ≫ g) (𝟙 A₀) g
      (Category.id_comp _).symm C x) := isWeakEquivalence_map_of_isWeakEquivalence _ hC
    (by rw [coherentNat.precomp_id]; exact isWeakEquivalence_id _) hg x
  refine ⟨fun h' => IsWeakEquivalence.of_comp_left h ?_, fun h' =>
    isWeakEquivalence_map_comp h h' (Category.comp_id _) rfl _⟩
  rw [pointedMapSpace.map_comp]
  simpa only [Category.comp_id] using h'

end FurtherNotions.FreeTangles
