import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SemiPurity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Maps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Degrees

/-!
# The degrees of sections with support

The sections of a complex with support in a closed substack lie in large degrees, if they do on an
open part of every smaller closed substack.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_closedPart_union_iso`: the sections with support in an
  intersection of two closed substacks.
* `FurtherNotions.WebsterWilliamson.isZero_closedCohomology_of_forall`: the degrees.
-/

open CategoryTheory DerivedCategory Limits Triangulated WebsterWilliamson QuotientStack Charts
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V W : OpenPart S}

/-- A sheaf that vanishes on an open substack vanishes on the smaller ones. -/
theorem isZero_sheafRestriction_of_le (h : U.1 ≤ V.1) {Y : Charts.WeilSheaf S F R}
    (hY : IsZero ((Charts.restriction F R V).obj Y)) : IsZero ((Charts.restriction F R U).obj Y) :=
  isZero_restriction_of_cover (T := {V}) (fun _ _ _ _ hx ↦ ⟨V, rfl, h _ _ _ hx⟩)
    fun W hW ↦ (show W = V from hW) ▸ hY

/-- Let `W` be the union of `U` and `V`. The sections with support outside `W` are the sections with
support outside `V` of the sections with support outside `U`. -/
theorem nonempty_closedPart_union_iso (hU : U.1 ≤ W.1) (hV : V.1 ≤ W.1)
    (hW : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ W.1 L →
      ∃ V' ∈ ({V, U} : Set (OpenPart S)), x ∈ V'.1 L) (X : Plus (Charts.WeilSheaf S F R)) :
    Nonempty ((closedPart F R W true).obj X ≅
      (closedPart F R V true).obj ((closedPart F R U true).obj X)) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R W true
  choose τ η h using exists_isLocalisation_closedPart (S := S) (F := F) (R := R)
  refine IsLocalisation.nonempty_foldr_iso h (fun a b X hX ↦ (isZero_extension_true_iff _).2
    (isZero_restriction_closedPart ((isZero_extension_true_iff _).1 hX))) (h W) (l := [V, U])
      (fun X ↦ ?_) X
  simp only [isZero_extension_true_iff]
  refine ⟨fun h a ha n ↦ isZero_sheafRestriction_of_le ?_ (h n), fun h n ↦
    isZero_restriction_of_cover hW fun V' hV' ↦ h V' (by simpa using hV') n⟩
  obtain rfl | rfl : a = V ∨ a = U := by simpa using ha
  · exact hV
  · exact hU

/-- If the cohomology of a complex vanishes in small degrees on an open substack, then so does that
of the extension by zero from there. -/
theorem isGE_extension {K : Plus (Charts.WeilSheaf S F R)} {n : ℤ} (h : ∀ j < n,
    IsZero ((Charts.restriction F R U).obj ((Plus.homologyFunctor _ j).obj K))) :
    ((extension F R U false).obj K).IsGE n := by
  obtain ⟨_, _⟩ := exact_comp_extension (Charts.extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  rw [← Plus.isGE_ι_obj_iff, isGE_iff]
  exact fun j hj ↦ ((extensionByZero F R U).map_isZero (h j hj)).of_iso
    ((homologyRightDerivedIso (Charts.restriction F R U ⋙ extensionByZero F R U) j).app K)

/-- Let every closed substack that meets `V` outside `U` have an open part where the sections of a
complex with support in the closed substack lie in degrees at least `n`. Then so do the sections
with support outside `U`, on `V`. -/
theorem isZero_closedCohomology_of_forall (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    {X : Plus (Charts.WeilSheaf S F R)} {n : ℤ}
    (h : ∀ U' : OpenPart S, U.1 ≤ U'.1 → ¬ V.1 ≤ U'.1 → ∃ W : OpenPart S, ¬ W.1 ≤ U'.1 ∧
      ∀ j < n, IsZero ((closedCohomology F R U' W true j).obj X)) :
    ∀ j < n, IsZero ((closedCohomology F R U V true j).obj X) := by
  refine isGE_openRestriction_iff.1 ?_
  induction U using hS.induction with | _ U ih
  by_cases hVU : V.1 ≤ U.1
  · obtain ⟨τ, η, hτ⟩ := exists_isLocalisation_closedPart (F := F) (R := R) U
    exact isGE_openRestriction_iff.2 fun j _ ↦ isZero_sheafRestriction_of_le hVU
      ((isZero_extension_true_iff _).1 (hτ.2.2 X) j)
  obtain ⟨W, hWU, hW⟩ := h U le_rfl hVU
  obtain ⟨U', hU', hU''⟩ := OpenPart.exists_union {W, U}
  have h₁ := ih U' (lt_of_le_not_ge (hU' U (.inr rfl)) fun h ↦ hWU ((hU' W (.inl rfl)).trans h))
    fun U₁ hU₁ ↦ h U₁ ((hU' U (.inr rfl)).trans hU₁)
  obtain ⟨e⟩ := nonempty_closedPart_union_iso (hU' U (.inr rfl)) (hU' W (.inl rfl)) hU'' X
  obtain ⟨e'⟩ := nonempty_closedPart_openRestriction_iso F R V W
  refine isGE_of_closedPart_of_extension (V.restrict W) (Plus.TStructure.t.isGE_of_iso
    ((openRestriction F R V).mapDerivedPlus.mapIso e ≪≫ e'.app _) n) (isGE_extension fun j hj ↦ ?_)
  exact (isZero_restriction_openRestriction (hW j hj)).of_iso ((Charts.restriction F R _).mapIso
    (((openRestriction F R V).mapDerivedPlusHomologyIso j).app _))

/-- The cohomology of the restriction of a shifted complex to a closed substack. -/
theorem nonempty_closedCohomology_shift_iso (b : Bool) (K : Plus (Charts.WeilSheaf S F R))
    {a j j' : ℤ} (h : a + j = j') : Nonempty ((closedCohomology F R U V b j).obj (K⟦a⟧) ≅
      (closedCohomology F R U V b j').obj K) := by
  subst h
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U b
  exact ⟨(Charts.restriction F R V).mapIso ((Plus.homologyFunctor _ j).mapIso
    (((closedPart F R U b).commShiftIso a).app K) ≪≫ (homologyShiftIso _ a j).app _)⟩

end FurtherNotions.WebsterWilliamson
