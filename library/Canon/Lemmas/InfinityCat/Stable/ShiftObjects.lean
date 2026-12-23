import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Shifts of objects: uniqueness and functoriality

In a stable infinity-category the shift of an object is unique up to isomorphism, and functors
that preserve pushouts and zero objects carry shifts to shifts.

## Main results

* `InfinityCat.IsShift.nonempty_iso`: uniqueness.
* `InfinityCat.IsShift.map`, `InfinityCat.isSuspension_map_ihom`: functoriality.
* `InfinityCat.IsShift.of_iso`: shifts only depend on the isomorphism classes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}}

/-- Shifts of isomorphic objects are isomorphic. -/
theorem IsShift.nonempty_iso (hC : IsStableCategory C) {n : ℤ} {x x' y y' : C _⦋0⦌}
    (e : hoObj x ≅ hoObj x') (h : IsShift C n x y) (h' : IsShift C n x' y') :
    Nonempty (hoObj y ≅ hoObj y') := by
  let := suspensionHasShift hC
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC n x y).1 h
  obtain ⟨a'⟩ := (isShift_iff (suspensionShiftIso hC) hC n x' y').1 h'
  exact ⟨a.symm ≪≫ (shiftFunctor _ n).mapIso e ≪≫ a'⟩

/-- Objects isomorphic to an object and to its shift are again related by the shift. -/
theorem IsShift.of_iso (hC : IsStableCategory C) {n : ℤ} {x x' y y' : C _⦋0⦌}
    (e : hoObj x ≅ hoObj x') (e' : hoObj y ≅ hoObj y') (h : IsShift C n x y) :
    IsShift C n x' y' := by
  let := suspensionHasShift hC
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC n x y).1 h
  exact (isShift_iff (suspensionShiftIso hC) hC n x' y').2
    ⟨(shiftFunctor _ n).mapIso e.symm ≪≫ a ≪≫ e'⟩

/-- Shifting back undoes a shift. -/
theorem IsShift.neg (hC : IsStableCategory C) {n : ℤ} {x y : C _⦋0⦌} (h : IsShift C n x y) :
    IsShift C (-n) y x := by
  let := suspensionHasShift hC
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC n x y).1 h
  exact (isShift_iff (suspensionShiftIso hC) hC (-n) y x).2
    ⟨(shiftFunctor _ (-n)).mapIso a.symm ≪≫ (shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app _⟩

/-- A functor that carries suspensions to suspensions carries shifts to shifts. -/
theorem IsShift.map {F : C ⟶ D}
    (hF : ∀ x y, IsSuspension C x y → IsSuspension D (F.app _ x) (F.app _ y))
    {n : ℤ} {x y : C _⦋0⦌} (h : IsShift C n x y) : IsShift D n (F.app _ x) (F.app _ y) := by
  have key : ∀ (m : ℕ) (x y : C _⦋0⦌), IsIteratedSuspension C m x y →
      IsIteratedSuspension D m (F.app _ x) (F.app _ y) := by
    intro m
    induction m with
    | zero => exact fun x y ⟨e⟩ => ⟨(SSet.hoFunctor.map F).toFunctor.mapIso e⟩
    | succ m ih =>
      exact fun x y ⟨z, hz, hzy⟩ => ⟨F.app _ z, hF _ _ hz, ih z y hzy⟩
  match n with
  | .ofNat m => exact key m x y h
  | .negSucc m => exact key (m + 1) y x h

/-- A functor to maps into a stable infinity-category that preserves pushouts and zero objects at
each vertex carries suspensions to suspensions. -/
theorem isSuspension_map_ihom [Quasicategory C] {K : SSet.{u}} (hD : IsStableCategory D)
    {F : C ⟶ (ihom K).obj D}
    (hF : ∀ k, PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) (F ≫ SSet.evalAt D k))
    (hF₀ : ∀ k v, IsZeroVertex C v → IsZeroVertex D ((F ≫ SSet.evalAt D k).app _ v))
    {x y : C _⦋0⦌} (h : IsSuspension C x y) :
    IsSuspension ((ihom K).obj D) (F.app _ x) (F.app _ y) := by
  have := hD.quasicategory
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hG
  have hz : ∀ a b, IsZeroVertex C ((homOfVertex G).app _ (unitSquareVertex a b)) →
      ∀ k, IsZeroVertex D ((SSet.evalAt D k).app _
        ((homOfVertex G ≫ F).app _ (unitSquareVertex a b))) := fun a b ha k => by
    rw [NatTrans.comp_app_apply]
    have := hF₀ k _ ha
    rwa [NatTrans.comp_app_apply] at this
  have hsq := isSuspension_of_square (homOfVertex G ≫ F) (isZeroVertex_of_evalAt (hz 0 1 h₀₁))
    (isZeroVertex_of_evalAt (hz 1 0 h₁₀))
    ((isPushoutSquare_iff_evalAt hD _ (hz 0 1 h₀₁)).2 fun k => by
      rw [Category.assoc]
      exact isPushoutSquare_comp_of_preserves (hF k) hpo)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hsq
  exact hsq

end InfinityCat

end
