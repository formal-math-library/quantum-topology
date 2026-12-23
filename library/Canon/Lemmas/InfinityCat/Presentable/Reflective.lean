import Canon.InfinityCat.AccessibleFunctor
import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.LocalObjects.Colimits
import Canon.Lemmas.InfinityCat.Presentable.ColimitApex
import Canon.Lemmas.InfinityCat.Presentable.FullInclusionAdjoint
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Accessible reflective subcategories of presentable quasicategories

Let `Z` be a full subcategory of a presentable `C` whose inclusion is accessible and has a left
adjoint `L`.  Colimits in `Z` are images under `L` of colimits in `C`, and the values of `L` at
generators of `C` are compact for a larger cardinal and generate `Z`.

## Main results

* `InfinityCat.Adjunction.exists_isColimitCocone_map_fullQCat`: colimit cocones are reflected.
* `InfinityCat.IsPresentable.exists_compact_detecting_fullSubcomplex`: compact objects that
  detect invertible edges.
* `InfinityCat.isPresentable_of_generators`: cocomplete, locally small and detected by compact
  objects means presentable.
* `InfinityCat.IsPresentable.fullSubcomplex_of_isLeftAdjoint`: the subcategory is presentable.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace Adjunction

variable {C : SSet.QCat.{u}} {P : Set (C.obj _⦋0⦌)} {L : C ⟶ fullQCat C P}

attribute [local instance] Adjunction.quasicategory_obj

/-- An object of a reflective subcategory that is a colimit in the ambient quasicategory is the
colimit of the reflected diagram. -/
theorem exists_isColimitCocone_map_fullQCat (adj : InfinityCat.Adjunction L (fullQCatι C P))
    {K : SSet.{u}} {z : (fullQCat C P).obj _⦋0⦌} {h : K ⊗ Δ[1] ⟶ C.obj}
    (hh : IsColimitCocone h ((fullQCatι C P).hom.app _ z)) :
    ∃ h' : K ⊗ Δ[1] ⟶ (fullQCat C P).obj,
      ι₀ ≫ h' = ι₀ ≫ h ≫ L.hom ∧ IsColimitCocone h' z := by
  obtain ⟨I⟩ := (adj.isInvertibleTransformation_counit_fullQCatι z).nonempty_invStruct
  let J := I.ofEq
    (hom' := TwoCells.componentEdge adj.counit adj.ι₀_counit adj.ι₁_counit z) rfl
  let J' : J.inv.InvStruct :=
    { inv := _, homInvId := J.invHomId, invHomId := J.homInvId }
  exact (adj.isColimitCocone_comp hh).exists_apex J.inv ⟨J'.ofEq rfl⟩

end Adjunction

/-- In a full subcategory of a presentable quasicategory with accessible reflective inclusion,
the reflections of generators are compact and detect invertible edges. -/
theorem IsPresentable.exists_compact_detecting_fullSubcomplex {C : SSet.{u}} [Quasicategory C]
    (hC : IsPresentable.{w} C) {P : Set (C _⦋0⦌)}
    (hL : ∃ L, IsLeftAdjoint L (fullSubcomplex C P).ι)
    (hι : IsAccessibleFunctor.{w} (fullSubcomplex C P).ι) :
    ∃ (κ : Cardinal.{w}) (S : Set ((fullSubcomplex C P : SSet.{u}) _⦋0⦌)), κ.IsRegular ∧
      Small.{w} S ∧ (∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s) ∧ DetectsInvertible S := by
  let Cq : SSet.QCat.{u} := ⟨C, inferInstance⟩
  obtain ⟨L, hL⟩ := hL
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (C := Cq) (D := fullQCat Cq P)
    (F := ObjectProperty.homMk L) (G := fullQCatι Cq P) hL
  obtain ⟨κ₀, hκ₀, hι⟩ := hι
  obtain ⟨κ, S, hκ, hS, hScpt, hgen⟩ := hC.2.2
  have hτ : (max κ κ₀).IsRegular := by
    rcases le_total κ κ₀ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  refine ⟨max κ κ₀, L.app _ '' S, hτ, inferInstance, ?_, DetectsInvertible.of_generates fun z => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact adj.isCardinalCompact_app (fun K hK p c hf hc => hι K hK p c
      (isCardinalFiltered_of_le (le_max_right _ _) hf) hc) fun K hK p c hf hc =>
      hScpt s hs K hK p c (isCardinalFiltered_of_le (le_max_left _ _) hf) hc
  · obtain ⟨K, -, p, c, -, hpS, hc, hx⟩ := hgen z.1
    have hh := isColimitCocone_of_sset hc
    rw [hx] at hh
    obtain ⟨h', hp', hh'⟩ := adj.exists_isColimitCocone_map_fullQCat (z := z) hh
    refine ⟨K, h', hh', fun k => ⟨p.app _ k, hpS k, ?_⟩⟩
    exact congrArg (fun φ : K ⟶ _ => φ.app _ k) (Eq.symm (hp'.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L) (ι₀_coconeCylinder c)))))

/-- A cocomplete locally small quasicategory with a small set of compact objects that detect
invertible edges is presentable. -/
theorem isPresentable_of_generators {C : SSet.{u}} [Quasicategory C]
    (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f)
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s) (hdet : DetectsInvertible S) :
    IsPresentable.{w} C := by
  obtain ⟨G, hGsmall, -, hG, -, hgen⟩ := exists_filteredGenerators hC hloc hκ S hS hdet
  refine ⟨hC, hloc, κ, G, hκ, hGsmall, hG, fun x => ?_⟩
  obtain ⟨K, hK, h, hf, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hf, hk, hh.sset, ha⟩

/-- A full subcategory of a presentable quasicategory whose inclusion is accessible and has a
left adjoint is presentable. -/
theorem IsPresentable.fullSubcomplex_of_isLeftAdjoint {C : SSet.{u}} [Quasicategory C]
    (hC : IsPresentable.{w} C) {P : Set (C _⦋0⦌)}
    (hL : ∃ L, IsLeftAdjoint L (fullSubcomplex C P).ι)
    (hι : IsAccessibleFunctor.{w} (fullSubcomplex C P).ι) :
    IsPresentable.{w} (fullSubcomplex C P : SSet.{u}) := by
  obtain ⟨κ, S, hκ, hS, hScpt, hdet⟩ := hC.exists_compact_detecting_fullSubcomplex hL hι
  obtain ⟨L, hL⟩ := hL
  refine isPresentable_of_generators (fun K hK p => ?_)
    (exists_small_homSpace_fullSubcomplex hC.2.1) hκ S hScpt hdet
  obtain ⟨h, x, hp, hh⟩ :=
    hasColimitsOfShape_of_isLeftAdjoint_ι hL (hasColimitsOfShape_of_isCocomplete hC.1 hK) p
  obtain ⟨c, rfl, rfl⟩ := exists_coconeCylinder_eq h x hp hh.1
  exact ⟨c, hh.sset⟩

end InfinityCat
