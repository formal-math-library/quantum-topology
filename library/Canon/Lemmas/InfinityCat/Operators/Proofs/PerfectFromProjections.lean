import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.DualisableDetecting
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.InfinityCat.Operators.UnitMap

/-!
# Compact generation from two dualisably generated factors

Let `P : A ⟶ W` and `Q : B ⟶ W` be symmetric monoidal functors into a cocomplete stable tensor
category, let `P` have a right adjoint preserving small colimits and let the unit of `A` be
compact.  If small families of dualisable objects of `A` and `B` have tensor products of images
detecting zero objects in `W`, then `W` is compactly generated and its compact objects are the
dualisable ones (Ben-Zvi, Francis and Nadler, proof of Proposition 3.24).

## Main results

* `InfinityCat.Operators.exists_adjunction_homotopyColours`: adjunctions of monoidal homotopy
  categories.
* `InfinityCat.Operators.compactlyGenerated_of_projections`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet
open scoped Cardinal

namespace InfinityCat.Operators

open SymmetricMonoidalInfinityCategory

section Adjunction

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  (hF : IsSymMonFunctor C.proj D.proj F)

/-- An adjunction of underlying infinity-categories gives one of monoidal homotopy categories,
whose right adjoint is the given one under the comparisons. -/
theorem exists_adjunction_homotopyColours {hC₀ : Quasicategory (underlyingSSet C)}
    {hD₀ : Quasicategory (underlyingSSet D)}
    {G : (⟨_, hD₀⟩ : SSet.QCat.{u}) ⟶ ⟨_, hC₀⟩}
    (adj : InfinityCat.Adjunction (C := ⟨_, hC₀⟩) (D := ⟨_, hD₀⟩)
      (ObjectProperty.homMk (InfinityCat.underlyingMap F hF.1)) G) :
    ∃ r, Nonempty (homotopyColours hF ⊣ r) ∧
      Nonempty (underlyingToColours D ⋙ r ≅
        (hoFunctor.map G.hom).toFunctor ⋙ underlyingToColours C) := by
  have := isEquivalence_underlyingToColours C
  have := isEquivalence_underlyingToColours D
  let LC := underlyingToColours C
  let LD := underlyingToColours D
  let l := (hoFunctor.map (InfinityCat.underlyingMap F hF.1)).toFunctor
  let r₀ := (hoFunctor.map G.hom).toFunctor
  let a : l ⊣ r₀ := adj.homotopyCategoryAdjunction
  let e : LC.inv ⋙ l ⋙ LD ≅ homotopyColours hF :=
    Functor.isoWhiskerLeft LC.inv (underlyingColoursIso hF) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight LC.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  exact ⟨_, ⟨(LC.asEquivalence.symm.toAdjunction.comp
    (a.comp LD.asEquivalence.toAdjunction)).ofNatIsoLeft e⟩,
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight LD.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _) _⟩⟩

end Adjunction

variable {A B W : SymmetricMonoidalInfinityCategory.{u + 1}}
  {p : A.total ⟶ W.total} (hp : IsSymMonFunctor A.proj W.proj p)
  {q : B.total ⟶ W.total} (hq : IsSymMonFunctor B.proj W.proj q)

/-- **Compact generation from two projections.** -/
theorem compactlyGenerated_of_projections
    (hst : SSet.IsStableCategory (underlyingSSet W))
    (hco : SSet.IsCocomplete.{u} (underlyingSSet W))
    (hT : ∀ T, W.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T)
    {hA₀ : Quasicategory (underlyingSSet A)} {hW₀ : Quasicategory (underlyingSSet W)}
    {G : (⟨_, hW₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hA₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (InfinityCat.underlyingMap p hp.1)) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    (hA : IsCompactlyGenerated.{u} (underlyingSSet A))
    (hu : ∀ z, A.IsUnitObject z → SSet.IsCardinalCompact.{u} ℵ₀ z)
    {ι κ : Type u} (m : ι → Colours (isOperatorCategory_homotopyIndex A))
    (n : κ → Colours (isOperatorCategory_homotopyIndex B))
    (hm : ∀ i, ∃ d, Nonempty (ExactPairing (m i) d))
    (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hdet : ∀ Z, (∀ i j, Subsingleton
      ((homotopyColours hp).obj (m i) ⊗ (homotopyColours hq).obj (n j) ⟶ Z)) → Limits.IsZero Z) :
    IsCompactlyGenerated.{u} (underlyingSSet W) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable W.proj x := by
  let P := homotopyColours hp
  let Q := homotopyColours hq
  refine compactlyGenerated_of_dualisable_detecting hst hco hT (fun z hz => ?_)
    (fun x : ι × κ => P.obj (m x.1) ⊗ Q.obj (n x.2)) (fun x => ?_) (fun x Z => ?_)
    fun Z hZ => hdet Z fun i j => hZ (i, j)
  · obtain ⟨zA, hzA⟩ := exists_unitObject A
    obtain ⟨i⟩ := nonempty_iso_app_of_isUnitObject (C := A) (D := W) hp hzA hz
    have hc := adj.isCardinalCompact_app (κ := ℵ₀) (fun K hK c₀ c _ hc => by
      rw [mapsToColimit_iff_isColimitCocone]
      exact (preservesSmallColimits_iff _).1 hG K hK _ _ (isColimitCocone_of_sset hc)) (hu zA hzA)
    exact isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩ hc
  · obtain ⟨d, ⟨_⟩⟩ := hm x.1
    obtain ⟨d', ⟨_⟩⟩ := hn x.2
    let _ := Functor.Monoidal.mapExactPairing P (m x.1) d
    let _ := Functor.Monoidal.mapExactPairing Q (n x.2) d'
    exact ⟨Q.obj d' ⊗ P.obj d, ⟨inferInstance⟩⟩
  · obtain ⟨d', ⟨_⟩⟩ := hn x.2
    let _ := Functor.Monoidal.mapExactPairing Q (n x.2) d'
    obtain ⟨r, ⟨a⟩, -⟩ := exists_adjunction_homotopyColours hp adj
    have : Quasicategory (underlyingSSet A) := hA₀
    have : LocallySmall.{u} (hoFunctor.obj (underlyingSSet A)) := locallySmall_hoFunctor hA.2.2.1
    have := isEquivalence_underlyingToColours A
    have : LocallySmall.{u} (Colours (isOperatorCategory_homotopyIndex A)) :=
      ⟨fun a b => @small_map _ _ (LocallySmall.hom_small (C := hoFunctor.obj _) _ _)
        (Functor.FullyFaithful.ofFullyFaithful (underlyingToColours A).inv).homEquiv⟩
    exact small_map ((tensorRightHomEquiv (P.obj (m x.1)) (Q.obj (n x.2)) (Q.obj d') Z).trans
      (a.homEquiv _ _))

end InfinityCat.Operators
