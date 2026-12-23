/-
The objects of a full subcategory over an object: slice and fat slice.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CoconesOverValues
import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceSifted
import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Published2.InfinityCat.FullSlice

/-!
# The objects of a full subcategory over an object

The official `Published2.fullSlice D t` is the part over `D` of the fat slice over `t`.  The proofs
use the part over `D` of the slice `SSet.overVertex x` over a vertex `x`.  In an ∞-category the two
are equivalent over `D`, for every simplicial subset `D` that is an ∞-category and every vertex.

## Main results

* `Published2.Links.Quasicategory.exists_isEquivalenceOver_fullSlice`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.altSliceOver

namespace Published2.Links.Quasicategory

variable {C : SSet.{u}}

/-- Maps of right fibrations over `C` that are homotopic over `C` restrict, over a simplicial
subset that is an ∞-category, to maps that are naturally equivalent over it. -/
theorem areNaturallyEquivalentOver_mapOn (D : C.Subcomplex) [Quasicategory (D : SSet.{u})]
    {A B : SSet.{u}} {α : A ⟶ C} {β : B ⟶ C} (hβ : IsRightFibration_o β) {f g : A ⟶ B}
    (hf : f ≫ β = α) (hg : g ≫ β = α) (h : IsHomotopicOver β f g) :
    AreNaturallyEquivalentOver (D.fromPreimage β) (mapOn D f hf) (mapOn D g hg) := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  rw [hf] at hH
  have hD : IsRightFibration_o (D.fromPreimage β) := hβ.fromPreimage D
  have := hD.innerFibration
  have : Quasicategory (D.preimage β : SSet.{u}) := quasicategory_of_innerFibration (D.fromPreimage β)
  let K : (D.preimage α : SSet.{u}) ⊗ Δ[1] ⟶ (D.preimage β : SSet.{u}) :=
    Subcomplex.lift ((D.preimage α).ι ▷ Δ[1] ≫ H) (by
      rintro m _ ⟨⟨a, t⟩, rfl⟩
      exact mem_preimage_of_over D hH (a := ((a.1, t) : (A ⊗ Δ[1]).obj m)) a.2)
  have hK : K ≫ (D.preimage β).ι = (D.preimage α).ι ▷ Δ[1] ≫ H := Subcomplex.lift_ι _ _
  have h₀ : ι₀ ≫ K = mapOn D (ι₀ ≫ H) hf := (cancel_mono (D.preimage β).ι).1 (by
    rw [Category.assoc, hK, ι₀_comp_assoc, mapOn_ι])
  have h₁ : ι₁ ≫ K = mapOn D (ι₁ ≫ H) hg := (cancel_mono (D.preimage β).ι).1 (by
    rw [Category.assoc, hK, ι₁_comp_assoc, mapOn_ι])
  have hq : K ≫ D.fromPreimage β = fst _ _ ≫ mapOn D (ι₀ ≫ H) hf ≫ D.fromPreimage β :=
    (cancel_mono D.ι).1 (by
      rw [mapOn_fromPreimage, Category.assoc, Subcomplex.fromPreimage_ι, ← Category.assoc, hK,
        Category.assoc, hH, whiskerRight_fst_assoc, Category.assoc, Subcomplex.fromPreimage_ι])
  refine areNaturallyEquivalentOver_of_transformation K h₀ h₁ hq fun k ↦
    (Export.Higher.isInvertibleEdge_iff _).2 (hD.isEquivalenceEdge_of_map _ ?_)
  refine isEquivalenceEdge_of_edge_eq
    (e := Edge.mk' ((D : SSet.{u}).σ 0 ((mapOn D (ι₀ ≫ H) hf ≫ D.fromPreimage β).app _ k))) ?_
    (isEquivalenceEdge_σ _)
  exact (app_component_eq hq k).symm

/-- The comparison of the slice and the fat slice over a vertex of an ∞-category is an equivalence
over every simplicial subset that is an ∞-category. -/
theorem isEquivalenceOver_ofSlimOn [Quasicategory C] (D : C.Subcomplex)
    [Quasicategory (D : SSet.{u})] (x : C _⦋0⦌) :
    IsEquivalenceOver (D.fromPreimage (overVertex.forget x))
      (D.fromPreimage (forget (yonedaEquiv.symm x))) (ofSlimOn x D) := by
  obtain ⟨ψ, d, hψ, hS, hd, hd'⟩ := exists_inverse_ofSlim x
  have hr := isRightFibration_altSliceOver_forget x
  have hs := isRightFibration_overVertex_forget x
  have := (hr.fromPreimage D).innerFibration
  have : Quasicategory (D.preimage (forget (yonedaEquiv.symm x)) : SSet.{u}) :=
    quasicategory_of_innerFibration (D.fromPreimage _)
  have := (hs.fromPreimage D).innerFibration
  have : Quasicategory (D.preimage (overVertex.forget x) : SSet.{u}) :=
    quasicategory_of_innerFibration (D.fromPreimage _)
  have hdπ : d ≫ forget (yonedaEquiv.symm x) = forget (yonedaEquiv.symm x) := by
    obtain ⟨H, -, rfl, hH⟩ := hd'
    rw [Category.assoc, hH, ι₁_fst_assoc, Category.id_comp]
  refine ⟨mapOn_fromPreimage D _ (ofSlim_forget x), mapOn D ψ hψ, mapOn_fromPreimage D ψ hψ,
    LanglandsSpectral.areNaturallyEquivalentOver_symm ?_,
    LanglandsSpectral.areNaturallyEquivalentOver_trans (G := mapOn D d hdπ) ?_
      (LanglandsSpectral.areNaturallyEquivalentOver_symm ?_)⟩
  · exact areNaturallyEquivalentOver_mapOn D hs
      (by rw [Category.assoc, hψ, ofSlim_forget]) (Category.id_comp _) hS
  · exact areNaturallyEquivalentOver_mapOn D hr
      (by rw [Category.assoc, ofSlim_forget, hψ]) hdπ hd
  · exact areNaturallyEquivalentOver_mapOn D hr (Category.id_comp _) hdπ hd'

/-- Let `C` be an ∞-category, `D` a simplicial subset that is an ∞-category and `x` an object of
`C`.  The part over `D` of the slice over `x` and the ∞-category `Published2.fullSlice D x` of
objects of `D` over `x` are equivalent over `D`. -/
theorem exists_isEquivalenceOver_fullSlice [Quasicategory C] (D : C.Subcomplex)
    [Quasicategory (D : SSet.{u})] (x : C _⦋0⦌) :
    ∃ e : (D.preimage (overVertex.forget x) : SSet.{u}) ⟶
        (fullSlice D (yonedaEquiv.symm x) : SSet.{u}),
      IsEquivalenceOver (D.fromPreimage _) (D.fromPreimage _) e :=
  ⟨ofSlimOn x D, isEquivalenceOver_ofSlimOn D x⟩

end Published2.Links.Quasicategory
