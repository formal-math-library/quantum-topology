import Canon.Lemmas.SatakeTheory.Tori.Orbit.FibreValues

/-!
# Values of maps to a family of sections

A map to the family of sections along `t : T ⟶ S` has values at maps to `T`.  Equivalent maps over
`S` have equivalent values over `T`, and the values of a map that is given by its values are these.

## Main results

* `SatakeTheory.SectionFamily.areNaturallyEquivalentOver_valueMap`
* `SatakeTheory.SectionFamily.exists_comp_eq_valueMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory.SectionFamily

variable {S T E A K : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T}

/-- Naturally equivalent maps to a family of sections have naturally equivalent values. -/
theorem areNaturallyEquivalentOver_valueMap (hp : InnerFibration p)
    {f f' : A ⟶ SatakeTheory.sectionFamily t p} (h : AreNaturallyEquivalentOver (proj t p) f f')
    (y : A ⟶ T) (hy : f ≫ proj t p = y ≫ t) (hy' : f' ≫ proj t p = y ≫ t) :
    AreNaturallyEquivalentOver p (valueMap f y hy) (valueMap f' y hy') := by
  obtain ⟨-, H, rfl, rfl, hq, hH⟩ := h
  have hK : H ≫ proj t p = (fst _ _ ≫ y) ≫ t := by
    rw [hq, hy, Category.assoc]
  refine ⟨hp, valueMap H (fst _ _ ≫ y) hK, rfl, rfl, ?_, fun k => ?_⟩
  · rw [valueMap_comp, valueMap_comp]
  · obtain ⟨e, he, hi⟩ := hH k
    rw [valueMap_comp]
    let a : (fibre t (((ι₀ ≫ H) ≫ proj t p).app _ k) : SSet.{u}) _⦋0⦌ :=
      ⟨y.app _ k, (vertex_mem_fibre_iff _ _ _).2
        (ConcreteCategory.congr_hom (NatTrans.congr_app hy (op ⦋0⦌)) k).symm⟩
    refine ⟨(fibreValue a).app _ e, ?_, isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' e).map (fibreValue a)) rfl (hi.map (fibreValue a))⟩
    have h₁ := (NatTrans.naturality_apply y (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k).symm
    have h₂ := app_eq_of_comp_eq hK (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u}))))
    exact eval_congr he h₁ ((congrArg (t.app _) h₁).trans
      (h₂.trans (congrArg ((proj t p).app _) he.symm))) h₂

/-- The values of a map that is given by its values. -/
theorem exists_comp_eq_valueMap {σ : K ⟶ S} {g : (matchedPairs σ t : SSet.{u}) ⟶ E}
    (hg : g ≫ p = (matchedPairs σ t).ι ≫ snd _ _) (f : A ⟶ K) (y : A ⟶ T)
    (h : (f ≫ lift g hg) ≫ proj t p = y ≫ t) :
    ∃ c : A ⟶ (matchedPairs σ t : SSet.{u}), c ≫ (matchedPairs σ t).ι =
      CartesianMonoidalCategory.lift f y ∧ c ≫ g = valueMap (f ≫ lift g hg) y h := by
  have hz {n : SimplexCategoryᵒᵖ} (z : A.obj n) : σ.app n (f.app n z) = t.app n (y.app n z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h n) z
  refine ⟨Subcomplex.lift (CartesianMonoidalCategory.lift f y) (by rintro n _ ⟨z, rfl⟩; exact hz z),
    rfl, SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  exact (eval_lift g hg (f.app n z) (y.app n z) (hz z).symm (hz z)).symm

end SatakeTheory.SectionFamily
