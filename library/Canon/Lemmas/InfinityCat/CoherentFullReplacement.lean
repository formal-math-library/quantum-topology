import Canon.Lemmas.InfinityCat.CoherentNerveInclusion
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.CoherentReplacement
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Replacing the objects of a full part of a coherent nerve

The part of a coherent nerve on the objects with a property is the coherent nerve of a full
subcategory.  So its objects can be replaced as soon as every object with the property has a
morphism `u a : O a ⟶ a` such that composition with it is bijective on the simplices of the mapping
objects out of the `O b`.

## Main definitions and results

* `CoherentNerve.fullPart P`: the part on the objects with the property `P`.
* `CoherentNerve.exists_replacement`: the homotopy from the replacement to the identity.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (P : ObjectProperty C)

/-- The part of the coherent nerve on the objects with a property. -/
def fullPart : (SimplicialNerve C).Subcomplex :=
  InfinityCat.fullSubcomplex _ {S | P (EnrichedFunctor.obj S ⟨⟨0⟩⟩)}

/-- A simplex on objects with the property is one of the full subcategory. -/
noncomputable def ofFullPart :
    (fullPart P : SSet.{max u v}) ⟶ SimplicialNerve P.FullSubcategory where
  app d := ↾fun S =>
    { obj := fun i => ⟨EnrichedFunctor.obj S.1 i,
        S.2 (SimplexCategory.const ⦋0⦌ d.unop i.as.down)⟩
      map := fun i j => EnrichedFunctor.map S.1 i j
      map_id := fun i => EnrichedFunctor.map_id S.1 i
      map_comp := fun i j k => EnrichedFunctor.map_comp S.1 i j k }
  naturality _ _ _ := rfl

/-- A simplex of the full subcategory is one on objects with the property. -/
noncomputable def toFullPart :
    SimplicialNerve P.FullSubcategory ⟶ (fullPart P : SSet.{max u v}) :=
  Subcomplex.lift (mapOfEnriched (fullInclusion P)) (InfinityCat.range_le_fullSubcomplex _
    fun S => (EnrichedFunctor.obj (show EnrichedFunctor SSet.{v} _ P.FullSubcategory from S)
      ⟨⟨0⟩⟩).property)

theorem ofFullPart_toFullPart : ofFullPart P ≫ toFullPart P = 𝟙 _ := by
  ext d S
  exact Subtype.ext (EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
    (Category.comp_id _).trans (Category.comp_id _))

variable {P}

/-- **Replacement of objects.**  There is a homotopy to the identity of the part of the coherent
nerve on the objects `a` with a property, from a map with the values `O a`, whose edge at each
vertex is that of `u a`. -/
theorem exists_replacement {O : P.FullSubcategory → P.FullSubcategory} {u : ∀ a, O a ⟶ a}
    (h : ∀ (a b : P.FullSubcategory) (d : SimplexCategoryᵒᵖ) (z : (sHom (O a) b).obj d),
      ∃! y : (sHom (O a) (O b)).obj d, sComp y (constSimplex (u b) d) = z) :
    ∃ H : (fullPart P : SSet.{max u v}) ⊗ Δ[1] ⟶ (fullPart P : SSet.{max u v}), ι₁ ≫ H = 𝟙 _ ∧
      ∀ (v : (fullPart P : SSet.{max u v}) _⦋0⦌) (hv : P (EnrichedFunctor.obj v.1 ⟨⟨0⟩⟩)),
        EnrichedFunctor.obj ((ι₀ ≫ H).app (op ⦋0⦌) v).1 ⟨⟨0⟩⟩ = (O ⟨_, hv⟩).obj ∧
        (H.app (op ⦋1⦌) ((fullPart P : SSet.{max u v}).σ 0 v, stdSimplex.objMk₁ 1)).1 =
          (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (u ⟨_, hv⟩).hom) := by
  refine ⟨ofFullPart P ▷ Δ[1] ≫ replacement h ≫ toFullPart P, ?_, fun v hv => ⟨rfl, ?_⟩⟩
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_comp_replacement, Category.id_comp,
      ofFullPart_toFullPart]
  · refine (congrArg ((mapOfEnriched (fullInclusion P)).app (op ⦋1⦌))
      (replacement_app_edge h ((ofFullPart P).app (op ⦋0⦌) v))).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ofNerve_comp_mapOfEnriched (fullInclusion P)) (op ⦋1⦌)) _).trans ?_
    refine congrArg ((ofNerve C).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
    exact (underlying_fullInclusion P _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end CoherentNerve
