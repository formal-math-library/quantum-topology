import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Mathlib.CategoryTheory.Types.Basic

/-!
# Automorphisms in the mapping spaces of `PrL`

An automorphism of a cocontinuous functor is an edge of the mapping space from the functor to
itself. The product of types with a two-element type is cocontinuous and has the exchange of the
two elements as an automorphism, so the mapping spaces of `PrL` are not homotopy discrete.

## Main results

* `FoundationalLemmas.PrL.preservesSmallColimits_nerveMap_of_leftAdjoint`
* `FoundationalLemmas.PrL.mapSimplex_nerveHomotopy_mem_mappingSpace`
* `FoundationalLemmas.PrL.exists_two_edges_mappingSpace_type`
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

noncomputable section

namespace FoundationalLemmas.PrL

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- The nerve of a left adjoint functor preserves small colimits. -/
theorem preservesSmallColimits_nerveMap_of_leftAdjoint {F : J ⥤ D} {G : D ⥤ J} (a : F ⊣ G) :
    PreservesSmallColimits.{w} (nerveMap F) :=
  preservesSmallColimits_of_adjunction (f := nerveQCatMap F) (g := nerveQCatMap G)
    { unit := nerveHomotopy a.unit
      counit := nerveHomotopy a.counit
      ι₀_unit := ι₀_nerveHomotopy _
      ι₁_unit := ι₁_nerveHomotopy _
      ι₀_counit := ι₀_nerveHomotopy _
      ι₁_counit := ι₁_nerveHomotopy _
      left_triangle := (exists_prisms_of_adjunction a).1
      right_triangle := (exists_prisms_of_adjunction a).2 }

/-- The edge of a natural isomorphism out of a cocontinuous map lies in the mapping space. -/
theorem mapSimplex_nerveHomotopy_mem_mappingSpace
    (hJ : InfinityCat.IsPresentable.{w} (nerve J)) (hD : InfinityCat.IsPresentable.{w} (nerve D))
    {F F' : J ⥤ D} (α : F ⟶ F') [IsIso α] (hF : PreservesSmallColimits.{w} (nerveMap F)) :
    mapSimplex (nerveHomotopy α) ∈ (PresentableObj.mappingSpace
      (⟨nerve J, inferInstance, hJ⟩ : PresentableObj.{w, max u v})
      (⟨nerve D, inferInstance, hD⟩ : PresentableObj.{w, max u v})).obj (op ⦋1⦌) := by
  refine mem_mappingSpace_iff_exists.2 ⟨fun e => ?_, SimplexCategory.δ 1, ?_⟩
  · rcases eq_or_ne e (𝟙 _) with rfl | he
    · exact isInvertibleEdge_of_edge_eq
        (ConcreteCategory.congr_hom ((sHom (nerve J) (nerve D)).map_id (op ⦋1⦌)) _).symm
        (isInvertibleEdge_mapSimplex_nerveHomotopy α)
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 2, e = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i := by
        refine ⟨e.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))⟩
        have h01 : e.toOrderHom 0 = e.toOrderHom 1 := by
          by_contra h
          refine he (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
          have hle : e.toOrderHom 0 ≤ e.toOrderHom 1 := e.toOrderHom.monotone (Fin.zero_le _)
          have hlt := lt_of_le_of_ne hle h
          rw [Fin.lt_def] at hlt
          have b₀ : (e.toOrderHom 0 : ℕ) < 2 := (e.toOrderHom 0).isLt
          have b₁ : (e.toOrderHom 1 : ℕ) < 2 := (e.toOrderHom 1).isLt
          fin_cases k <;> refine Fin.ext ?_
          · change (e.toOrderHom 0 : ℕ) = 0
            omega
          · change (e.toOrderHom 1 : ℕ) = 1
            omega
        fin_cases k
        · rfl
        · exact h01.symm
      refine isInvertibleEdge_of_edge_eq (f := Edge.id ((sHom (nerve J) (nerve D)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (mapSimplex (nerveHomotopy α)))) ?_
        (isInvertibleEdge_id _)
      exact (ConcreteCategory.congr_hom ((sHom (nerve J) (nerve D)).map_comp _ _) _).symm
  · change PreservesSmallColimits.{w} ((homEquiv' _ _).symm
      ((sHom (nerve J) (nerve D)).δ 1 (mapSimplex (nerveHomotopy α))))
    rwa [show (sHom (nerve J) (nerve D)).δ 1 (mapSimplex (nerveHomotopy α)) = _ from
      (δ_one_mapSimplex _).trans (congrArg mapVertex (ι₀_nerveHomotopy α)),
      show mapVertex (nerveMap F) = homEquiv' (nerve J) (nerve D) (nerveMap F) from
        ((homEquiv' _ _).eq_symm_apply.1 (ihomVertexEquiv_mapVertex (nerveMap F)).symm).symm,
      Equiv.symm_apply_apply]

/-- A natural transformation is determined by the simplex of maps that it gives. -/
theorem app_eq_of_mapSimplex_nerveHomotopy_eq {F F' : J ⥤ D} {α β : F ⟶ F'}
    (h : mapSimplex (nerveHomotopy α) = mapSimplex (nerveHomotopy β)) (j : J) :
    α.app j = β.app j := by
  have h₁ : nerveHomotopy α = nerveHomotopy β := mapSimplex_injective h
  have h₂ : ComposableArrows.mk₁ (α.app j) = ComposableArrows.mk₁ (β.app j) := by
    rw [← component_nerveHomotopy α j, ← component_nerveHomotopy β j, h₁]
  exact (Functor.congr_hom h₂ (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The product with a two-element type. -/
def twoTimes : Type u ⥤ Type u where
  obj X := ULift.{u} Bool × X
  map f := ↾fun p => (p.1, f p.2)

/-- The power with a two-element exponent. -/
def twoPower : Type u ⥤ Type u where
  obj X := ULift.{u} Bool → X
  map f := ↾fun g b => f (g b)

/-- The product with a two-element type is left adjoint to the power. -/
def twoTimesAdjunction : twoTimes.{u} ⊣ twoPower.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => ↾fun x b => f (b, x)
          invFun := fun g => ↾fun p => g p.2 p.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } }

/-- The exchange of the two elements, as an automorphism of the product with them. -/
def twoTimesSwap : twoTimes.{u} ⟶ twoTimes.{u} where
  app X := ↾fun p => (⟨!p.1.down⟩, p.2)

/-- The exchange is an involution, so an isomorphism. -/
instance : IsIso twoTimesSwap.{u} := by
  refine ⟨⟨twoTimesSwap, ?_, ?_⟩⟩ <;>
    · ext X ⟨⟨b⟩, x⟩
      cases b <;> rfl

/-- The exchange moves the first element at the point. -/
theorem twoTimesSwap_app_ne :
    twoTimesSwap.{u}.app PUnit.{u + 1} ≠ (𝟙 twoTimes.{u} : twoTimes.{u} ⟶ twoTimes).app PUnit := by
  intro h
  exact Bool.false_ne_true (congrArg (fun f : twoTimes.{u}.obj PUnit ⟶ twoTimes.{u}.obj PUnit =>
    (f (⟨true⟩, PUnit.unit)).1.down) h)

/-- Two automorphisms of a cocontinuous functor with different components give two edges of
the mapping space with the same ends. -/
theorem exists_two_edges_mappingSpace_of_app_ne (hJ : InfinityCat.IsPresentable.{w} (nerve J))
    (hD : InfinityCat.IsPresentable.{w} (nerve D)) {F : J ⥤ D} (α β : F ⟶ F) [IsIso α] [IsIso β]
    (hF : PreservesSmallColimits.{w} (nerveMap F)) (j : J) (hne : α.app j ≠ β.app j) :
    let X : PresentableObj.{w, max u v} := ⟨nerve J, inferInstance, hJ⟩
    let Y : PresentableObj.{w, max u v} := ⟨nerve D, inferInstance, hD⟩
    ∃ e e' : (sHom X.carrier Y.carrier) _⦋1⦌,
      e ∈ (PresentableObj.mappingSpace X Y).obj (op ⦋1⦌) ∧
      e' ∈ (PresentableObj.mappingSpace X Y).obj (op ⦋1⦌) ∧
      (sHom X.carrier Y.carrier).δ 1 e = (sHom X.carrier Y.carrier).δ 1 e' ∧
      (sHom X.carrier Y.carrier).δ 0 e = (sHom X.carrier Y.carrier).δ 0 e' ∧ e ≠ e' :=
  ⟨mapSimplex (nerveHomotopy α), mapSimplex (nerveHomotopy β),
    mapSimplex_nerveHomotopy_mem_mappingSpace hJ hD α hF,
    mapSimplex_nerveHomotopy_mem_mappingSpace hJ hD β hF,
    (δ_one_mapSimplex _).trans ((congrArg mapVertex ((ι₀_nerveHomotopy α).trans
      (ι₀_nerveHomotopy β).symm)).trans (δ_one_mapSimplex _).symm),
    (δ_zero_mapSimplex _).trans ((congrArg mapVertex ((ι₁_nerveHomotopy α).trans
      (ι₁_nerveHomotopy β).symm)).trans (δ_zero_mapSimplex _).symm),
    fun h => hne (app_eq_of_mapSimplex_nerveHomotopy_eq h j)⟩

/-- **The mapping spaces of `PrL` are not homotopy discrete.** In the nerve of the category of
types the product with two elements is cocontinuous, and its identity and the exchange of the two
elements give two edges of the mapping space from it to itself, with different components at the
point. -/
theorem exists_two_edges_mappingSpace_type (hT : InfinityCat.IsPresentable.{u} (nerve (Type u))) :
    let X : PresentableObj.{u, u + 1} := ⟨nerve (Type u), inferInstance, hT⟩
    ∃ e e' : (sHom X.carrier X.carrier) _⦋1⦌,
      e ∈ (PresentableObj.mappingSpace X X).obj (op ⦋1⦌) ∧
      e' ∈ (PresentableObj.mappingSpace X X).obj (op ⦋1⦌) ∧
      (sHom X.carrier X.carrier).δ 1 e = (sHom X.carrier X.carrier).δ 1 e' ∧
      (sHom X.carrier X.carrier).δ 0 e = (sHom X.carrier X.carrier).δ 0 e' ∧ e ≠ e' := by
  have hF : PreservesSmallColimits.{u} (nerveMap twoTimes.{u}) :=
    preservesSmallColimits_nerveMap_of_leftAdjoint twoTimesAdjunction
  exact exists_two_edges_mappingSpace_of_app_ne hT hT (𝟙 twoTimes) twoTimesSwap hF
    PUnit.{u + 1} twoTimesSwap_app_ne.symm

end FoundationalLemmas.PrL
