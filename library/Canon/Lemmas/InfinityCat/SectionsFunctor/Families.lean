import Canon.InfinityCat.CatInfty
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.MarkedFamilies
import Canon.Lemmas.InfinityCat.SectionsFunctor.MappingKan

/-!
# Marked families as a simplicial functor of their shape

For a coCartesian fibration `q : X ⟶ S ⊗ T` and a vertex `v` of `T`, the marked families of a
shape `C` in the fibres of `q` over `S` at `v` form a left fibration over `S`.  Precomposition
makes it a contravariant simplicial functor of the infinity-category `C`: invertible natural
transformations keep the families marked, as their components go to coCartesian edges.

## Main definitions

* `InfinityCat.SectionsFunctor.familiesFunctor`: the functor.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SimplicialCategory (sHom sHomComp)

noncomputable section

namespace InfinityCat.SectionsFunctor

variable {S T X : SSet.{w}} [Quasicategory (S ⊗ T)] (q : X ⟶ S ⊗ T)
  (v : T _⦋0⦌)

/-- The base at the vertex `v`. -/
abbrev baseAt : S ⟶ S ⊗ T :=
  lift (𝟙 S) (SSet.const v)

/-- The marked families of shape `C` at `v`. -/
abbrev familiesAt (C : SSet.{w}) : ((ihom C).obj X ⊗ S).Subcomplex :=
  markedFamilies q (baseAt v) C

/-- Precomposition of families with simplices of maps of shapes, before restriction. -/
def familiesAction (C D : CatObj.{w}) :
    (familiesAt q v D.carrier : SSet.{w}) ⊗ (CatObj.mappingSpace C D : SSet.{w}) ⟶
      (ihom C.carrier).obj X ⊗ S :=
  lift ((((familiesAt q v D.carrier).ι ≫ fst _ _) ⊗ₘ (CatObj.mappingSpace C D).ι) ≫
      (β_ _ _).hom ≫ sHomComp _ _ X)
    (fst _ _ ≫ markedFamiliesProj q (baseAt v) D.carrier)

variable {q}

/-- Precomposition with invertible transformations keeps families marked. -/
theorem range_familiesAction_le (hq : IsCoCartesianFibration q) (C D : CatObj.{w}) :
    Subcomplex.range (familiesAction q v C D) ≤ familiesAt q v C.carrier := by
  have := Straightening.kanComplex_mappingSpace C D
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  have hm : Subcomplex.range (familiesAction q v C D ≫ fst _ _) ≤
      markedHom q (∅ : Set (C.carrier _⦋1⦌)) := by
    refine (range_le_markedHom_iff q _ _).2 ?_
    rintro ⟨b, em, eh⟩ (h | ⟨-, c, rfl⟩)
    · exact absurd h.1 (Set.notMem_empty _)
    -- the edge is the composite of a marked one and the image of an invertible one
    let G : D.carrier ⊗ (familiesAt q v D.carrier : SSet.{w}) ⟶ X := markedFamiliesMap (𝟙 _)
    let ev : (CatObj.mappingSpace C D : SSet.{w}) ⟶ D.carrier :=
      lift (SSet.const c) (𝟙 _) ≫ MonoidalClosed.uncurry
        (show (CatObj.mappingSpace C D : SSet.{w}) ⟶ (ihom C.carrier).obj D.carrier from
          (CatObj.mappingSpace C D).ι)
    let a : D.carrier _⦋1⦌ := ev.app _ eh
    have ha : D.carrier.IsInvertibleEdge a :=
      (isInvertibleEdge_iff_edge _).1
        ((isInvertibleEdge_of_kanComplex (Edge.mk' eh)).map ev)
    let m₁ := (familiesAt q v D.carrier : SSet.{w}).δ 0 em
    let t : X _⦋2⦌ := G.app _ (D.carrier.σ 0 a, (familiesAt q v D.carrier : SSet.{w}).σ 1 em)
    have h₂ : X.δ 2 t = G.app _ (D.carrier.σ 0 (D.carrier.δ 1 a), em) :=
      (δ_naturality_apply G 2 _).symm.trans (congrArg _
        (Prod.ext (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) a :)
          (δ_comp_σ_succ_apply (i := 1) em :)))
    have h₀ : X.δ 0 t = G.app _ (a, (familiesAt q v D.carrier : SSet.{w}).σ 0 m₁) :=
      (δ_naturality_apply G 0 _).symm.trans (congrArg _
        (Prod.ext (δ_comp_σ_self_apply (i := 0) a :)
          (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl em :)))
    have h₁ : X.δ 1 t = G.app _ (a, em) :=
      (δ_naturality_apply G 1 _).symm.trans (congrArg _
        (Prod.ext (δ_comp_σ_succ_apply (i := 0) a :) (δ_comp_σ_self_apply (i := 1) em :)))
    have k := IsCoCartesianEdge.long_of_triangle hq.1 t
      (h₂.symm ▸ isCoCartesianEdge_markedFamiliesMap (𝟙 _) (D.carrier.δ 1 a) em)
      (h₀.symm ▸ by
        let G₁ : D.carrier ⟶ X := lift (𝟙 _) (SSet.const m₁) ≫ G
        have hG : G₁.app _ a = G.app _ (a, (familiesAt q v D.carrier : SSet.{w}).σ 0 m₁) :=
          congrArg (fun w => G.app _ w) (lift_id_const_app_one m₁ a)
        exact hG ▸ isCoCartesianEdge_of_isInvertibleEdge hq.1 ((Edge.mk' a).map G₁)
          ((isInvertibleEdge_iff_edge _).1
            (((isInvertibleEdge_iff_edge (Edge.mk' a)).2 ha).map G₁)))
    rw [h₁] at k
    refine (congrArg (IsCoCartesianEdge q) ?_).mp k
    change G.app _ ((MonoidalClosed.uncurry
      (show (CatObj.mappingSpace C D : SSet.{w}) ⟶ (ihom C.carrier).obj D.carrier from
        (CatObj.mappingSpace C D).ι)).app _
      ((SSet.const c : (CatObj.mappingSpace C D : SSet.{w}) ⟶ C.carrier).app _ eh, eh), em) = _
    rw [const_app_one]
    rfl
  rintro d _ ⟨x, rfl⟩
  refine ⟨hm d ⟨x, rfl⟩, ?_⟩
  apply Functor.functorHom_ext
  intro m f
  ext c
  have h := congrArg (fun b => Functor.HomObj.app b m f) x.1.2.2
  exact ConcreteCategory.congr_hom h
    ((Functor.HomObj.app x.2.1 m f) c)

/-- Precomposition of families. -/
def familiesPrecomp (hq : IsCoCartesianFibration q) (C D : CatObj.{w}) :
    (familiesAt q v D.carrier : SSet.{w}) ⊗ (CatObj.mappingSpace C D : SSet.{w}) ⟶
      (familiesAt q v C.carrier : SSet.{w}) :=
  Subcomplex.lift (familiesAction q v C D) (range_familiesAction_le v hq C D)

/-- The left fibration of families of one shape. -/
abbrev familiesObj (hq : IsCoCartesianFibration q) (C : CatObj.{w}) : LFib S :=
  ⟨Over.mk (markedFamiliesProj q (baseAt v) C.carrier),
    leftFibrations_markedFamiliesProj hq (baseAt v) C.carrier⟩

/-- Precomposition as a map to the maps over the base. -/
def familiesMap (hq : IsCoCartesianFibration q) (C D : CatObj.{w}) :
    (CatObj.mappingSpace C D : SSet.{w}) ⟶
      overSHom (familiesObj v hq D).obj (familiesObj v hq C).obj :=
  Subfunctor.lift (show (CatObj.mappingSpace C D : SSet.{w}) ⟶
      sHom (familiesAt q v D.carrier : SSet.{w}) (familiesAt q v C.carrier : SSet.{w}) from
        MonoidalClosed.curry (familiesPrecomp v hq C D)) (by
    rintro d _ ⟨x, rfl⟩ m f
    rfl)

/-- Marked families as a simplicial functor of their shape. -/
def familiesFunctor (hq : IsCoCartesianFibration q) :
    EnrichedFunctor SSet.{w} CatObj.{w} (LFib S)ᵒᵖ where
  obj C := op (familiesObj v hq C)
  map C D := familiesMap v hq C D
  map_id C := by
    apply (SSet.unitHomEquiv _).injective
    apply Subtype.ext
    apply Functor.functorHom_ext
    intro m f
    ext s
    refine Subtype.ext (Prod.ext ?_ rfl)
    apply Functor.functorHom_ext
    intro m' f'
    ext z
    rfl
  map_comp C D E := by
    ext d ⟨x, y⟩
    apply Subtype.ext
    apply Functor.functorHom_ext
    intro m f
    ext s
    refine Subtype.ext (Prod.ext ?_ rfl)
    apply Functor.functorHom_ext
    intro m' f'
    ext z
    rfl

end InfinityCat.SectionsFunctor
