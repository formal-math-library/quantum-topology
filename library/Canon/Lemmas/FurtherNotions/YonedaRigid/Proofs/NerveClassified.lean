import Canon.Bridge.Proofs.InfinityCat.Presheaves.MapsOutUniversal
import Canon.Lemmas.FurtherNotions.YonedaRigid.Proofs.PointedCriterion
import Canon.Lemmas.FurtherNotions.YonedaRigid.TwistedCone

/-!
# The mapping-space functor of a fibrant simplicial category

For a simplicial category whose mapping objects are Kan complexes, the functor that takes two
objects to the space of maps between them is a mapping-space functor of its coherent nerve: it
classifies the left fibration of twisted arrows.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.11.

## Main results

* `FurtherNotions.YonedaRigid.isClassifiedBySpaces_homNerve`
-/

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open SimplicialCategory CoherentNerve InfinityCat InfinityFoundations
open InfinityCat.KanExtensions (isConstantAtZero_const)

noncomputable section

namespace FurtherNotions.YonedaRigid

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, KanComplex (sHom X Y)] (V : C)
  (Z : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y)

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- The values of the identity arrow of an object on all chains are identities. -/
theorem sigma_idArrow {m : SimplexCategory} {i j : ULift.{v} (Fin
    ((SimplexCategory.edgewise.obj m).len + 1))} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    let ρ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin
      ((SimplexCategory.edgewise.obj m).len + 1)))) C :=
        (edgewiseSubdivision.obj (SimplicialNerve C)).map (SimplexCategory.const m ⦋0⦌ 0).op
          (TwistedArrow.idArrow (vertexOf V))
    (⟨ρ.obj ⟨i⟩, ρ.obj ⟨j⟩, (ρ.map ⟨i⟩ ⟨j⟩).app d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨V, V, sId V d⟩ := by
  exact vertexOf_sigma V _ _ (Chains.push (SimplexCategory.const _ ⦋0⦌ 0).toOrderHom.uliftMap
    (Chains.push (SimplexCategory.edgewise.map (SimplexCategory.const m ⦋0⦌ 0)).toOrderHom.uliftMap
      s))

/-- The point of the identity of an object is the identity. -/
theorem lift_idArrow_twistedCone :
    lift (SSet.const (TwistedArrow.idArrow (vertexOf V))) (𝟙 Δ[1]) ≫ twistedCone C Z =
      BottomAction.nerveMap (constHom (mapsOutPoint V Z) Δ[1])
        (isConstantAtZero_const ((mapsOutFunctor V).obj V) (𝟙 _)) := by
  let k : (edgewiseSubdivision.obj (SimplicialNerve C)) _⦋0⦌ := TwistedArrow.idArrow (vertexOf V)
  let e : Δ[1] ⟶ edgewiseSubdivision.obj (SimplicialNerve C) ⊗ Δ[1] := lift (SSet.const k) (𝟙 _)
  refine (BottomAction.nerveMap_eq _ _ _ (fun d x hx => ?_) (fun d x hx => ?_)
    fun d x a b ha hb d' w => ?_).symm
  · refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
    exact (coneDiagram_sigma_zero (m := d.unop) Z (e.app d x).1 (mark (e.app d x)) w (hx j)).trans
      (vertexOf_sigma Z _ _
        (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)).symm
  · refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
    refine Eq.trans ?_ (coneDiagram_sigma_one (m := d.unop) Z (e.app d x).1 (mark (e.app d x)) w
      (hx i) (hx j)).symm
    refine (vertexOf_sigma ((mapsOutFunctor V).obj V) _ _
      (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)).trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun w w' : Σ X Y : C, (sHom X Y).obj d' =>
      (⟨homKan w.2.1 w'.1, homKan w.1 w'.2.1, twoSided w.2.2 w'.2.2⟩ :
        Σ A B : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
          (sHom A B).obj d')) (sigma_idArrow V (m := d.unop) (leftChain w))
      (sigma_idArrow V (m := d.unop) (rightChain w))).symm
    exact congrArg (fun z : (sHom (homKan V V) (homKan V V)).obj d' =>
      (⟨homKan V V, homKan V V, z⟩ :
        Σ A B : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
          (sHom A B).obj d')) (twoSided_id V V d').symm
  · refine (sigma_sComp_leg_const _ _ x ha hb w _).trans ?_
    refine Eq.trans ?_ (coneDiagram_sigma_zero_one (m := d.unop) Z (e.app d x).1 (mark (e.app d x))
      w ha hb).symm
    refine Eq.trans ?_ (congrArg (fun w : Σ X Y : C, (sHom X Y).obj d' =>
      (⟨Z, homKan w.1 w.2.1, SSet.pointSimplex (Z := Z.obj) w.2.2⟩ :
        Σ A B : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
          (sHom A B).obj d')) (sigma_idArrow V (m := d.unop)
            (foldChain (mark (e.app d x)) hb w))).symm
    refine congrArg (fun z : (sHom Z (homKan V V)).obj d' => (⟨Z, homKan V V, z⟩ :
        Σ A B : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
          (sHom A B).obj d')) ?_
    change constSimplex (mapsOutPoint V Z) d' = SSet.pointSimplex (sId V d')
    refine Functor.functorHom_ext fun c φ => ?_
    ext z
    exact ((congrArg ((sHom V V).map φ) (constSimplex_id V _).symm).trans
      ((map_constSimplex (𝟙 V) φ).trans (constSimplex_id V c))).symm

variable (C) in
/-- **The mapping-space functor of a fibrant simplicial category.**  The maps between two objects
classify the twisted arrows of the coherent nerve. -/
theorem isClassifiedBySpaces_homNerve :
    IsClassifiedBySpaces (SimplicialNerve C).twistedDiagonal (homNerve C) := by
  have : Quasicategory (SimplicialNerve C) := CoherentNerve.quasicategory_simplicialNerve
  have := KanNerveConstColimit.kanComplex_sHom.{v}
  have hpt : kanComplexNerve.point.{v} = vertexOf DiscretePoints.ptKan.{v} :=
    CoherentNerve.eq_vertexOf_obj _
  refine isClassifiedBySpaces_twistedDiagonal (homNerve C) (twistedCone C DiscretePoints.ptKan)
    ((ι₀_twistedCone _).trans (congrArg SSet.const hpt.symm)) (ι₁_twistedCone _) fun c η hη => ?_
  obtain ⟨V, hV⟩ := CoherentNerve.exists_eq_vertexOf (opObjEquiv c)
  obtain rfl : c = opObjEquiv.symm (vertexOf V) := hV
  have key : ∀ (G : SimplicialNerve C ⟶ kanComplexNerve.{v})
      (_ : G = mapOfEnriched (mapsOutFunctor V)) (s : kanComplexNerve.{v} _⦋0⦌)
      (_ : s = vertexOf DiscretePoints.ptKan.{v}) (η : SSet.Edge s (G.app _ (vertexOf V))),
      η.edge = precomposedEdge (mapsOutPoint V DiscretePoints.ptKan) → IsUniversalArrow G η := by
    rintro _ rfl _ rfl η hη
    exact isUniversalArrow_mapOfEnriched (mapsOutFunctor V) _ η hη
      (CoherentNerve.isWeakEquivalence_mapsOutPoint V)
  refine key _ (lift_const_homNerve V) _ hpt η (hη.trans ?_)
  rw [precomposedEdge, ← lift_idArrow_twistedCone]
  rfl

end FurtherNotions.YonedaRigid
