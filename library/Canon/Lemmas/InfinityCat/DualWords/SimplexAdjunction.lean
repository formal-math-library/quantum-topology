import Canon.Lemmas.InfinityCat.DualWords.BaseZero
import Canon.Lemmas.InfinityCat.DualWords.CellAdjunction
import Canon.Lemmas.InfinityCat.DualWords.ChainReading
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidAdjoints

/-!
# Objects with duals act by adjoint functors

Let `p : A ⟶ N(Δᵒᵖ)` be a monoidal infinity-category in which the simplices of a rigid simplicial
infinity-category `X` are read.  The objects that come from `X` act on each left-tensored
infinity-category by functors with right adjoints, which are given by the action of their duals.

## Main results

* `Supplements.SimplexEvaluation.exists_adjunction`
-/

universe u v w v' w'

open CategoryTheory SSet Simplicial Opposite HigherCat
open CategoryTheory.SegalAction InfinityCat InfinityCat.HomotopyAction InfinityCat.DualWords

noncomputable section

namespace Supplements

/-- Isomorphic words have isomorphic actions. -/
def actIso {𝒟 𝒜 𝒳 : Type*} [Category 𝒟] [Category 𝒜] [Category 𝒳] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟}
    {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} (hr : IsTensored q r o T) {V W : Word q o T} (i : V ≅ W) :
    act hr V ≅ act hr W where
  hom := actMap hr i.hom
  inv := actMap hr i.inv
  hom_inv_id := by rw [actMap_comp, i.hom_inv_id, actMap_id]
  inv_hom_id := by rw [actMap_comp, i.inv_hom_id, actMap_id]

/-- Isomorphic simplices of dimension one give isomorphic words. -/
def CellReading.wordIso {Y : SimplicialObject (SimplicialObject SSet.{u})} {𝒜 : Type w}
    [Category.{v} 𝒜] {hY : ∀ k, IsSegalSpace (Y.obj k)} {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ}
    (R : CellReading hY q) {x y : HoPoint (hY (op ⦋1⦌))} (i : x ≅ y) :
    word ((R.functor 1).obj x) (R.obj_functor 1 x) ≅
      word ((R.functor 1).obj y) (R.obj_functor 1 y) where
  hom :=
    haveI : q.IsHomLift (ordHom (𝟙 (⦋1⦌ : SimplexCategory))) ((R.functor 1).map i.hom) :=
      R.isHomLift_map i.hom
    wordHom _ _ (𝟙 _) ((R.functor 1).map i.hom) rfl rfl
  inv :=
    haveI : q.IsHomLift (ordHom (𝟙 (⦋1⦌ : SimplexCategory))) ((R.functor 1).map i.inv) :=
      R.isHomLift_map i.inv
    wordHom _ _ (𝟙 _) ((R.functor 1).map i.inv) rfl rfl
  hom_inv_id := WordHom.ext ((R.functor 1).mapIso i).hom_inv_id
  inv_hom_id := WordHom.ext ((R.functor 1).mapIso i).inv_hom_id

namespace SimplexEvaluation

variable {X : SimplicialObject SSet.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  (E : SimplexEvaluation X p)

/-- **Objects with duals act by functors with right adjoints**, given by the action of a dual. -/
theorem exists_adjunction (hp : IsDeltaMonoidal 1 p) (hX : ∀ k, Quasicategory (X.obj k))
    (hr : IsRigid X) (x : X _⦋1⦌ _⦋0⦌) : ∃ y : X _⦋1⦌ _⦋0⦌, ∀ {M : SSet.{u}} {r : M ⟶ A}
      (hM : IsTensored (baseFunctor p) (toBaseHo r) (ordinal 0) IsLastVertex),
        Nonempty (act hM (objectWord p (E.point x)) ⊣ act hM (objectWord p (E.point y))) := by
  have := hp.isCoCartesianFibration.quasicategory_nDelta
  let R := E.cellReading
  let vertex (z : HoPoint (isSegalSpace_chains (X := X) (op ⦋1⦌))) : X _⦋1⦌ _⦋0⦌ :=
    yonedaEquiv ((homVertexEquiv _ (X _⦋1⦌)).symm z.point.1)
  have hw (z : HoPoint (isSegalSpace_chains (X := X) (op ⦋1⦌))) :
      word ((R.functor 1).obj z) (R.obj_functor 1 z) = objectWord p (E.point (vertex z)) := rfl
  obtain ⟨-, ω, hω, e⟩ := (hr (chainPoint x)).map (Functor.whiskerLeft X chainSpacesMap)
  obtain ⟨η, ε, H⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (p := CellReading.sub (isSegalSpace_chains (X := X)) ω (CellReading.edge 2 3))
    (q := (⟨chainPoint x⟩ : HoPoint (isSegalSpace_chains (X := X) (op ⦋1⦌)))) e
  have hx : vertex ⟨chainPoint x⟩ = x := (yonedaEquiv_constantPoints 0 x).symm
  refine ⟨vertex (CellReading.sub _ ω (CellReading.edge 1 2)), fun {M r} hM => ?_⟩
  obtain ⟨adj⟩ := R.nonempty_adjunction (isTrivialAtZero_baseFunctor hp) H hM
  have h := adj.ofNatIsoLeft (actIso hM (R.wordIso i))
  rw [hw, hx] at h
  exact ⟨h⟩

end SimplexEvaluation

end Supplements

end
