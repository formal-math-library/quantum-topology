import Canon.Lemmas.InfinityCat.CatElements.ConstantStages

/-!
# Invertible cylinders on constant diagrams on stages

An invertible cylinder over a simplex is a family of homotopies on the chains of stages at its
vertices, that does not see extension by paths and is invertible at the stages, to the family of
a simplex of the value.

## Main definitions and results

* `InfinityCat.StageCylinder`, `InfinityCat.stageCylinders`: the invertible cylinders.
* `InfinityCat.stageCylinders.start`, `InfinityCat.stageCylinders.finish`: their two ends.
* `InfinityCat.stageCylinders.constant`: the constant cylinders.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  CoherentNerve

namespace InfinityCat

variable {X : SSet.{u}} {e e' e'' d d' : SimplexCategoryᵒᵖ}

variable (X) in
/-- An invertible homotopy on the chains of stages of a simplex that does not see extension by
paths, to the family of a simplex. -/
structure StageCylinder (e : SimplexCategoryᵒᵖ) : Type u where
  /-- the simplex at the end -/
  point : X.obj e
  /-- the homotopies -/
  hom : ∀ j : Idx.{u} e, StageChains j ⊗ (Δ[1] : SSet.{u}) ⟶ X
  hom_comp : ∀ (i j : Idx.{u} e) (d : SimplexCategoryᵒᵖ) (v : (StageChains i).obj d)
    (w : (Chains i j).obj d) (t : (Δ[1] : SSet.{u}).obj d),
    (hom j).app d (StageChains.comp v w, t) = (hom i).app d (v, t)
  hom_end : ∀ (j : Idx.{u} e) (d : SimplexCategoryᵒᵖ) (v : (StageChains j).obj d),
    (ι₁ ≫ hom j).app d v = X.map (startOperator v) point
  hom_invertible : ∀ (j : Idx.{u} e) (a : (StageChains j) _⦋0⦌),
    X.IsInvertibleEdge ((hom j).app _
      ((StageChains j).σ 0 a, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))

namespace StageCylinder

theorem ext' {H H' : StageCylinder X e} (hp : H.point = H'.point)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (j : Idx.{u} e) (v : (StageChains j).obj d)
      (t : (Δ[1] : SSet.{u}).obj d), (H.hom j).app d (v, t) = (H'.hom j).app d (v, t)) :
    H = H' := by
  obtain ⟨p, k, _, _, _⟩ := H
  obtain ⟨p', k', _, _, _⟩ := H'
  obtain rfl : p = p' := hp
  obtain rfl : k = k' :=
    funext fun j => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => h d j x.1 x.2
  rfl

theorem congr (H : StageCylinder X e) {j j' : Idx.{u} e} {v : (StageChains j).obj d}
    {v' : (StageChains j').obj d}
    (h : (⟨j, v⟩ : Σ k : Idx.{u} e, (StageChains k).obj d) = ⟨j', v'⟩)
    (t : (Δ[1] : SSet.{u}).obj d) : (H.hom j).app d (v, t) = (H.hom j').app d (v', t) := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  rfl

/-- The image of a cylinder under a simplicial operator. -/
def map (φ : e ⟶ e') (H : StageCylinder X e) : StageCylinder X e' where
  point := X.map φ H.point
  hom j := nerveMap (Stage.functor (idxMap φ) (SimplicialThickening.mk j)) ▷ Δ[1] ≫
    H.hom (idxMap φ j)
  hom_comp i j d v w t := by
    change (H.hom _).app d (StageChains.push (idxMap φ) (StageChains.comp v w), t) = _
    rw [StageChains.push_comp]
    exact H.hom_comp _ _ d _ _ t
  hom_end j d v := (H.hom_end _ d (StageChains.push (idxMap φ) v)).trans
    ((congrArg (fun ψ => X.map ψ H.point) (startOperator_push φ v)).trans
      (Functor.map_comp_apply X φ (startOperator v) H.point))
  hom_invertible j a := H.hom_invertible _ (StageChains.push (idxMap φ) a)

theorem map_hom (φ : e ⟶ e') (H : StageCylinder X e) (j : Idx.{u} e')
    (v : (StageChains j).obj d) (t : (Δ[1] : SSet.{u}).obj d) :
    ((H.map φ).hom j).app d (v, t) =
      (H.hom (idxMap φ j)).app d (StageChains.push (idxMap φ) v, t) :=
  rfl

end StageCylinder

variable (X)

/-- The simplicial set of invertible cylinders on stages. -/
def stageCylinders : SSet.{u} where
  obj e := StageCylinder X e
  map φ := ↾(StageCylinder.map φ)
  map_id e := by
    ext H
    refine StageCylinder.ext' ?_ fun d j v t =>
      H.congr (StageChains.sigma_push_eq (idxMap (𝟙 e)) v fun _ _ => rfl) t
    exact Functor.map_id_apply X e H.point
  map_comp {e e' e''} φ ψ := by
    ext H
    refine StageCylinder.ext' ?_ fun d j v t =>
      H.congr (StageChains.sigma_push_push (idxMap ψ) (idxMap φ) v) t
    exact Functor.map_comp_apply X φ ψ H.point

namespace stageCylinders

/-- The family at the start of a cylinder. -/
noncomputable def start : stageCylinders X ⟶ stageDiagrams X where
  app e := ↾fun H : StageCylinder X e =>
    (⟨fun j => ι₀ ≫ H.hom j, fun i j d v w => H.hom_comp i j d v w _⟩ : StageDiagram X e)
  naturality e e' φ := by
    ext H
    exact StageDiagram.ext' fun d j v => rfl

/-- The simplex at the end of a cylinder. -/
def finish : stageCylinders X ⟶ X where
  app e := ↾fun H : StageCylinder X e => H.point
  naturality _ _ _ := rfl

/-- The constant cylinder at a simplex. -/
noncomputable def constant : X ⟶ stageCylinders X where
  app e := ↾fun x =>
    ({  point := x
        hom := fun j =>
          fst _ _ ≫ ((toStageDiagrams X).app e x : StageDiagram X e).1 j
        hom_comp := fun _ _ _ _ _ _ => rfl
        hom_end := fun _ _ _ => rfl
        hom_invertible := fun j a => by
          refine ⟨(Edge.InvStruct.invStructId (X.map (startOperator a) x)).ofEq ?_⟩
          exact (Functor.map_comp_apply X (startOperator a) (SimplexCategory.σ 0).op x).symm } :
      StageCylinder X e)
  naturality e e' φ := by
    ext x
    exact StageCylinder.ext' rfl fun d j v t =>
      (Functor.map_comp_apply X φ (startOperator v) x).symm

theorem constant_finish : constant X ≫ finish X = 𝟙 X :=
  rfl

theorem constant_start : constant X ≫ start X = toStageDiagrams X :=
  rfl

end stageCylinders

end InfinityCat
