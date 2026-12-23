/-
Modules over monads on objects with readings.
-/
import Canon.Lemmas.Bicategory.EilenbergMoore
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingProjections

/-!
# Readings of objects that split a monad

A monad `A` on an object with a reading consists of monads on the object and on its image, and the
points of the reading turn modules over the first into modules over the second. Let `X` and `T` be
objects from which the two monads act. If `T` is an Eilenberg–Moore object, then `X` has a reading
in `T`, and `A` acts on the projection from it.

## Main definitions and results

* `FurtherProofs.EmergentFermions.Reading.pointModule`: the values of the modules.
* `FurtherProofs.EmergentFermions.Reading.splitProjections`: the reading of `X` in `T`.
* `FurtherProofs.EmergentFermions.Reading.projModule`: its projection, as a module.
* `FurtherProofs.EmergentFermions.Reading.full_projModule`,
  `FurtherProofs.EmergentFermions.Reading.faithful_projModule`: the 2-morphisms to the reading are
  maps of modules.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions.Reading

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {ι : Type u₃} {R : ι → M} {K : ObjectFunctor R D} {P : Reading K} (A : P ⟶ P) [MonObj A]

/-- The monad on the object that is read. -/
instance monObjMap : MonObj (Hom.map A) where
  one := Cell.map (monadUnit A)
  mul := Cell.map (monadMul A)
  one_mul := congrArg Cell.map (MonObj.one_mul A)
  mul_one := congrArg Cell.map (MonObj.mul_one A)
  mul_assoc := congrArg Cell.map (MonObj.mul_assoc A)

/-- The monad on its image. -/
instance monObjImage : MonObj (Hom.image A) where
  one := Cell.image (monadUnit A)
  mul := Cell.image (monadMul A)
  one_mul := congrArg Cell.image (MonObj.one_mul A)
  mul_one := congrArg Cell.image (MonObj.mul_one A)
  mul_assoc := congrArg Cell.image (MonObj.mul_assoc A)

theorem unit_comm {i : ι} (x : R i ⟶ P.obj) :
    (P.point i).obj x ◁ monadUnit (Hom.image A) ≫ (Hom.square A x).hom =
      (ρ_ _).hom ≫ (P.point i).map ((ρ_ x).inv ≫ x ◁ monadUnit (Hom.map A)) := by
  have h : _ = ((ρ_ _).hom ≫ (P.point i).map (ρ_ x).inv) ≫ _ := Cell.comm (monadUnit A) x
  rw [Category.assoc, ← Functor.map_comp] at h
  exact h

theorem mul_comm {i : ι} (x : R i ⟶ P.obj) :
    (P.point i).obj x ◁ monadMul (Hom.image A) ≫ (Hom.square A x).hom =
      (α_ _ _ _).inv ≫ (Hom.square A x).hom ▷ Hom.image A ≫ (Hom.square A (x ≫ Hom.map A)).hom ≫
        (P.point i).map ((α_ x (Hom.map A) (Hom.map A)).hom ≫ x ◁ monadMul (Hom.map A)) := by
  have h : _ = ((α_ _ _ _).inv ≫ (Hom.square A x).hom ▷ Hom.image A ≫
    (Hom.square A (x ≫ Hom.map A)).hom ≫ (P.point i).map (α_ _ _ _).hom) ≫ _ :=
      Cell.comm (monadMul A) x
  simp only [Category.assoc, ← Functor.map_comp] at h
  exact h

variable {A}

/-- The values of the modules over a monad. -/
@[reducible]
def pointModule {i : ι} (N : MonadLMod (R i) (Hom.map A)) :
    MonadLMod (K.obj i) (Hom.image A) where
  X := (P.point i).obj N.X
  actCod := (Hom.square A N.X).hom ≫ (P.point i).map N.actCod
  actCod_one := by
    rw [reassoc_of% (unit_comm A N.X), Iso.inv_hom_id_assoc, ← Functor.map_comp, Category.assoc,
      N.actCod_one, CategoryTheory.Functor.map_id]
  actCod_assoc := by
    rw [reassoc_of% (mul_comm A N.X), ← Functor.map_comp, Category.assoc, N.actCod_assoc,
      Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc, Hom.square_naturality_assoc,
      Functor.map_comp]

/-- The values of the maps of modules. -/
def pointModuleMap {i : ι} {N N' : MonadLMod (R i) (Hom.map A)} (θ : N ⟶ N') :
    pointModule (P := P) N ⟶ pointModule N' where
  hom := (P.point i).map θ.hom
  comm := by
    rw [Category.assoc, ← Functor.map_comp, θ.comm, Functor.map_comp,
      Hom.square_naturality_assoc]

section Splitting

variable {X : M} {T : D} (N : MonadLMod X (Hom.map A)) {N' : MonadLMod T (Hom.image A)}
  (hN' : N'.IsEilenbergMoore)

/-- The value of a point, as a module. -/
abbrev valueModule {i : ι} (x : R i ⟶ X) : MonadLMod (K.obj i) (Hom.image A) :=
  pointModule ((N.compFunctor (R i)).obj x)

include hN' in
theorem exists_value {i : ι} (x : R i ⟶ X) :
    ∃ z : K.obj i ⟶ T, Nonempty ((N'.compFunctor (K.obj i)).obj z ≅ valueModule N x) :=
  (hN' (K.obj i)).essSurj.mem_essImage _

/-- The action on a point, as an isomorphism of modules. -/
def actModuleIso {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ X) :
    ((valueModule N x).compFunctor (K.obj i)).obj ((K.map i j).obj a) ≅ valueModule N (a ≫ x) :=
  MonadLMod.isoMk (P.act a (x ≫ N.X) ≪≫ (P.point i).mapIso (α_ a x N.X).symm) (by
    have h := Hom.square_act A a (x ≫ N.X)
    change ((α_ _ _ _).hom ≫ (K.map i j).obj a ◁ ((Hom.square A (x ≫ N.X)).hom ≫
        (P.point j).map ((α_ x N.X _).hom ≫ x ◁ N.actCod))) ≫ (P.act a (x ≫ N.X)).hom ≫
          (P.point i).map (α_ a x N.X).inv =
      ((P.act a (x ≫ N.X)).hom ≫ (P.point i).map (α_ a x N.X).inv) ▷ Hom.image A ≫
        (Hom.square A ((a ≫ x) ≫ N.X)).hom ≫
          (P.point i).map ((α_ (a ≫ x) N.X (Hom.map A)).hom ≫ (a ≫ x) ◁ N.actCod)
    rw [Bicategory.whiskerLeft_comp, Category.assoc, Category.assoc, P.act_naturality_right_assoc,
      reassoc_of% h, Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc,
      Hom.square_naturality_assoc]
    simp [← Functor.map_comp])

/-- The reading of `X` in `T`, over `P`. -/
def splitProjections : Projections fun _ : Unit => P where
  obj := X
  image := T
  map _ := N.X
  mapImage _ := N'.X
  ext {a f g η θ} h := by
    have := hN' a
    exact (N'.compFunctor a).map_injective (MonadLMod.Hom.ext (h ()))
  value x := (exists_value N hN' x).choose
  valueIso x _ := (MonadLMod.forget _ _).mapIso (exists_value N hN' x).choose_spec.some
  exists_map {i x y} θ := by
    have := hN' (K.obj i)
    let e (x : R i ⟶ X) := (exists_value N hN' x).choose_spec.some
    obtain ⟨η, hη⟩ := (N'.compFunctor (K.obj i)).map_surjective
      ((e x).hom ≫ pointModuleMap ((N.compFunctor (R i)).map θ) ≫ (e y).inv)
    exact ⟨η, fun _ => congrArg MonadLMod.Hom.hom (show (N'.compFunctor (K.obj i)).map η ≫
      (e y).hom = (e x).hom ≫ pointModuleMap ((N.compFunctor (R i)).map θ) by simp [hη])⟩
  exists_act {i j} a x := by
    have := hN' (K.obj i)
    let e {j : ι} (x : R j ⟶ X) := (exists_value N hN' x).choose_spec.some
    let u := MonadLMod.compIso (e x) ((K.map i j).obj a) ≪≫ actModuleIso N a x ≪≫ (e (a ≫ x)).symm
    exact ⟨(N'.compFunctor (K.obj i)).preimageIso u, fun _ =>
      (congrArg MonadLMod.Hom.hom (show (N'.compFunctor (K.obj i)).map
        ((N'.compFunctor (K.obj i)).preimageIso u).hom ≫ (e (a ≫ x)).hom =
          (MonadLMod.compIso (e x) ((K.map i j).obj a)).hom ≫ (actModuleIso N a x).hom by
            simp [u])).trans (Category.assoc _ _ _)⟩

variable {N} in
theorem valueModule_comm {i : ι} {x : R i ⟶ X} {z : K.obj i ⟶ T}
    {u : z ≫ N'.X ⟶ (P.point i).obj (x ≫ N.X)}
    (h : ((α_ z N'.X (Hom.image A)).hom ≫ z ◁ N'.actCod) ≫ u =
      u ▷ Hom.image A ≫ (Hom.square A (x ≫ N.X)).hom ≫
        (P.point i).map ((α_ x N.X (Hom.map A)).hom ≫ x ◁ N.actCod)) : z ◁ N'.actCod ≫ u =
      ((α_ _ _ _).inv ≫ u ▷ Hom.image A ≫ (Hom.square A (x ≫ N.X)).hom ≫
        (P.point i).map (α_ x N.X (Hom.map A)).hom) ≫ (P.point i).map (x ◁ N.actCod) := by
  rw [← cancel_epi (α_ z N'.X (Hom.image A)).hom, ← Category.assoc, h]
  simp

/-- The projection is a module. -/
def projModule : MonadLMod (splitProjections N hN').reading A where
  X := (splitProjections N hN').proj ()
  actCod := ⟨N.actCod, N'.actCod, fun {_} x =>
    valueModule_comm (exists_value N hN' x).choose_spec.some.hom.comm⟩
  actCod_one := Cell.ext N.actCod_one N'.actCod_one
  actCod_assoc := Cell.ext N.actCod_assoc N'.actCod_assoc

variable (Q : Reading K)

theorem faithful_projModule [(N.compFunctor Q.obj).Faithful] :
    ((projModule N hN').compFunctor Q).Faithful where
  map_injective {f g θ θ'} h := by
    have := hN' Q.image
    have h' : θ ▷ (splitProjections N hN').proj () = θ' ▷ (splitProjections N hN').proj () :=
      congrArg MonadLMod.Hom.hom h
    exact Cell.ext ((N.compFunctor Q.obj).map_injective (MonadLMod.Hom.ext (congrArg Cell.map h')))
      ((N'.compFunctor Q.image).map_injective (MonadLMod.Hom.ext (congrArg Cell.image h')))

theorem full_projModule [(N.compFunctor Q.obj).Full] :
    ((projModule N hN').compFunctor Q).Full where
  map_surjective {f g} h := by
    have := hN' Q.image
    let u : f ≫ (splitProjections N hN').proj () ⟶ g ≫ (splitProjections N hN').proj () := h.hom
    let s : (N.compFunctor Q.obj).obj (Hom.map f) ⟶ (N.compFunctor Q.obj).obj (Hom.map g) :=
      ⟨Cell.map u, congrArg Cell.map h.comm⟩
    let t : (N'.compFunctor Q.image).obj (Hom.image f) ⟶
        (N'.compFunctor Q.image).obj (Hom.image g) :=
      ⟨Cell.image u, congrArg Cell.image h.comm⟩
    obtain ⟨s', hs⟩ := (N.compFunctor Q.obj).map_surjective s
    obtain ⟨t', ht⟩ := (N'.compFunctor Q.image).map_surjective t
    obtain ⟨θ, hθ, -⟩ := Projections.exists_cell (f := f) (g := g) (fun _ => u)
      (fun _ => congrArg MonadLMod.Hom.hom hs) (fun _ => congrArg MonadLMod.Hom.hom ht)
    exact ⟨θ, MonadLMod.Hom.ext (hθ ())⟩

end Splitting

end FurtherProofs.EmergentFermions.Reading

end
