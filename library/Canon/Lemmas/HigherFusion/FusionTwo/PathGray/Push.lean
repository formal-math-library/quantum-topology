import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Squares
import Canon.Lemmas.FurtherNotions.GrayMonoidal.Duals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dominant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dual

/-!
# Central endomorphisms along strict equivalences

Let `Φ : D ⟶ D'` be a strict functor of linear Gray categories that is an equivalence on the
2-categories of morphisms and surjective on their objects.  The half-braiding of a central
endomorphism of `D` past `x` maps to one past `Φ x`, and this does not depend on the choice of `x`.
So central endomorphisms of `D` are the same as those of `D'`, and a central functor to `D` is an
equivalence when it is one to `D'`.

## Main definitions

* `FurtherNotions.PathGray.push Φ`: the image of central endomorphisms.

## Main results

* `FurtherNotions.PathGray.isEquivalence_lift_of_compat`: central equivalences are reflected.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification ShortProofs.HigherFusion.WittBimodule

section Bicategory

variable {B : Type*} [Bicategory B] {a b a' b' : B}

/-- Commuting 2-morphisms between the legs of two squares also commute with the squares on
isomorphic sides. -/
theorem legsComm_of_squareComm {x y : a ⟶ b} {x' y' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {n' : u ≫ y' ≅ y ≫ v} {m' : u₂ ≫ y' ≅ y ≫ v₂}
    {s : u ⟶ u₂} {t : v ⟶ v₂} (e : x ⟶ y) (e' : x' ≅ y') (hn : SquareComm n n' e e'.hom)
    (hm : SquareComm m m' e e'.hom) (h : LegsComm n m s t) : LegsComm n' m' s t := by
  unfold LegsComm SquareComm at *
  rw [← cancel_epi (u ◁ e'.hom), whisker_exchange_assoc, hm, reassoc_of% h, whisker_exchange,
    reassoc_of% hn]

end Bicategory

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j l : ι}
  (Φ : LinearGrayCat.Functor D D')

/-! ### Cells under a strict functor -/

/-- The image of an endomorphism of a unit. -/
@[simp]
theorem arr_endMap (z : D.EndUnit i) : arr ((Φ.endMap i).obj z) = mapArr (Φ.fn i i) (arr z) :=
  arr_castEnd _ _

/-- The image of a 2-morphism of endomorphisms of a unit. -/
@[simp]
theorem cell_endMap {z z' : D.EndUnit i} (θ : z ⟶ z') :
    cell ((Φ.endMap i).map θ) = mapCell (Φ.fn i i) (cell θ) :=
  cell_castEnd _ _

/-- A strict functor preserves tensoring 2-morphisms on the left. -/
theorem mapCell_leftCell (x : D.hom i j) (θ : Cell (D.hom j l)) :
    mapCell (Φ.fn i l) (leftCell D x θ) = leftCell D' (Φ.obj i j x) (mapCell (Φ.fn j l) θ) :=
  cell_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_left x θ.src θ.tgt) θ.hom

/-- A strict functor preserves tensoring 2-morphisms on the right. -/
theorem mapCell_rightCell (y : D.hom j l) (θ : Cell (D.hom i j)) :
    mapCell (Φ.fn i l) (rightCell D y θ) = rightCell D' (Φ.obj j l y) (mapCell (Φ.fn i j) θ) :=
  cell_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_right y θ.src θ.tgt) θ.hom

/-- A strict functor preserves interchanges. -/
theorem mapCell_cross (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    mapCell (Φ.fn i l) (cross D p q) = cross D' (mapArr (Φ.fn i j) p) (mapArr (Φ.fn j l) q) :=
  cell_eq_of_heq
    ((congrArg arr ((Φ.fn i l).map_comp _ _)).trans
      (arr_comp (Φ.mapArr_rightArr q.left p) (Φ.mapArr_leftArr p.right q)))
    ((congrArg arr ((Φ.fn i l).map_comp _ _)).trans
      (arr_comp (Φ.mapArr_leftArr p.left q) (Φ.mapArr_rightArr q.right p)))
    (Φ.fn_interchange p.hom q.hom)

/-- A strict functor preserves inverse interchanges. -/
theorem mapCell_crossInv (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    mapCell (Φ.fn i l) (crossInv D p q) =
      crossInv D' (mapArr (Φ.fn i j) p) (mapArr (Φ.fn j l) q) :=
  cell_inv (e := ((Φ.fn i l).map _ _).mapIso (D.interchange p.hom q.hom)) (mapCell_cross Φ p q)

/-! ### The image of a central endomorphism -/

/-- The image of a half-braiding past `x`, a half-braiding past the image of `x`. -/
def mapBraiding {x : D.hom i j} {p : D.EndUnit i} {q : D.EndUnit j}
    (β : (D.actRight x).obj p ≅ (D.actLeft x).obj q) :
    (D'.actRight (Φ.obj i j x)).obj ((Φ.endMap i).obj p) ≅
      (D'.actLeft (Φ.obj i j x)).obj ((Φ.endMap j).obj q) :=
  castIso (((Φ.fn i j).map x x).mapIso β) (by simp [LinearGrayCat.Functor.mapArr_rightArr])
    (by simp [LinearGrayCat.Functor.mapArr_leftArr])

@[simp]
theorem cell_mapBraiding {x : D.hom i j} {p : D.EndUnit i} {q : D.EndUnit j}
    (β : (D.actRight x).obj p ≅ (D.actLeft x).obj q) :
    cell (mapBraiding Φ β).hom = mapCell (Φ.fn i j) (cell β.hom) :=
  cell_castIso_hom _ _ _

section Push

variable (z : D.CentralEnd)

/-- The images of the half-braidings are natural for the images of 1-morphisms. -/
theorem mapBraiding_natural {x y : D.hom i j} (f : x ⟶ y) :
    LegsComm (D'.swapRight ((Φ.endMap i).obj (z.app i)) (((Φ.fn i j).map x y).obj f))
      (D'.swapLeft ((Φ.endMap j).obj (z.app j)) (((Φ.fn i j).map x y).obj f))
      (mapBraiding Φ (z.halfBraiding x)).hom (mapBraiding Φ (z.halfBraiding y)).hom := by
  apply eq_of_cell
  have h := congrArg cell ((((Φ.fn i j).map _ _).map_comp _ _).symm.trans
    ((congrArg ((Φ.fn i j).map x y).map (z.natural f)).trans (Functor.map_comp _ _ _)))
  rw [cell_comp_eq, cell_comp_eq, cell_map_whiskerLeft, cell_map_whiskerRight] at h
  simpa [mapCell_crossInv, mapCell_cross] using h

variable (hΦ : ∀ i j (x y : D.hom i j), ((Φ.fn i j).map x y).IsEquivalence)

include hΦ

/-- The images of the half-braidings are natural for all 1-morphisms. -/
theorem mapBraiding_natural' {x y : D.hom i j} (f : Φ.obj i j x ⟶ Φ.obj i j y) :
    LegsComm (D'.swapRight ((Φ.endMap i).obj (z.app i)) f)
      (D'.swapLeft ((Φ.endMap j).obj (z.app j)) f)
      (mapBraiding Φ (z.halfBraiding x)).hom (mapBraiding Φ (z.halfBraiding y)).hom :=
  have := hΦ i j x y
  legsComm_of_squareComm (((Φ.fn i j).map x y).objObjPreimageIso f).hom
    (((Φ.fn i j).map x y).objObjPreimageIso f) (squareComm_swapRight _ _)
    ((swapLeft_laws D' _).1 _) (mapBraiding_natural Φ z _)

/-- The image of the half-braiding past `x` depends only on the image of `x`. -/
theorem cell_mapBraiding_eq {x y : D.hom i j} (h : Φ.obj i j x = Φ.obj i j y) :
    mapCell (Φ.fn i j) (cell (z.halfBraiding x).hom) =
      mapCell (Φ.fn i j) (cell (z.halfBraiding y).hom) := by
  have h' := congrArg cell (mapBraiding_natural' Φ z hΦ (castArr (𝟙 (Φ.obj i j x)) rfl h))
  simp only [cell_comp_eq, cell_whiskerRight_eq, cell_whiskerLeft_eq, cell_swapLeft_hom,
    cell_swapRight_hom, cell_mapBraiding, arr_castArr, arr_id, arr_endMap, rwhisker_id,
    lwhisker_id] at h'
  refine (vcomp_id _ _).symm.trans ((congrArg _ (crossInv_id_left D' (Φ.obj i j x)
    (((Φ.fn j j).map _ _).obj (z.app j))).symm).trans (h'.trans ?_))
  refine (congrArg (vcomp · _) (cross_id_right D' (((Φ.fn i i).map _ _).obj (z.app i))
    (Φ.obj i j x))).trans (id_vcomp ?_)
  exact (congrArg (mapArr (Φ.fn i j)) (arr_actRight D y _)).trans
    ((Φ.mapArr_rightArr y _).trans (congrArg (rightArr D' · _) h.symm))

variable (hs : ∀ i j, Function.Surjective (Φ.obj i j))

include hs

/-- The half-braiding past an object of the target, with its value at an image. -/
theorem exists_pushBraiding (x : D'.hom i j) :
    ∃ e : (D'.actRight x).obj ((Φ.endMap i).obj (z.app i)) ≅
      (D'.actLeft x).obj ((Φ.endMap j).obj (z.app j)), ∀ y, Φ.obj i j y = x →
        cell e.hom = mapCell (Φ.fn i j) (cell (z.halfBraiding y).hom) := by
  obtain ⟨x, rfl⟩ := hs i j x
  exact ⟨mapBraiding Φ (z.halfBraiding x), fun y h =>
    (cell_mapBraiding Φ (z.halfBraiding x)).trans (cell_mapBraiding_eq Φ z hΦ h.symm)⟩

/-- The image of a central endomorphism. -/
@[simps app]
noncomputable def push : D'.CentralEnd where
  app i := (Φ.endMap i).obj (z.app i)
  halfBraiding x := (exists_pushBraiding Φ z hΦ hs x).choose
  natural {i j x y} f := by
    obtain ⟨x, rfl⟩ := hs i j x
    obtain ⟨y, rfl⟩ := hs i j y
    have h := congrArg cell (mapBraiding_natural' Φ z hΦ f)
    apply eq_of_cell
    simp only [cell_comp_eq, cell_whiskerRight_eq, cell_whiskerLeft_eq, cell_mapBraiding] at h ⊢
    rwa [(exists_pushBraiding Φ z hΦ hs _).choose_spec x rfl,
      (exists_pushBraiding Φ z hΦ hs _).choose_spec y rfl]
  tensor {i j l} x y := by
    obtain ⟨x, rfl⟩ := hs i j x
    obtain ⟨y, rfl⟩ := hs j l y
    apply eq_of_cell
    have h := congrArg cell (congrArg ((Φ.fn i l).map _ _).map (z.tensor x y))
    simp [mapCell_leftCell, mapCell_rightCell, eqToHom_map] at h ⊢
    rwa [(exists_pushBraiding Φ z hΦ hs _).choose_spec (D.tensor x y) (Φ.obj_tensor x y),
      (exists_pushBraiding Φ z hΦ hs _).choose_spec x rfl,
      (exists_pushBraiding Φ z hΦ hs _).choose_spec y rfl]

/-- The half-braiding of the image past the image of an object. -/
theorem push_halfBraiding (x : D.hom i j) :
    (push Φ z hΦ hs).halfBraiding (Φ.obj i j x) = mapBraiding Φ (z.halfBraiding x) :=
  Iso.ext (eq_of_cell (((exists_pushBraiding Φ z hΦ hs _).choose_spec x rfl).trans
    (cell_mapBraiding Φ (z.halfBraiding x)).symm))

end Push

variable (hΦ : ∀ i j (x y : D.hom i j), ((Φ.fn i j).map x y).IsEquivalence)

include hΦ in
/-- Images commute with the images of half-braidings when the given 2-morphisms do. -/
theorem mapBraiding_comm_iff {z z' : D.CentralEnd} (f : ∀ i, z.app i ⟶ z'.app i) (x : D.hom i j) :
    (D'.actRight (Φ.obj i j x)).map ((Φ.endMap i).map (f i)) ≫
          (mapBraiding Φ (z'.halfBraiding x)).hom =
        (mapBraiding Φ (z.halfBraiding x)).hom ≫
          (D'.actLeft (Φ.obj i j x)).map ((Φ.endMap j).map (f j)) ↔
      (D.actRight x).map (f i) ≫ (z'.halfBraiding x).hom =
        (z.halfBraiding x).hom ≫ (D.actLeft x).map (f j) := by
  have := hΦ i j x x
  rw [← ((Φ.fn i j).map x x).map_injective.eq_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> apply eq_of_cell <;>
    simpa [mapCell_leftCell, mapCell_rightCell] using congrArg cell h

section Functor

variable (hs : ∀ i j, Function.Surjective (Φ.obj i j))

/-- The central endomorphisms of `D` as central endomorphisms of `D'`. -/
noncomputable def pushFunctor : D.CentralEnd ⥤ D'.CentralEnd where
  obj z := push Φ z hΦ hs
  map {z z'} f :=
    { app := fun i => (Φ.endMap i).map (f.app i)
      comm := fun {i j} x => by
        obtain ⟨x, rfl⟩ := hs i j x
        rw [push_halfBraiding, push_halfBraiding]
        exact (mapBraiding_comm_iff Φ hΦ f.app x).2 (f.comm x) }
  map_id z := LinearGrayCat.CentralEnd.Hom.ext (funext fun i => (Φ.endMap i).map_id _)
  map_comp f g := LinearGrayCat.CentralEnd.Hom.ext (funext fun i => (Φ.endMap i).map_comp _ _)

include hΦ in
/-- The functor on endomorphisms of a unit is an equivalence. -/
theorem isEquivalence_endMap (i : ι) : (Φ.endMap i).IsEquivalence := by
  have := hΦ i i (D.unit i) (D.unit i)
  have h {B : LinearTwoCat.{w, u} k} {a b : B} (e : a = b) : (castEnd e).IsEquivalence := by
    subst e; exact inferInstanceAs (𝟭 _).IsEquivalence
  have := h (Φ.obj_unit i)
  exact inferInstanceAs (_ ⋙ castEnd _).IsEquivalence

instance : (pushFunctor Φ hΦ hs).Faithful where
  map_injective h := LinearGrayCat.CentralEnd.Hom.ext (funext fun i =>
    have := isEquivalence_endMap Φ hΦ i
    (Φ.endMap i).map_injective (congrFun (congrArg LinearGrayCat.CentralEnd.Hom.app h) i))

instance : (pushFunctor Φ hΦ hs).Full where
  map_surjective {z z'} f := by
    have := isEquivalence_endMap Φ hΦ
    choose g hg using fun i => (Φ.endMap i).map_surjective (f.app i)
    refine ⟨⟨g, fun {i j} x => ?_⟩, LinearGrayCat.CentralEnd.Hom.ext (funext hg)⟩
    refine (mapBraiding_comm_iff Φ hΦ g x).1 ?_
    rw [hg, hg, ← push_halfBraiding Φ _ hΦ hs, ← push_halfBraiding Φ _ hΦ hs]
    exact f.comm _

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {J : D.CentralFunctor E} {J' : D'.CentralFunctor E}

/-- The half-braidings of compatible central functors agree. -/
theorem mapBraiding_compat (c : LinearGrayCat.CentralFunctor.Compat Φ J J') (e : E)
    (x : D.hom i j) :
    (D'.actRight (Φ.obj i j x)).map ((c.iso i).hom.app e) ≫ (J'.halfBraiding e (Φ.obj i j x)).hom =
      (mapBraiding Φ (J.halfBraiding e x)).hom ≫
        (D'.actLeft (Φ.obj i j x)).map ((c.iso j).hom.app e) := by
  apply eq_of_cell
  simpa using congrArg cell (c.halfBraiding e x).symm

/-- The image of a central functor is isomorphic to a compatible one. -/
noncomputable def liftCompPush (c : LinearGrayCat.CentralFunctor.Compat Φ J J') :
    J.lift ⋙ pushFunctor Φ hΦ hs ≅ J'.lift :=
  NatIso.ofComponents (fun e => CentralEnd.isoMk (fun i => (c.iso i).app e) fun {i j} x => by
      obtain ⟨x, rfl⟩ := hs i j x
      exact (mapBraiding_compat Φ c e x).trans (congrArg
        (fun β => β.hom ≫ (D'.actLeft _).map ((c.iso j).hom.app e))
        (push_halfBraiding Φ (J.obj e) hΦ hs x).symm))
    fun a => CentralEnd.hom_ext fun i => (c.iso i).hom.naturality a

include hΦ hs in
/-- **A central functor is an equivalence if a compatible one is.** -/
theorem isEquivalence_lift_of_compat (c : LinearGrayCat.CentralFunctor.Compat Φ J J')
    (h : J'.lift.IsEquivalence) : J.lift.IsEquivalence := by
  have := Functor.isEquivalence_of_iso (liftCompPush Φ hΦ hs c).symm
  exact ⟨.of_comp J.lift (pushFunctor Φ hΦ hs), .of_comp_faithful J.lift (pushFunctor Φ hΦ hs),
    Functor.essSurj_of_comp_fully_faithful J.lift (pushFunctor Φ hΦ hs)⟩

end Functor

end FurtherNotions.PathGray
