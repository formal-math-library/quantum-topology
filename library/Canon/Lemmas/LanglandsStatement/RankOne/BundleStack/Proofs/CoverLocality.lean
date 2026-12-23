import Canon.Lemmas.DerivedGeometry.CechRealisation
import Canon.Lemmas.InfinityCat.LocalAlongRetract
import Canon.Lemmas.InfinityCat.MarkedDescent.RelativeNerveLevelwise
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.LocalClasses

/-!
# Locality after a product with a cover

Let `U` be a prestack and `f : Y' ⟶ Y` a map such that all derived stacks are local along
`f × U`.  Then they are local along `f × U × ⋯ × U`, the levels of the map of the Čech nerves of
`Y' × U ⟶ Y'` and `Y × U ⟶ Y`.  So a derived stack `V` is local along `f` as soon as it does not
see the difference between a prestack and its points over the algebras over which `U` has a point.

## Main definitions and results

* `DerivedGeometry.Prestack.coverPower`: the levels of the Čech nerve of `Y × U ⟶ Y`.
* `DerivedGeometry.Prestack.isLocalAlong_of_prodMap`: locality along `f`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open InfinityCat.LeftLocalization (subι)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {T Y Y' : Prestack k} (U : Prestack k) (m : SimplexCategory)

/-- The product of `Y` with a fibre power of `U`, as the tuples of points of `Y × U` with one
point of `Y`. -/
def coverPower (Y : Prestack k) : Prestack k :=
  ⟨Over.mk (fibrePowerObj.image (Hom.points (prod.fst Y U)) m ≫ Y.proj),
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_fibrePowerObj_image (leftFibrations_points_prodFst Y U) m) Y.property⟩

namespace coverPower

variable {U m}

/-- The point of `Y` of a tuple. -/
def base : coverPower U m Y ⟶ Y :=
  ObjectProperty.homMk (Over.homMk (fibrePowerObj.image _ _) rfl)

/-- A member of a tuple. -/
def member (a : Fin (m.len + 1)) : coverPower U m Y ⟶ prod Y U :=
  ObjectProperty.homMk (Over.homMk
    { app := fun _ ↦ ↾fun p ↦ p.1.2 a
      naturality := fun _ _ _ ↦ rfl }
    ((congrArg (_ ≫ ·) (Hom.points_proj (prod.fst Y U)).symm).trans (by
      ext n p
      exact congrArg (Y.proj.app n) (p.2 a))))

/-- The tuple of maps with one point of `Y`. -/
def tuple (b : T ⟶ Y) (t : Fin (m.len + 1) → (T ⟶ prod Y U)) (h : ∀ a, t a ≫ prod.fst Y U = b) :
    T ⟶ coverPower U m Y :=
  ObjectProperty.homMk (Over.homMk
    { app := fun n ↦ ↾fun z ↦ ⟨((Hom.points b).app n z, fun a ↦ (Hom.points (t a)).app n z),
        fun a ↦ congrArg (fun φ : T ⟶ Y => (Hom.points φ).app n z) (h a)⟩
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (Prod.ext
        (NatTrans.naturality_apply (Hom.points b) φ z)
        (funext fun a ↦ NatTrans.naturality_apply (Hom.points (t a)) φ z)) }
    (Hom.points_proj b))

theorem member_fst (a : Fin (m.len + 1)) :
    member a ≫ prod.fst Y U = (base : coverPower U m Y ⟶ Y) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext n p
  exact p.2 a

theorem tuple_base (b : T ⟶ Y) (t : Fin (m.len + 1) → (T ⟶ prod Y U))
    (h : ∀ a, t a ≫ prod.fst Y U = b) : tuple b t h ≫ base = b :=
  rfl

theorem tuple_member (b : T ⟶ Y) (t : Fin (m.len + 1) → (T ⟶ prod Y U))
    (h : ∀ a, t a ≫ prod.fst Y U = b) (a : Fin (m.len + 1)) : tuple b t h ≫ member a = t a :=
  rfl

/-- Maps to tuples are determined by the members. -/
theorem hom_ext {φ ψ : T ⟶ coverPower U m Y}
    (h : ∀ a, φ ≫ member a = ψ ≫ member a) : φ = ψ := by
  have hb : φ ≫ base = ψ ≫ base := by
    rw [← member_fst 0, ← Category.assoc, h, Category.assoc]
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext n z
  exact Subtype.ext (Prod.ext (congrArg (fun φ : T ⟶ Y => (Hom.points φ).app n z) hb)
    (funext fun a => congrArg (fun φ : T ⟶ prod Y U => (Hom.points φ).app n z) (h a)))

/-- The map of tuples given by a map of prestacks. -/
def map (f : Y' ⟶ Y) : coverPower U m Y' ⟶ coverPower U m Y :=
  tuple (base ≫ f) (fun a => member a ≫ prod.map f (𝟙 U)) fun a => by
    rw [Category.assoc, prod.map_fst, ← Category.assoc, member_fst]

theorem map_member (f : Y' ⟶ Y) (a : Fin (m.len + 1)) :
    map f ≫ member a = (member a ≫ prod.map f (𝟙 U) : coverPower U m Y' ⟶ _) :=
  rfl

/-- The map of tuples is a retract of a product of `f × U` with a prestack. -/
def retract (f : Y' ⟶ Y) : RetractArrow (map f : coverPower U m Y' ⟶ coverPower U m Y)
    (prod.map (𝟙 (coverPower U m Y)) (prod.map f (𝟙 U))) where
  i := Arrow.homMk (prod.lift (map f) (member 0)) (prod.lift (𝟙 _) (member 0)) (by
    refine prod.hom_ext ?_ ?_
    · simp only [Arrow.mk_hom, Category.assoc, prod.map_fst, prod.lift_fst, Category.comp_id]
    · simp only [Arrow.mk_hom, Category.assoc, prod.map_snd, prod.lift_snd, map_member,
        reassoc_of% @prod.lift_snd])
  r := Arrow.homMk
    (tuple (prod.snd _ _ ≫ prod.fst _ _)
      (fun a => prod.lift (prod.snd _ _ ≫ prod.fst _ _) (prod.fst _ _ ≫ member a ≫ prod.snd _ _))
      fun a => prod.lift_fst _ _)
    (tuple (prod.snd _ _ ≫ prod.fst _ _)
      (fun a => prod.lift (prod.snd _ _ ≫ prod.fst _ _) (prod.fst _ _ ≫ member a ≫ prod.snd _ _))
      fun a => prod.lift_fst _ _) (hom_ext fun a => prod.hom_ext (by
        simp only [Arrow.mk_hom, Category.assoc, map_member, prod.lift_fst, prod.map_fst,
          reassoc_of% @tuple_member, reassoc_of% @prod.lift_fst, reassoc_of% @prod.map_snd]) (by
        simp only [Arrow.mk_hom, Category.assoc, map_member, prod.lift_snd, prod.map_snd,
          reassoc_of% @tuple_member, reassoc_of% @prod.map_fst, Category.comp_id,
          Category.id_comp]))
  retract := Arrow.hom_ext _ _
    (hom_ext fun a => prod.hom_ext (by
      simp [tuple_base, reassoc_of% @prod.lift_snd, member_fst]) (by
      simp [reassoc_of% @tuple_member, prod.lift_snd, reassoc_of% @prod.lift_fst,
        reassoc_of% @map_member, prod.map_snd]))
    (hom_ext fun a => prod.hom_ext (by
      simp [tuple_base, reassoc_of% @prod.lift_snd, member_fst]) (by
      simp [reassoc_of% @tuple_member, prod.lift_snd, reassoc_of% @prod.lift_fst]))

end coverPower

variable {U m} in
/-- Derived stacks are local along the maps of tuples of `f` if they are along `f × U`. -/
theorem isLocalAlong_coverPower [Algebra ℚ k] {f : Y' ⟶ Y}
    (h : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsLocalAlong (prod.map f (𝟙 U)).hom V)
    {V : Over (animatedAlgebras k)} (hV : IsDerivedStack V) :
    IsLocalAlong (coverPower.map f : coverPower U m Y' ⟶ _).hom V :=
  .of_retractArrow hV.1 ((coverPower.retract f).map (ObjectProperty.ι _))
    (isLocalAlong_prodMap _ h hV)

/-- The points of `Y` over the algebras over which `U` has a point. -/
abbrev coveredBy (U Y : Prestack k) : Set (Y.points _⦋0⦌) :=
  imageVertices (Hom.points (prod.fst Y U))

/-- A left fibration is local along the Čech nerve of `Y × U ⟶ Y` if it does not see the
difference between `Y` and the points over the algebras over which `U` has a point. -/
theorem isLocalAlong_strictCechNerve (U Y : Prestack k) {V : Over (animatedAlgebras k)}
    (hV : leftFibrations V.hom)
    (h : IsLocalAlong (subι Y.proj (InfinityCat.fullSubcomplex Y.points (coveredBy U Y))) V) :
    IsLocalAlong (Over.homMk (strictCechNerve.augmentation (Hom.points (prod.fst Y U))) rfl :
      Over.mk (strictCechNerve.augmentation _ ≫ Y.proj) ⟶ Y.obj) V := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let p := Hom.points (prod.fst Y U)
  let W := InfinityCat.fullSubcomplex Y.points (imageVertices p)
  let g : Over.mk (strictCechNerve.augmentation p ≫ Y.proj) ⟶
      InfinityCat.LeftLocalization.sub Y.proj W := Over.homMk
    (Subcomplex.lift (strictCechNerve.augmentation p) (range_augmentation_le p)) rfl
  have hg : g ≫ subι Y.proj W = Over.homMk (strictCechNerve.augmentation p) rfl := by
    ext1
    exact Subcomplex.lift_ι _ (range_augmentation_le p)
  rw [← hg]
  exact (isLocalAlong_of_descends hV g (descends_lift_augmentation hV.isCoCartesianFibration
    (leftFibrations_points_prodFst Y U) (W.ι ≫ Y.proj))).comp h

/-- **Locality after a cover**: a derived stack is local along `f` if all are along `f × U` and it
does not see the difference between a prestack and its points over the algebras over which `U` has
a point. -/
theorem isLocalAlong_of_prodMap [Algebra ℚ k] (U : Prestack k) {f : Y' ⟶ Y}
    (h : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsLocalAlong (prod.map f (𝟙 U)).hom V)
    {V : Over (animatedAlgebras k)} (hV : IsDerivedStack V)
    (hU : ∀ Z : Prestack k,
      IsLocalAlong (subι Z.proj (InfinityCat.fullSubcomplex Z.points (coveredBy U Z))) V) :
    IsLocalAlong f.hom V := by
  have := animatedAlgebras.quasicategory k
  have key {K L : SSet.{u + 1}} {a : K ⟶ L} {v : L ⟶ (animatedAlgebras k : SSet.{u + 1})}
      {w w' : K ⟶ (animatedAlgebras k : SSet.{u + 1})} (e : w' = w) (e' : a ≫ v = w)
      (H : IsLocalAlong (Over.homMk a e' : Over.mk w ⟶ Over.mk v) V) :
      IsLocalAlong (Over.homMk a (e'.trans e.symm) : Over.mk w' ⟶ Over.mk v) V := by
    subst e
    exact H
  let α : strictFibrePower (Hom.points (prod.fst Y' U)) ⟶
      strictFibrePower (Hom.points (prod.fst Y U)) :=
    { app i := Hom.points (coverPower.map f)
      naturality _ _ _ := rfl }
  have hm := RelativeNerveShift.isLocalAlong_map_of_forall hV.1 α
    (fibrePowerImage (Hom.points (prod.fst Y U))) Y.proj fun i =>
      key (Hom.points_proj (coverPower.map f : coverPower U (AsSmall.down.obj i).unop Y' ⟶ _))
        (Hom.points_proj (coverPower.map f))
        (isLocalAlong_coverPower (m := (AsSmall.down.obj i).unop) h hV)
  let a (Z : Prestack k) :
      Over.mk (strictCechNerve.augmentation (Hom.points (prod.fst Z U)) ≫ Z.proj) ⟶ Z.obj :=
    Over.homMk (strictCechNerve.augmentation (Hom.points (prod.fst Z U))) rfl
  have ha (Z : Prestack k) : IsLocalAlong (a Z) V := isLocalAlong_strictCechNerve U Z hV.1 (hU Z)
  refine (ha Y').of_comp_left ?_
  have hm' := (key (w' := strictCechNerve.augmentation (Hom.points (prod.fst Y' U)) ≫ Y'.proj)
    (by
      rw [← Hom.points_proj f]
      rfl) _ hm).comp (ha Y)
  convert hm' using 1
  ext1
  exact (RelativeNerveShift.map_desc (𝟭 _) α (fibrePowerImage (Hom.points (prod.fst Y U)))
    (α ≫ fibrePowerImage _) fun _ => rfl).symm

end DerivedGeometry.Prestack

end
