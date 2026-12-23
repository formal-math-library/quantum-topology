/-
The universal connection as a morphism of prestacks in groupoids.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.UniversalConnection

/-!
# The universal connection as a morphism of prestacks

`connectionDomain` is the Lie algebra times the de Rham prestack of the punctured line on ordinary
algebras, `R ↦ 𝔤(R) × (R_red)ˣ`, acted on by `G` through the adjoint action. A unit of `R_red`
lifts to one of `R`, and any two lifts differ by nilpotents, so choosing lifts gives a strict
morphism of prestacks `connectionMap : [(𝔤 × 𝔾ₘ,dR)/G] → pt/G` over algebras. Its restriction
along the origin is the projection, strictly, so it glues with the trivial local systems on the two
affine lines of the projective line.

## Main definitions

* `LanglandsStatement.ProjectiveLine.connectionMap`

## Main results

* `LanglandsStatement.ProjectiveLine.originMap_comp_connectionMap`
-/

noncomputable section

open CategoryTheory DerivedGeometry HopfAlgebra

universe u

namespace LanglandsStatement.ProjectiveLine

variable (k : Type u) [CommRing k]

/-- The map of reduced algebras of a map of algebras. -/
def reducedMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (R : Type u) ⧸ nilradical (R : Type u) →+* (S : Type u) ⧸ nilradical (S : Type u) :=
  Ideal.quotientMap (nilradical (S : Type u)) f.hom.toRingHom fun r hr => mem_nilradical.2 <| by
    simpa using (mem_nilradical.1 hr).map f.hom

/-- The units of the reduced algebra. -/
def reducedUnitsFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := ((R : Type u) ⧸ nilradical (R : Type u))ˣ
  map {R S} f := TypeCat.ofHom fun x => Units.map (reducedMap k f).toMonoidHom x
  map_id R := ConcreteCategory.hom_ext _ _ fun x => Units.ext <| by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x : (R : Type u) ⧸ nilradical (R : Type u))
    simp [reducedMap, ← hr]
  map_comp {R S T} f g := ConcreteCategory.hom_ext _ _ fun x => Units.ext <| by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x : (R : Type u) ⧸ nilradical (R : Type u))
    simp [reducedMap, ← hr]

variable (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The product of the Lie algebra and the units of the reduced algebra. -/
def connectionSpace : CommAlgCat.{u} k ⥤ Type u where
  obj R := (lieAlgebraFunctor k H).obj R × (reducedUnitsFunctor k).obj R
  map f := TypeCat.ofHom fun p =>
    ((lieAlgebraFunctor k H).map f p.1, (reducedUnitsFunctor k).map f p.2)
  map_id R := ConcreteCategory.hom_ext _ _ fun p => by
    simp only [(lieAlgebraFunctor k H).map_id, (reducedUnitsFunctor k).map_id]
    rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p => by
    simp only [(lieAlgebraFunctor k H).map_comp, (reducedUnitsFunctor k).map_comp]
    rfl

/-- The adjoint action on the product. -/
def connectionAct (R : CommAlgCat.{u} k) :
    HopfAlgebra.Points k H R →* Function.End ((connectionSpace k H).obj R) where
  toFun g := fun p : (lieAlgebraFunctor k H).obj R × (reducedUnitsFunctor k).obj R =>
    (conjugateByConstant k H R g p.1, p.2)
  map_one' := funext fun p : (lieAlgebraFunctor k H).obj R × (reducedUnitsFunctor k).obj R =>
    Prod.ext (conjugateByConstant_one k H R p.1) rfl
  map_mul' g h := funext fun p : (lieAlgebraFunctor k H).obj R × (reducedUnitsFunctor k).obj R =>
    Prod.ext (conjugateByConstant_mul k H R g h p.1) rfl

/-- The Lie algebra times the de Rham prestack of the punctured line, with the adjoint action. -/
def connectionDomain : ActedFunctor (affineGroupFunctor k H) where
  space := connectionSpace k H
  act R := connectionAct k H R
  natural {R _} f g p :=
    Prod.ext ((adjointActedFunctor k H).natural f g
      (show (lieAlgebraFunctor k H).obj R × (reducedUnitsFunctor k).obj R from p).1) rfl

variable {k H}

/-- The Lie algebra part of a point of the domain. -/
abbrev vectorPart (a : ActedFunctor.QuotientPoint (connectionDomain k H)) :
    (pointReduction k H a.base).ker :=
  (show (pointReduction k H a.base).ker × (reducedUnitsFunctor k).obj a.base from a.point).1

/-- The unit part of a point of the domain. -/
abbrev unitPart (a : ActedFunctor.QuotientPoint (connectionDomain k H)) :
    ((a.base : Type u) ⧸ nilradical (a.base : Type u))ˣ :=
  (show (pointReduction k H a.base).ker × (reducedUnitsFunctor k).obj a.base from a.point).2

/-- A unit of the reduced algebra lifts to a unit. -/
theorem exists_lift_unit (R : CommAlgCat.{u} k)
    (x : (reducedUnitsFunctor k).obj R) :
    ∃ t : (R : Type u)ˣ, Ideal.Quotient.mk (nilradical (R : Type u)) (t : R) =
      (x : ((R : Type u) ⧸ nilradical (R : Type u))ˣ).val := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (x : ((R : Type u) ⧸ nilradical (R : Type u))ˣ).val
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
    (x : ((R : Type u) ⧸ nilradical (R : Type u))ˣ).inv
  have h : r * s - 1 ∈ nilradical (R : Type u) := by
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_mul, hr, hs, map_one]
    exact (x : ((R : Type u) ⧸ nilradical (R : Type u))ˣ).val_inv
  exact ⟨(isUnit_of_mul_isUnit_left (y := s)
    (by simpa using (mem_nilradical.1 h).isUnit_add_one)).unit, hr⟩

/-- The point with a chosen lift. -/
def liftPoint (a : ActedFunctor.QuotientPoint (connectionDomain k H)) : LiftedPoint k H :=
  ⟨⟨a.base, vectorPart a⟩, Classical.choose (exists_lift_unit a.base (unitPart a))⟩

variable (k H)

/-- Choosing lifts, as a functor. -/
def liftFunctor : ActedFunctor.QuotientPoint (connectionDomain k H) ⥤ LiftedPoint k H where
  obj a := liftPoint a
  map {a b} f :=
    { point := ⟨f.base, f.elem, congrArg (fun p : (pointReduction k H b.base).ker × (reducedUnitsFunctor k).obj b.base => p.1) f.act_map⟩
      lift := by
        refine mem_nilradical.1 ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 ?_)
        have h2 := congrArg (fun p : (pointReduction k H b.base).ker × (reducedUnitsFunctor k).obj b.base =>
          (p.2 : ((b.base : Type u) ⧸ nilradical (b.base : Type u))ˣ).val)
          f.act_map
        have ha := Classical.choose_spec (exists_lift_unit a.base (unitPart a))
        refine (Classical.choose_spec (exists_lift_unit b.base (unitPart b))).trans (h2.symm.trans ?_)
        show reducedMap k f.base (unitPart a).val = _
        rw [← ha]
        rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable [Algebra ℚ k]

/-- The universal connection as a morphism of prestacks in groupoids. -/
def connectionMap : (ClassicalPrestack.quotient (connectionDomain k H)).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.classifying (affineGroupFunctor k H)).toBasedCategory where
  toFunctor := liftFunctor k H ⋙ universalConnection k H
  w := rfl

/-- The point times the de Rham prestack of the punctured line, with the trivial action. -/
def originDomain : ActedFunctor (affineGroupFunctor k H) where
  space := reducedUnitsFunctor k
  act _ := 1
  natural _ _ _ := rfl

/-- The origin times the identity. -/
def originHom : (originDomain k H).Hom (connectionDomain k H) where
  toNatTrans :=
    { app := fun R => TypeCat.ofHom fun x => ((1 : (pointReduction k H R).ker), x)
      naturality := fun R S f => ConcreteCategory.hom_ext _ _ fun x =>
        congrArg (fun q : (lieAlgebraFunctor k H).obj S => (q, (reducedUnitsFunctor k).map f x))
          (NatTrans.naturality_apply (zeroSection k H).toNatTrans f PUnit.unit) }
  equivariant R g x := Prod.ext ((zeroSection k H).equivariant R g PUnit.unit) rfl

/-- The projection to the classifying prestack. -/
def originProjection : (originDomain k H).Hom (ActedFunctor.point (affineGroupFunctor k H)) where
  toNatTrans :=
    { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
      naturality := fun _ _ _ => rfl }
  equivariant _ _ _ := rfl

/-- At the origin the universal connection is the projection. -/
theorem originMap_comp_connectionMap :
    (ClassicalPrestack.quotientMap (originHom k H)).toFunctor ⋙ (connectionMap k H).toFunctor =
      (ClassicalPrestack.quotientMap (originProjection k H)).toFunctor := by
  refine CategoryTheory.Functor.hext (fun a => rfl) fun a b f => heq_of_eq ?_
  exact ActedFunctor.QuotientPoint.Hom.ext rfl
    (elem_universalConnection_of_form_eq_zero _ form_tangentVector_one)

end LanglandsStatement.ProjectiveLine
