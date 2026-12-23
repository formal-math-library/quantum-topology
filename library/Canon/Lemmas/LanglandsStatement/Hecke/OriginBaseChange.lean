import Canon.LanglandsStatement.Hecke.BaseChange
import Canon.Lemmas.RingTheory.NodalLineModule
import Canon.Lemmas.SatakeTheory.Hecke.LoopModification

/-!
# Base change of the twisted Hecke correspondence to the origin of the line

A tuple of constant points of `X` maps the final prestack to that of all tuples. For the group
`𝔾_m` and the origin of the affine line, the modification of the trivial bundle by the coordinate
is the image of a point of the base-changed gerbe of pairs of roots, while points with another tuple
are no images.

## Main definitions

* `LanglandsStatement.constantTuples`: the map of the final prestack given by constant points.
* `LanglandsStatement.originModification`: the modifications of the trivial bundle at the origin.

## Main results

* `LanglandsStatement.exists_heckeGerbeBaseChange_eq_originModification`
* `LanglandsStatement.exists_isEmpty_hom_heckeGerbeBaseChange`
* `LanglandsStatement.exists_rootGerbeBaseChange_not_trivial`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

section General

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} {ι : Type u}

/-- The tuple of the constant points `x`, over every algebra. -/
def constantTuples (x : ι → (𝟙_ (Over (Spec k)) ⟶ X)) :
    (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory where
  obj R := ⟨R, fun i => toUnit ((algSpec k).obj (op R)) ≫ x i⟩
  map f := ⟨f, funext fun i =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x i) (toUnit_unique _ _))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable [GrpObj G] [IsSeparated X.hom] [Fintype ι] {T : ClassicalPrestack k}
  (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- For trivial lines, with the trivial roots, a point of the Hecke stack with a point of `T` over
its tuple is a point of the gerbe. -/
theorem exists_heckeGerbe_trivial (A : (heckeStack X G ι).obj) (b : T.obj)
    (h : (heckePoints X G ι).obj A = g.obj b) :
    ∃ P : (heckeGerbe (StackLine.trivial (bunStack X G)) (StackLine.trivial (heckeStack X G ι))
      (BasedFunctor.id _) g).obj, P.fst.fst.point = A ∧ P.snd = b := by
  let R : CommAlgCat.{u} k := (heckeStack X G ι).p.obj A
  let a : SquareRootPoint ((StackLine.trivial (bunStack X G)).pullback (heckeSource X G ι)) :=
    ⟨A, ModuleCat.of _ R, inferInstanceAs (Module.Invertible _ R), LinearMap.mul _ _,
      fun y => ⟨(1 : R) ⊗ₜ y, one_mul (M := R) y⟩⟩
  let a' : SquareRootPoint ((StackLine.trivial (heckeStack X G ι)).pullback (BasedFunctor.id _)) :=
    ⟨A, ModuleCat.of _ R, inferInstanceAs (Module.Invertible _ R), LinearMap.mul _ _,
      fun y => ⟨(1 : R) ⊗ₜ y, one_mul (M := R) y⟩⟩
  exact ⟨⟨⟨a, a', CategoryTheory.Iso.refl _, IsHomLift.id rfl⟩, b, eqToIso h,
    IsHomLift.eqToHom_domain_lift_id h rfl⟩, rfl, rfl⟩

end General

section Line

open BeilinsonDrinfeldLineWitness SatakeTheory
open scoped MonObj

/-- The origin of the affine line, as a map of the final prestack to tuples with one member. -/
abbrev lineOrigin : (ClassicalPrestack.base ground).toBasedCategory ⥤ᵇ
    (pointsStack line PUnit.{1}).toBasedCategory :=
  constantTuples fun _ => toPoint (𝟙_ (Over (Spec ground))) ≫ evalPoint 0

theorem comp_toPoint_evalPoint (q : point ⟶ 𝟙_ (Over (Spec ground))) (r : ℚ) :
    q ≫ toPoint _ ≫ evalPoint r = evalPoint r := by
  rw [← Category.assoc, Subsingleton.elim (q ≫ toPoint _) (𝟙 point), Category.id_comp]

/-- The modification at the origin of the trivial `𝔾_m`-bundle on the line by an element of the
group off the origin. -/
def originModification (t : graphsComplement lineOriginTuple ⟶ mult) :
    (heckeStack line mult PUnit.{1}).obj :=
  ⟨CommAlgCat.of ℚ ℚ, lineOriginTuple, SchemeTorsor.trivial mult _, SchemeTorsor.trivial mult _,
    offTranslation (graphsComplementι lineOriginTuple) t⟩

/-- The unit of the group gives the bundle without modification. -/
theorem originModification_one : originModification 1 =
    ⟨CommAlgCat.of ℚ ℚ, lineOriginTuple, SchemeTorsor.trivial mult _, SchemeTorsor.trivial mult _,
      CategoryTheory.Iso.refl _⟩ :=
  congrArg (fun m => (⟨CommAlgCat.of ℚ ℚ, lineOriginTuple, SchemeTorsor.trivial mult _,
    SchemeTorsor.trivial mult _, m⟩ : HeckePoint line mult PUnit.{1}))
      (Iso.symm_self_id (trivialRestriction (graphsComplementι lineOriginTuple) 1))

theorem heckePoints_originModification (t : graphsComplement lineOriginTuple ⟶ mult) :
    (heckePoints line mult PUnit.{1}).obj (originModification t) =
      lineOrigin.obj (CommAlgCat.of ℚ ℚ) :=
  congrArg (fun x => (⟨CommAlgCat.of ℚ ℚ, x⟩ : (pointsStack line PUnit.{1}).obj))
    (funext fun _ => (comp_toPoint_evalPoint (toUnit point) 0).symm)

/-- The coordinate gives a modification that no isomorphism of bundles on the line turns into the
identity. -/
theorem exists_isEmpty_hom_originModification :
    ∃ t, IsEmpty (originModification 1 ⟶ originModification t) := by
  obtain ⟨t, ht⟩ := exists_offCoordinate
  refine ⟨t, ⟨fun ⟨f, hf, s, r, hc⟩ => ?_⟩⟩
  obtain ⟨a, ha⟩ := exists_eq_translateMap _ s
  obtain ⟨b, hb⟩ := exists_eq_translateMap _ r
  obtain rfl := SchemeTorsor.MapOver.ext ha
  obtain rfl := SchemeTorsor.MapOver.ext hb
  exact ht a b (((offTranslation_comm_iff (graphsComplementMap_ι _ _ _ _) 1 t a b).1 hc).trans
    ((congrArg (· * _) (MonObj.comp_one _)).trans (one_mul _)))

/-- **The modification by the coordinate after base change**: a point of the gerbe over the origin
whose image over the line is that modification at the origin, which is not trivial. -/
theorem exists_heckeGerbeBaseChange_eq_originModification :
    ∃ (P : (heckeGerbe (StackLine.trivial (bunStack line mult))
        (StackLine.trivial (heckeStack line mult PUnit.{1})) (BasedFunctor.id _)
        (lineOrigin.comp (BasedFunctor.id _))).obj) (t : graphsComplement lineOriginTuple ⟶ mult),
      ((heckeGerbeBaseChange _ _ _ _ lineOrigin).obj P).fst.fst.point = originModification t ∧
        ((heckeGerbeBaseChange _ _ _ _ lineOrigin).obj P).snd =
          lineOrigin.obj (CommAlgCat.of ℚ ℚ) ∧
        IsEmpty (originModification 1 ⟶ originModification t) := by
  obtain ⟨t, ht⟩ := exists_isEmpty_hom_originModification
  obtain ⟨P, hP, hb⟩ := exists_heckeGerbe_trivial (lineOrigin.comp (BasedFunctor.id _))
    (originModification t) (CommAlgCat.of ℚ ℚ) (heckePoints_originModification t)
  exact ⟨P, t, hP, congrArg lineOrigin.obj hb, ht⟩

/-- The gerbe over the line has points that do not come from the origin. -/
theorem exists_isEmpty_hom_heckeGerbeBaseChange :
    ∃ Q : (heckeGerbe (StackLine.trivial (bunStack line mult))
        (StackLine.trivial (heckeStack line mult PUnit.{1})) (BasedFunctor.id _)
        (BasedFunctor.id (pointsStack line PUnit.{1}).toBasedCategory)).obj,
      ∀ P, IsEmpty ((heckeGerbeBaseChange _ _ _ _ lineOrigin).obj P ⟶ Q) := by
  let A : (heckeStack line mult PUnit.{1}).obj :=
    ⟨CommAlgCat.of ℚ ℚ, fun _ => evalPoint 1, SchemeTorsor.trivial mult _,
      SchemeTorsor.trivial mult _, CategoryTheory.Iso.refl _⟩
  obtain ⟨Q, -, hQ⟩ := exists_heckeGerbe_trivial (BasedFunctor.id _) A
    ((heckePoints line mult PUnit.{1}).obj A) rfl
  refine ⟨Q, fun P => ⟨fun m => ?_⟩⟩
  let n : lineOrigin.obj P.snd ⟶ (heckePoints line mult PUnit.{1}).obj A :=
    m.snd ≫ eqToHom hQ
  exact zero_ne_one (evalPoint_injective ((comp_toPoint_evalPoint _ 0).symm.trans
    ((Category.assoc _ _ _).trans (congrFun n.2 PUnit.unit))))

/-- A square root of the trivial line that is not trivial: the line bundle on the nodal cubic. With
a point of the final prestack it goes to the same root with the origin of the line. -/
theorem exists_rootGerbeBaseChange_not_trivial :
    ∃ P : ((squareRootGerbe (StackLine.trivial (ClassicalPrestack.base ground))).prod
        (ClassicalPrestack.base ground)).obj,
      let Q := (rootGerbeBaseChange _ lineOrigin).obj P
      let R := (ClassicalPrestack.base ground).p.obj Q.fst.point
      IsEmpty (Q.fst.root ≃ₗ[R] R) ∧
        Q.snd = lineOrigin.obj (CommAlgCat.of ℚ (NodalCubic.coordinateRing ℚ)) := by
  let R : (ClassicalPrestack.base ground).obj := CommAlgCat.of ℚ (NodalCubic.coordinateRing ℚ)
  let a : SquareRootPoint (StackLine.trivial (ClassicalPrestack.base ground)) :=
    ⟨R, ModuleCat.of (NodalCubic.coordinateRing ℚ) (NodalCubic.lineModule ℚ),
      inferInstanceAs (Module.Invertible (NodalCubic.coordinateRing ℚ) (NodalCubic.lineModule ℚ)),
      NodalCubic.pairing ℚ, NodalCubic.surjective_lift_pairing ℚ⟩
  exact ⟨⟨a, R, CategoryTheory.Iso.refl _, IsHomLift.id rfl⟩,
    NodalCubic.isEmpty_linearEquiv ℚ two_ne_zero, rfl⟩

end Line

end LanglandsStatement

end
