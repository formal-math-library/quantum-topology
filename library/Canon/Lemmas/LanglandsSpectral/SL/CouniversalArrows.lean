import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Couniversal arrows

An arrow out of a value of a functor through which all such arrows factor uniquely is a universal
arrow of the opposite functor.  For a left adjoint it is an arrow with invertible transpose, and
base change of right adjoints makes a square carry one of them to one for the other side.

## Main results

* `LanglandsSpectral.isUniversalArrowTo_op_iff_bijective`,
  `LanglandsSpectral.isUniversalArrowTo_op_iff`: couniversal arrows.
* `LanglandsSpectral.isUniversalArrowTo_op_of_square`: squares with base change.
* `LanglandsSpectral.isUniversalArrowTo_op_of_equivalences`: transfer along equivalences.
-/

open CategoryTheory Opposite

namespace LanglandsSpectral

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

/-- Universal arrows of the opposite functor are the arrows through which those out of values
factor uniquely. -/
theorem isUniversalArrowTo_op_iff_bijective {F : C ⥤ D} {M : C} {y : D} (η : F.obj M ⟶ y) :
    F.op.IsUniversalArrowTo (N := op M) η.op ↔
      ∀ Z, Function.Bijective fun φ : Z ⟶ M => F.map φ ≫ η := by
  have key : ∀ Z, (Function.Bijective fun φ : op M ⟶ op Z => η.op ≫ F.op.map φ) ↔
      Function.Bijective fun φ : Z ⟶ M => F.map φ ≫ η := fun Z => by
    rw [show (fun φ : op M ⟶ op Z => η.op ≫ F.op.map φ) = Quiver.Hom.opEquiv ∘
      (fun φ => F.map φ ≫ η) ∘ Quiver.Hom.opEquiv.symm from funext fun φ => rfl,
      Equiv.comp_bijective, Equiv.bijective_comp]
  exact ⟨fun h Z => (key Z).1 (h (op Z)), fun h W => (key W.unop).2 (h W.unop)⟩

/-- For a left adjoint an arrow is couniversal exactly when its transpose is invertible. -/
theorem isUniversalArrowTo_op_iff {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {M : C} {y : D}
    (η : F.obj M ⟶ y) :
    F.op.IsUniversalArrowTo (N := op M) η.op ↔ IsIso (adj.homEquiv M y η) := by
  refine (adj.op.isUniversalArrowTo_iff (N := op M) η.op).trans ?_
  rw [show (adj.op.homEquiv (op y) (op M)).symm η.op = (adj.homEquiv M y η).op from
    (adj.op.homEquiv_counit _ _ _).trans
      (congrArg Quiver.Hom.op (adj.homEquiv_unit M y η)).symm]
  exact isIso_op_iff _

/-- **A square that carries the counit to a couniversal arrow carries every one to one.** -/
theorem isUniversalArrowTo_op_of_square {P : C ⥤ D} {G : D ⥤ C} (adj : P ⊣ G) {P' : C' ⥤ D'}
    {S : C ⥤ C'} {A : D ⥤ D'} (e : P ⋙ A = S ⋙ P') {y : D}
    (h : P'.op.IsUniversalArrowTo (N := op (S.obj (G.obj y)))
      (eqToHom (Functor.congr_obj e (G.obj y)).symm ≫ A.map (adj.counit.app y)).op)
    {M : C} {η : P.obj M ⟶ y} (hη : P.op.IsUniversalArrowTo (N := op M) η.op) :
    P'.op.IsUniversalArrowTo (N := op (S.obj M))
      (eqToHom (Functor.congr_obj e M).symm ≫ A.map η).op := by
  have e' : P.op ⋙ A.op = S.op ⋙ P'.op := congrArg Functor.op e
  have hc : P.op.IsUniversalArrowTo (N := op (G.obj y)) (adj.counit.app y).op :=
    adj.op.isUniversalArrowTo_unit (op y)
  have := Functor.IsUniversalArrowTo.map_of_unique e' hc hη (by simpa using h)
  simpa using this

/-- **Couniversality across a square transfers along equivalences of the targets.** -/
theorem isUniversalArrowTo_op_of_equivalences {E E' : Type*} [Category* E] [Category* E']
    {P : C ⥤ D} {I : D ⥤ E} [I.IsEquivalence] {F : C ⥤ E} (eI : P ⋙ I = F) {P' : C' ⥤ D'}
    {J : D' ⥤ E'} [J.IsEquivalence] {F' : C' ⥤ E'} (eJ : P' ⋙ J = F') {S : C ⥤ C'}
    {A : D ⥤ D'} (eA : P ⋙ A = S ⋙ P') {T : E ⥤ E'} (eV : A ⋙ J = I ⋙ T)
    (e : F ⋙ T = S ⋙ F') {M : C}
    (h : ∀ (y : D) (η : P.obj M ⟶ y), P.op.IsUniversalArrowTo (N := op M) η.op →
      P'.op.IsUniversalArrowTo (N := op (S.obj M))
        (eqToHom (Functor.congr_obj eA M).symm ≫ A.map η).op)
    {y : E} (θ : F.obj M ⟶ y) (hθ : F.op.IsUniversalArrowTo (N := op M) θ.op) :
    F'.op.IsUniversalArrowTo (N := op (S.obj M))
      (eqToHom (Functor.congr_obj e M).symm ≫ T.map θ).op := by
  subst eI eJ
  let i := I.objObjPreimageIso y
  obtain ⟨η, hη⟩ := I.map_surjective (θ ≫ i.inv)
  have hθ' := (isUniversalArrowTo_op_iff_bijective θ).1 hθ
  have hηP : P.op.IsUniversalArrowTo (N := op M) η.op := by
    refine (isUniversalArrowTo_op_iff_bijective η).2 fun Z => ?_
    have hI : Function.Bijective fun m : P.obj Z ⟶ I.objPreimage y => I.map m ≫ i.hom :=
      i.homToEquiv.bijective.comp ⟨I.map_injective, I.map_surjective⟩
    refine (Function.Bijective.of_comp_iff' hI _).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) (hθ' Z)
    simp [hη]
  have hu := (isUniversalArrowTo_op_iff_bijective _).1 (h _ η hηP)
  refine (isUniversalArrowTo_op_iff_bijective _).2 fun Z => ?_
  let c := eqToIso (Functor.congr_obj eV (I.objPreimage y)) ≪≫ T.mapIso i
  have hJ : Function.Bijective fun m : P'.obj Z ⟶ A.obj (I.objPreimage y) => J.map m ≫ c.hom :=
    c.homToEquiv.bijective.comp ⟨J.map_injective, J.map_surjective⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) (hJ.comp (hu Z))
  have hT : T.map θ = T.map (I.map η) ≫ T.map i.hom := by
    rw [← T.map_comp, hη, Category.assoc, i.inv_hom_id, Category.comp_id]
  have hV : J.map (A.map η) = eqToHom (Functor.congr_obj eV (P.obj M)) ≫ T.map (I.map η) ≫
      eqToHom (Functor.congr_obj eV (I.objPreimage y)).symm := Functor.congr_hom eV η
  simp [c, hT, hV, eqToHom_map]

end LanglandsSpectral
