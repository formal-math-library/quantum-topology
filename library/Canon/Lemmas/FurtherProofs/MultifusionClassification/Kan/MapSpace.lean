import Canon.CobordismLurie.Equivariant
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.CobordismLurie.Equivariant.Kan
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Parity

/-!
# Spaces of maps of superspaces are homotopy invariant

The space of maps from a superspace to a Kan superspace is a Kan complex, and composition with or
restriction along a weak equivalence of superspaces is a weak equivalence.  So maps of superspaces
are homotopic if they are so after restriction along a weak equivalence.

## Main results

* `FurtherProofs.nonempty_mapSpace_iso`
* `FurtherProofs.kanComplex_mapSpace`
* `FurtherProofs.isWeakEquivalence_mapSpacePost`
* `FurtherProofs.isWeakEquivalence_mapSpacePre`
* `FurtherProofs.homotopic_of_precomp`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

universe u

namespace FurtherProofs

/-- The inverse of `Bℤ/2`, every simplex being its own. -/
instance grpObjBZTwo : GrpObj BZTwo.{u}.X where
  inv := 𝟙 _
  left_inv := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => (Parity.mul_self _).trans
      (show 𝟙 (SingleObj.star Parity.{u}) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ by simp only [Category.id_comp])
  right_inv := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => (Parity.mul_self _).trans
      (show 𝟙 (SingleObj.star Parity.{u}) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ by simp only [Category.id_comp])

/-- `Bℤ/2` acts freely on the product of its universal space with a superspace. -/
theorem isLevelwiseFree_universalSpace_tensor (X : Superspace.{u}) :
    letI := tensorModObj BZTwo.{u}.X (homotopyFixedPoints.universalSpace BZTwo.{u}.X) X.X
    CobordismLurie.IsLevelwiseFree BZTwo.{u}.X
      (homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X) := by
  intro c p g h e
  exact mulApp_right_cancel _ (congrFun (congrArg Prod.fst e) 0)

/-- **Maps of superspaces are homotopy fixed points of all maps**: the space of maps of superspaces
from `X` to `Y` is isomorphic to the homotopy fixed points of the space of all maps, on which `Bℤ/2`
acts by conjugation. -/
theorem nonempty_mapSpace_iso (X Y : Superspace.{u}) [SSet.KanComplex Y.X] :
    Nonempty (Superspace.mapSpace X Y ≅ @homotopyFixedPoints BZTwo.X ((ihom X.X).obj Y.X) _
      (CobordismLurie.mappingSpaceModObj BZTwo.X X.X Y.X)) :=
  ⟨CobordismLurie.equivariantCurryIso BZTwo.X (homotopyFixedPoints.universalSpace BZTwo.X) X.X Y.X⟩

variable (X : Superspace.{u}) {Y Z : Superspace.{u}} [SSet.KanComplex Y.X] [SSet.KanComplex Z.X]

/-- The space of maps of superspaces to a Kan complex is a Kan complex. -/
theorem kanComplex_mapSpace : SSet.KanComplex (Superspace.mapSpace X Y) :=
  letI := tensorModObj BZTwo.{u}.X (homotopyFixedPoints.universalSpace BZTwo.{u}.X) X.X
  CobordismLurie.Equivariant.kanComplex_equivariantHom (isLevelwiseFree_universalSpace_tensor X)

/-- Composition with a weak equivalence of superspaces is a weak equivalence of spaces of maps. -/
theorem isWeakEquivalence_mapSpacePost (g : Y ⟶ Z) (hg : IsEquivariantWeakEquivalence g) :
    IsWeakEquivalence (Superspace.mapSpacePost X g) :=
  letI := tensorModObj BZTwo.{u}.X (homotopyFixedPoints.universalSpace BZTwo.{u}.X) X.X
  CobordismLow.isWeakEquivalence_equivariantPostcomp (isLevelwiseFree_universalSpace_tensor X)
    g.hom hg

/-- Restriction along a weak equivalence of superspaces is a weak equivalence of spaces of maps: by
the exponential law it is composition with the restriction of all maps to the target. -/
theorem isWeakEquivalence_mapSpacePre {X X' : Superspace.{u}} (f : X ⟶ X')
    (hf : IsEquivariantWeakEquivalence f) (Y : Superspace.{u}) [SSet.KanComplex Y.X] :
    IsWeakEquivalence (Superspace.mapSpacePre f Y) := by
  let E := homotopyFixedPoints.universalSpace BZTwo.{u}.X
  let _ := CobordismLurie.mappingSpaceModObj BZTwo.{u}.X X.X Y.X
  let _ := CobordismLurie.mappingSpaceModObj BZTwo.{u}.X X'.X Y.X
  have : IsModHom BZTwo.{u}.X (ihomPrecomp f.hom Y.X) := by
    refine (isModHom_iff_smulApp _ _ _ _).2 fun n g a => ?_
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext p
    exact congrArg (fun q => smulApp _ Y.X (BZTwo.{u}.X.map b g) (a.app c b q))
      (CobordismLow.app_smulApp f.hom (invApp BZTwo.{u}.X (BZTwo.{u}.X.map b g)) p).symm
  have hpost : IsWeakEquivalence
      (CobordismLurie.equivariantPostcompose (G := BZTwo.{u}.X) E (ihomPrecomp f.hom Y.X)) :=
    CobordismLow.isWeakEquivalence_equivariantPostcomp
      (fun _ p => smulApp_universalSpace_injective BZTwo.X p) _
      (by rw [CobordismLow.ihomPrecomp_eq_pre]; exact IsWeakEquivalence.pre_app hf Y.X)
  have e : Superspace.mapSpacePre f Y ≫
      (CobordismLurie.equivariantCurryIso BZTwo.{u}.X E X.X Y.X).hom =
      (CobordismLurie.equivariantCurryIso BZTwo.{u}.X E X'.X Y.X).hom ≫
        CobordismLurie.equivariantPostcompose (G := BZTwo.{u}.X) E (ihomPrecomp f.hom Y.X) := by
    ext n a
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext e
    refine Functor.HomObj.ext (funext fun d => funext fun b' => ?_)
    ext p
    rfl
  refine IsWeakEquivalence.of_comp_right (@isWeakEquivalence_of_isIso _ _ _
    (CobordismLurie.equivariantCurryIso BZTwo.{u}.X E X.X Y.X).isIso_hom) ?_
  rw [e]
  exact (@isWeakEquivalence_of_isIso _ _ _
    (CobordismLurie.equivariantCurryIso BZTwo.{u}.X E X'.X Y.X).isIso_hom).comp hpost

/-- Maps of superspaces are homotopic if they are so after restriction along a weak equivalence. -/
theorem homotopic_of_precomp {X X' : Superspace.{u}} (f : X ⟶ X')
    (hf : IsEquivariantWeakEquivalence f) {g g' : X' ⟶ Y}
    (h : Superspace.Homotopic (f ≫ g) (f ≫ g')) : Superspace.Homotopic g g' :=
  (isWeakEquivalence_mapSpacePre f hf Y).bijective_mapπ₀.injective h

end FurtherProofs
