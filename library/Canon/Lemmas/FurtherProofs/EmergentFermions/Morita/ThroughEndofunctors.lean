/-
Endofunctors of a module 2-category that pass through the acting 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerModifications
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FreeMaps
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchange

/-!
# Endofunctors through the acting 2-category

A linear module 2-functor `G` from a module 2-category `M` over `C` to `C` gives the endofunctors
`n ↦ G n ▷ m` of `M`, which are functorial in the object `m`. An endofunctor `T` of `M` over these
endofunctors has therefore 1-morphisms `G (T n) ▷ m ⟶ T (G n ▷ m)` that are natural in `m`.

* `FurtherProofs.EmergentFermions.through`: the endofunctor of an object.
* `FurtherProofs.EmergentFermions.throughMap`, `FurtherProofs.EmergentFermions.throughMap₂`,
  `FurtherProofs.EmergentFermions.throughId`, `FurtherProofs.EmergentFermions.throughComp`: its
  functoriality.
* `FurtherProofs.EmergentFermions.absorbTrans`: the 1-morphisms as a transformation.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (overCell_compOver_iff overCell_idOver_iff)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)

/-- The endofunctor `n ↦ G n ▷ m`. -/
def through (m : M) : LinearModuleEnd k A :=
  ⟨G.comp (A.freeFunctor m), isLinear_comp k hG (A.freeFunctor_isLinear m k)⟩

/-- The transformation `𝟙 ▷ x` of a 1-morphism. -/
def throughMap {m m' : M} (x : m ⟶ m') : through hG m ⟶ through hG m' :=
  InducedBicategory.mkHom (ModuleTwoFunctor.Transformation.preWhisker G (A.freeMap x))

/-- The modification `𝟙 ▷ η` of a 2-morphism. -/
def throughMap₂ {m m' : M} {x x' : m ⟶ m'} (η : x ⟶ x') : throughMap hG x ⟶ throughMap hG x' :=
  InducedBicategory.mkHom₂ ⟨⟨⟨fun n => (A.actBy (G.obj n)).map₂ η,
    fun f => (A.freeMap₂ η).1.as.naturality (G.map f)⟩⟩,
    ModuleTwoFunctor.preWhisker_mem G (A.freeMap₂ η).2⟩

/-- The transformation of an identity. -/
def throughId (m : M) : throughMap hG (𝟙 m) ≅ 𝟙 (through hG m) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun n => A.actIdIso (G.obj n) m)
      fun f => (A.freeMapId m).hom.1.as.naturality (G.map f)) fun c n => by
        have h := ModuleTwoFunctor.preWhisker_mem G (A.freeMapId m).hom.2 c n
        exact (congrArg (fun t => G.compχApp (A.freeFunctor m) c n ◁
          (A.actIdIso (G.obj (A.actObj c n)) m).hom ≫ t)
          (ModuleTwoFunctor.preWhiskerId_mem G (A.freeFunctor m) c n).symm).trans h)

/-- The transformation of a composite. -/
def throughComp {m m' m'' : M} (x : m ⟶ m') (x' : m' ⟶ m'') :
    throughMap hG (x ≫ x') ≅ throughMap hG x ≫ throughMap hG x' :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun n => (A.mergeRight (G.obj n) x x').symm)
      fun f => (A.freeMapComp x x').hom.1.as.naturality (G.map f)) fun c n => by
        have h := ModuleTwoFunctor.preWhisker_mem G (A.freeMapComp x x').hom.2 c n
        exact (congrArg (fun t => G.compχApp (A.freeFunctor m) c n ◁
          (A.mergeRight (G.obj (A.actObj c n)) x x').inv ≫ t)
          (((throughMap hG x).hom.compComparison_hom (throughMap hG x').hom c n).trans
            (ModuleTwoFunctor.preWhiskerComp_mem G (A.freeMap x) (A.freeMap x') c n).symm)).trans h)

variable (T : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (n : M)

/-- The exchange of `T` with the endofunctors `G - ▷ m`, as a transformation in `m`. -/
def absorbTrans : A.actBy (G.obj (T.obj n)) ⟶ (A.actBy (G.obj n)).comp T.toPseudofunctor where
  app m := T.χApp (through hG m) n
  naturality x := exchangeSquare T (throughMap hG x) n
  naturality_naturality η := exchangeSquare_map₂ T (throughMap₂ hG η) n
  naturality_id m := by
    have h := exchangeSquare_map₂ T (throughId hG m).hom n
    rw [exchangeSquare_id] at h
    have h' := overCell_idOver_iff.1 h
    have e₁ := actBy_mapId A (G.obj (T.obj n)) m
    have e₂ : (((A.actBy (G.obj n)).comp T.toPseudofunctor).mapId m).hom =
        T.map₂ (A.actIdIso (G.obj n) m).hom ≫ (T.mapId (A.actObj (G.obj n) m)).hom :=
      congrArg (fun t => T.map₂ t ≫ (T.mapId (A.actObj (G.obj n) m)).hom)
        (actBy_mapId A (G.obj n) m)
    rw [e₁, e₂]
    exact h'
  naturality_comp x x' := by
    have h := exchangeSquare_map₂ T (throughComp hG x x').hom n
    rw [exchangeSquare_comp] at h
    have h' := overCell_compOver_iff.1 h
    have e₁ : ((A.actBy (G.obj (T.obj n))).mapComp x x').hom =
      (A.mergeRight (G.obj (T.obj n)) x x').inv := congrArg Iso.inv (A.actBy_mapComp _ x x')
    have e₂ : (((A.actBy (G.obj n)).comp T.toPseudofunctor).mapComp x x').hom =
        T.map₂ (A.mergeRight (G.obj n) x x').inv ≫
          (T.mapComp ((A.actBy (G.obj n)).map x) ((A.actBy (G.obj n)).map x')).hom :=
      congrArg (fun t => T.map₂ t ≫ (T.mapComp ((A.actBy (G.obj n)).map x) _).hom)
        (congrArg Iso.inv (A.actBy_mapComp _ x x'))
    rw [e₁, e₂]
    exact h'

end FurtherProofs.EmergentFermions

end
