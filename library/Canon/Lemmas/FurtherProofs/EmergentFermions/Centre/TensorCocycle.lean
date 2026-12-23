/-
The cocycle law of a composite half-braiding.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CocycleIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.MergeCore
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.RegroupTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitNatural

/-!
# The cocycle law of a composite half-braiding

The composite of two half-braidings of linear module endofunctors is a half-braiding: its
monoidality cells obey the cocycle law. At an object the law says that two products of three factors
are merged in either order, which follows from the law of the two factors and the naturality of the
first.

* `FurtherProofs.EmergentFermions.cocycle_tensorMonoidality_oppEnd`: the law.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A}

/-- **The cocycle law of a composite half-braiding.** -/
theorem cocycle_tensorMonoidality_oppEnd (h : TwoHalfBraiding (OppEnd.monoidal k A) a)
    (g : TwoHalfBraiding (OppEnd.monoidal k A) b) (X Y Z : LinearModuleEnd k A) :
    cocycleA (OppEnd.monoidal k A).pentagonator (tensorFamilySquares h.squares g.squares)
        (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality) X Y Z =
      cocycleB (OppEnd.monoidal k A).pentagonator
        (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality)
        X Y Z := by
  refine (cocycle_iff k A (tensorFamilySquares h.squares g.squares) _ X Y Z).2 fun m => ?_
  have lh := (cocycle_iff k A h.squares h.monoidality X Y Z).1 (h.cocycle X Y Z) (b.1.obj m)
  have lg := (cocycle_iff k A g.squares g.monoidality X Y Z).1 (g.cocycle X Y Z) m
  let S := tensorAssociator k A
  have H := core_cocycleTransport (Q := M) (P := M) X.1.toPseudofunctor
    (regroupIso_tensorFamilySquares k A h.squares g.squares X Y Z m)
    (splitIso_tensorMonoidality k A h.monoidality g.monoidality (S.tensorObj X Y) Z m)
    (splitIso_tensorMonoidality k A h.monoidality g.monoidality X Y (Z.1.obj m))
    (splitIso_tensorMonoidality k A h.monoidality g.monoidality X (S.tensorObj Y Z) m)
    (splitIso_tensorMonoidality k A h.monoidality g.monoidality Y Z m)
  let sg := splitIso k A (g.monoidality Y Z) m
  let c := a.1.toPseudofunctor.map₂Iso sg ≪≫ a.1.mapComp _ _
  have hg := core_mapCocycle (Q := M) (P := M) (R := M) a.1.toPseudofunctor X.1.toPseudofunctor lg
  have hNl := squareComm_splitIso k A (h.monoidality X Y) ((g.app Z).hom.trans.app m)
  have hNr := core_legsComm_naturality (Q := M) (P := M) (h.app X).hom.trans sg
  have hτ := core_mapMerge (Q := M) (P := M) X.1.toPseudofunctor c
    (splitIso k A (h.monoidality Y Z) (b.1.obj m)) (readMiddle k A h.app g.app Y Z m)
    (Y.1.mapComp _ _)
  exact H (core_tensorCocycle (Q := M) _ _ _ _ _ _ _
    (splitIso k A (h.monoidality X Y) (Z.1.obj (b.1.obj m))) _
    (X.1.toPseudofunctor.map₂Iso (splitIso k A (h.monoidality Y Z) (b.1.obj m)) ≪≫
      X.1.mapComp _ _) _ (X.1.toPseudofunctor.map₂Iso c ≪≫ X.1.mapComp _ _) _
    ((h.app X).hom.trans.naturality (Y.1.map ((g.app Z).hom.trans.app m)))
    (X.1.toPseudofunctor.mapSquare (readMiddle k A h.app g.app Y Z m)) _ _ _ _ _ _ hg lh hNl
    (hNr.of_eq rfl (congrArg Iso.hom (core_compSplit (P := M) (Q := M) (R := M)
      X.1.toPseudofunctor a.1.toPseudofunctor sg))) hτ)

end FurtherProofs.EmergentFermions

end
