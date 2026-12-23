import Canon.LanglandsStatement.LocalSystemsWithTuples
import Canon.Lemmas.LanglandsStatement.RankOne.ConstantSystem
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries
import Canon.Lemmas.StatementNotions.SpectralLocalisation.ComapEvaluation

/-!
# The values of one local system

With the tuples of points of `X` a local system `g : X_dR ⟶ W` gives local systems with tuples;
restricted to the neighbourhoods of the tuples it has at every entry its value there.

## Main definitions and results

* `LanglandsStatement.atSystem g ι`: the map from the tuples to the local systems with tuples;
* `LanglandsStatement.atSystem_forgetTuple`: without the tuple it is `g`;
* `LanglandsStatement.atSystem_comap_entryValue`: the values of the restrictions of `g`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsSpectral
open SatakeTheory.Tori

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- The tuples, with the local system `g`. -/
def atSystem (g : schemeDeRham X ⟶ W) (ι : Type u) :
    tuplesDeRham X ι ⟶ localSystemsWithTuples X W ι :=
  Prestack.prod.lift (Prestack.toPoint _ ≫ pointOfSystem g) (𝟙 _)

/-- Without the tuple only the local system is left. -/
theorem atSystem_forgetTuple (g : schemeDeRham X ⟶ W) (ι : Type u) :
    atSystem g ι ≫ forgetTuple X W ι = Prestack.toPoint _ ≫ pointOfSystem g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- Restricted along a map `m` from the neighbourhoods of the tuples to `X_dR` and read at an entry,
the local system `g` has the value `g x` at the image `x` of the entry. -/
theorem atSystem_comap_entryValue (g : schemeDeRham X ⟶ W) {ι : Type u}
    {m : (Over.map (tuplesDeRham X ι).proj).obj (incidenceDeRham X ι) ⟶ (schemeDeRham X).obj}
    {i : ι} {x : tuplesDeRham X ι ⟶ schemeDeRham X}
    (hx : Prestack.Hom.points x = entrySection X i ≫ m.left) :
    atSystem g ι ≫ (ObjectProperty.homMk ((Over.map (tuplesDeRham X ι).proj).map
        (mappingFibration.comap _ m W.obj)) : _ ⟶ spreadPrestack X W ι) ≫ entryValue X W i =
      x ≫ g := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  let a := Prestack.Hom.points (atSystem g ι)
  let s := Prestack.Hom.points (pointOfSystem g)
  let e := Prestack.Hom.points x
  have ha : a ≫ pullback.fst _ _ = (tuplesDeRham X ι).proj ≫ s :=
    congrArg Prestack.Hom.points (atSystem_forgetTuple g ι)
  have hc : (a ≫ (mappingFibration.comap _ m W.obj).left) ≫
      (mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι)).hom = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
      (Over.w (mappingFibration.comap (tuplesDeRham X ι).proj m W.obj))).trans
        (pullback.lift_snd _ _ _))
  have he : e ≫ (schemeDeRham X).proj = (tuplesDeRham X ι).proj := Prestack.Hom.points_proj x
  have hs : ((tuplesDeRham X ι).proj ≫ s) ≫ (localSystems X W).proj = (tuplesDeRham X ι).proj :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.Hom.points_proj _)).trans
      (Category.comp_id _))
  have key := mappingFibration.comap_evalMap (tuplesDeRham X ι).proj m (W := W.obj)
    (N := (schemeDeRham X).obj) (N₁ := incidenceDeRham X ι) a (entrySection X i)
    (hc.trans (entrySection_hom X i).symm) ((congrArg (· ≫ _) ha).trans
      (hs.trans (he.symm.trans (congrArg (· ≫ _) hx))))
  refine Eq.trans ?_ (key.trans (Eq.trans ?_
    (congrArg (fun f : schemeDeRham X ⟶ W => e ≫ f.hom.left) (lift_pointOfSystem_eval g))))
  · refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.comp_id _).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ entrySection X i) hc).trans
          ((Category.id_comp _).trans (pullback.lift_snd _ _ _).symm))))
  · refine (congrArg (· ≫ (universalLocalSystem X W).left) (pullback.hom_ext ?_ ?_)).trans
      (Category.assoc e _ _)
    · refine (pullback.lift_fst _ _ _).trans (ha.trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
      exact (congrArg (· ≫ s) he.symm).trans ((Category.assoc _ _ _).trans
        (congrArg (e ≫ ·) (pullback.lift_fst _ _ _).symm))
    · refine (pullback.lift_snd _ _ _).trans (hx.symm.trans (Eq.trans ?_
        (Category.assoc _ _ _).symm))
      exact (Category.comp_id _).symm.trans (congrArg (e ≫ ·) (pullback.lift_snd _ _ _).symm)

end LanglandsStatement

end
