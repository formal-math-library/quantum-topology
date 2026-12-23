import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.LanglandsStatement.GlobalChain.TowerChains

/-!
# Chains by which one Hecke colour acts are the points of the Hecke stack

When one Hecke colour acts and has all the labels of the module, the chains over the operation are
towers of one modification at all points, which are the points of the Hecke stack.

## Main results

* `LanglandsStatement.HeckeChains.exists_equivalence`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open LanglandsStatement.ChainSteps (IsSteps)
open LanglandsStatement.TowerChains

namespace LanglandsStatement.HeckeChains

variable {k : Type u} [CommRing k] (X G : Over (Spec (CommRingCat.of k))) [GrpObj G]

section Towers

variable [IsSeparated X.hom] (s : ℕ)

/-- Towers of one modification at all points. -/
abbrev OneStep : Type (u + 1) :=
  BundleTower X G (s := s) (m := 1) (ι := fun _ => ULift.{u} (Fin s)) fun _ => ULift.down

/-- The modification of such a tower. -/
abbrev toHecke : OneStep X G s ⥤ HeckePoint (k := CommRingCat.of k) X G (ULift.{u} (Fin s)) :=
  BundleTower.stepFunctor X G _ 0

instance : (toHecke X G s).Faithful where
  map_injective {_ _} f g e := BundleTower.Hom.ext'
    ((BundleTower.stepMap_map f 0).symm.trans ((congrArg HeckePoint.Hom.map e).trans
      (BundleTower.stepMap_map g 0)))
    (Fin.forall_fin_two.2
      ⟨(BundleTower.stepMap_source f 0).symm.trans ((congrArg (fun q =>
        (HeckePoint.Hom.source q).hom) e).trans (BundleTower.stepMap_source g 0)),
      (BundleTower.stepMap_target f 0).symm.trans ((congrArg (fun q =>
        (HeckePoint.Hom.target q).hom) e).trans (BundleTower.stepMap_target g 0))⟩)

instance : (toHecke X G s).Full where
  map_surjective {T T'} q := by
    let f : T ⟶ T' :=
      { map := HeckePoint.Hom.map q
        points_eq j := HeckePoint.Hom.points_eq q ⟨j⟩
        bundle := fun | 0 => HeckePoint.Hom.source q | 1 => HeckePoint.Hom.target q
        exists_step := fun | 0 => ⟨q, rfl, rfl, rfl⟩ }
    exact ⟨f, HeckePoint.Hom.ext (BundleTower.stepMap_map f 0) (BundleTower.stepMap_source f 0)
      (BundleTower.stepMap_target f 0)⟩

instance : (toHecke X G s).EssSurj where
  mem_essImage H := ⟨
    { algebra := H.algebra
      points j := H.points ⟨j⟩
      bundle := fun | 0 => H.source | 1 => H.target
      modification := fun | 0 => H.modification }, ⟨Iso.refl H⟩⟩

instance : (toHecke X G s).IsEquivalence where

end Towers

variable {X G} [IsProper X.hom] {ρ : ModuleOperation.{w}} {a : Fin ρ.src.points.index.card}

/-- The colour is all of the colours that act, in their order. -/
theorem isSteps (ha : ModuleOperation.actingInputs ρ = {a}) : IsSteps fun _ : Fin 1 => a where
  acting := ha.trans Set.range_const.symm
  before_iff i j := iff_of_false (ρ.hom.before_irrefl a) (Subsingleton.elim i j).not_lt

theorem hasLabels (hr : ∀ j, ModuleOperation.Reaches ρ a j) :
    HasLabels (ι := fun _ => ULift.{u} (Fin ρ.tgt.size)) (fun _ => ULift.down)
      fun _ : Fin 1 => a :=
  fun _ => (ULift.down_surjective.range_eq).trans (Set.eq_univ_of_forall hr).symm

/-- **The chains by which one colour acts are the points of the Hecke stack**, over the algebras,
and their bundles before and after the modification are those of the point. -/
theorem exists_equivalence (ha : ModuleOperation.actingInputs ρ = {a})
    (hr : ∀ j, ModuleOperation.Reaches ρ a j) :
    ∃ e : HeckePoint (k := CommRingCat.of k) X G (ULift.{u} (Fin ρ.tgt.size)) ≌
        (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ,
      Nonempty (e.functor ⋙ Functor.Fiber.fiberInclusion ⋙ GlobalChain.toAlgebra ≅
        HeckePoint.toAlgebra (k := CommRingCat.of k) X G _) ∧
      ∀ (H : HeckePoint (k := CommRingCat.of k) X G (ULift.{u} (Fin ρ.tgt.size)))
        (n : GlobalNode (e.functor.obj H).1.operation) (hn : n.punctured = ∅),
        (n.inputs.ncard = 0 → Nonempty ((e.functor.obj H).1.cutBundle n hn ≅
          (heckeSource X G _).obj H)) ∧
        (n.inputs.ncard = 1 → Nonempty ((e.functor.obj H).1.cutBundle n hn ≅
          (heckeModified X G _).obj H)) := by
  refine ⟨equivalence (isSteps ha) (hasLabels hr) (toHecke X G _),
    ⟨equivalenceCompToAlgebra _ _ _ (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans ((BundleTower.stepMap_map f 0).trans (Category.id_comp _).symm))⟩,
    fun H n hn => ?_⟩
  obtain ⟨T, ⟨t⟩, h⟩ := exists_tower (isSteps ha) (hasLabels hr) (toHecke X G _) H
  exact ⟨fun h₀ => (h 0 n hn h₀).map fun e => e ≪≫ (heckeSource X G _).toFunctor.mapIso t,
    fun h₁ => (h 1 n hn h₁).map fun e => e ≪≫ (heckeModified X G _).toFunctor.mapIso t⟩

end LanglandsStatement.HeckeChains

end
