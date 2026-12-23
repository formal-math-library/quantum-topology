import Canon.Lemmas.LanglandsStatement.GlobalChain.TowerChains

/-!
# Chains without modifications are bundles on the curve

When no Hecke colour acts and the module has no labels, the chains over the operation are towers of
no modifications, which are the points of the stack of bundles.

## Main results

* `LanglandsStatement.BundleChains.exists_equivalence`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open LanglandsStatement.ChainSteps (IsSteps)
open LanglandsStatement.TowerChains

namespace LanglandsStatement.BundleChains

variable {k : Type u} [CommRing k] (X G : Over (Spec (CommRingCat.of k))) [GrpObj G]

section Towers

variable [IsSeparated X.hom] (s : ℕ)

/-- Towers without modifications. -/
abbrev NoStep : Type (u + 1) :=
  BundleTower X G (s := s) (m := 0) (ι := fun _ => PEmpty.{u + 1}) fun _ => PEmpty.elim

/-- The bundle of such a tower. -/
def toBundle : NoStep X G s ⥤ BunPoint (k := CommRingCat.of k) X G where
  obj T := ⟨T.algebra, T.bundle 0⟩
  map f := ⟨BundleTower.Hom.map f, BundleTower.Hom.bundle f 0⟩

instance : (toBundle X G s).Faithful where
  map_injective {_ _} f g e := BundleTower.Hom.ext' (congrArg BunPoint.Hom.map e) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact congrArg (fun q => (BunPoint.Hom.torsor q).hom) e

variable [IsEmpty (Fin s)]

instance : (toBundle X G s).Full where
  map_surjective q := ⟨⟨BunPoint.Hom.map q, isEmptyElim, fun | 0 => BunPoint.Hom.torsor q,
    fun i => i.elim0⟩, rfl⟩

instance : (toBundle X G s).EssSurj where
  mem_essImage B := ⟨⟨B.algebra, isEmptyElim, fun _ => B.torsor, fun i => i.elim0⟩, ⟨Iso.refl B⟩⟩

instance : (toBundle X G s).IsEquivalence where

end Towers

variable {X G} [IsProper X.hom] {ρ : ModuleOperation.{w}}

/-- No colour acts. -/
theorem isSteps (ha : ModuleOperation.actingInputs ρ = ∅) :
    IsSteps (m := 0) (ρ := ρ) fun i => i.elim0 where
  acting := ha.trans (Set.range_eq_empty _).symm
  before_iff i := i.elim0

/-- **The chains without modifications are the bundles on the curve**, over the algebras. -/
theorem exists_equivalence (ha : ModuleOperation.actingInputs ρ = ∅) (hs : ρ.tgt.size = 0) :
    ∃ e : BunPoint (k := CommRingCat.of k) X G ≌
        (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ,
      Nonempty (e.functor ⋙ Functor.Fiber.fiberInclusion ⋙ GlobalChain.toAlgebra ≅
        BunPoint.toAlgebra (k := CommRingCat.of k) X G) ∧
      ∀ (B : BunPoint (k := CommRingCat.of k) X G) (n : GlobalNode (e.functor.obj B).1.operation)
        (hn : n.punctured = ∅), Nonempty ((e.functor.obj B).1.cutBundle n hn ≅ B) := by
  have : IsEmpty (Fin ρ.tgt.size) := hs ▸ Fin.isEmpty
  have hl : HasLabels (ρ := ρ) (ι := fun _ : Fin 0 => PEmpty.{u + 1}) (fun _ => PEmpty.elim)
      fun i => i.elim0 := fun i => i.elim0
  refine ⟨equivalence (isSteps ha) hl (toBundle X G _),
    ⟨equivalenceCompToAlgebra _ _ _ (Iso.refl _)⟩, fun B n hn => ?_⟩
  obtain ⟨T, ⟨t⟩, h⟩ := exists_tower (isSteps ha) hl (toBundle X G _) B
  have hn' : n.inputs = ∅ := Set.subset_empty_iff.1 (n.inputs_subset.trans ha.le)
  exact (h 0 n hn (hn' ▸ Set.ncard_empty _)).map fun e => e ≪≫ t

end LanglandsStatement.BundleChains

end
