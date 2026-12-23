import Canon.HomologyTheories.Proofs.Surface.Decomposition
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Basic

/-!
# Surfaces with a finite good cover are glued from disks

## Main result

* `FurtherTheory.GluedManifold.IsGluedClass.of_isFinitaryManifold_two`
-/

universe u

open FactorizationHomology HomologyTheories

namespace FurtherTheory.GluedManifold.IsGluedClass

/-- **Every surface with a finite good cover** is glued from disks. -/
theorem of_isFinitaryManifold_two {P : ∀ (M : Type u) [TopologicalSpace M], Prop} {M : Type u}
    [TopologicalSpace M] (hP : IsGluedClass 2 P) (h : IsFinitaryManifold 2 M) : P M :=
  isBuiltFromDisks_mfld ⟨TopCat.of M, h⟩ (fun N => P N)
    { disk := fun D m e => hP.disks D m e
      sigma := fun _ _ e hX => hP.sigma hX e
      gluing := fun N f hf _ _ _ h₁ h₂ h₀ => hP.glue N f hf h₁ h₂ h₀ } _ ⟨Homeomorph.refl _⟩

end FurtherTheory.GluedManifold.IsGluedClass
