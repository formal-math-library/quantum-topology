import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class

/-!
# The property of being glued from disks

The proofs about manifolds glued from disks use any property of spaces that is the least one which
the disks have and which collar-gluings preserve.  The only such property is that of being a
finitary manifold.

## Main result

* `Published3.Links.GluedClass.isGluedClass_iff`
-/

universe u

open FurtherTheory

namespace Published3.Links.GluedClass

/-- A property of spaces is the least one that holds for the disks and is preserved by
collar-gluings exactly if it is that of being glued from disks. -/
theorem isGluedClass_iff {n : ℕ} {P : ∀ (M : Type u) [TopologicalSpace M], Prop} :
    GluedManifold.IsGluedClass n P ↔
      ∀ (M : Type u) [TopologicalSpace M], P M ↔ IsGluedManifold n M := by
  have h := isGluedClass_isGluedManifold.{u} n
  exact ⟨fun hP M _ => ⟨hP.least _ h.disks h.glue M, h.least _ hP.disks hP.glue M⟩, fun hP =>
    { disks M _ k e := (hP M).2 (.disks k e)
      glue M _ f hf h₁ h₂ h₀ :=
        (hP M).2 (.glue f hf ((hP _).1 h₁) ((hP _).1 h₂) ((hP _).1 h₀))
      least Q hd hg M _ hM := h.least Q hd hg M ((hP M).1 hM) }⟩

end Published3.Links.GluedClass
