/-
Covers of a surface by disjoint planes and the category of disjoint unions of disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskShrink
import Canon.Published2.SurfaceFamily

/-!
# Covers of a surface by disjoint planes

In the proofs a union of discs comes with a choice of disjoint embedded planes that cover it
(`Bridge.DiskCover`).  The surfaces for which such a choice exists are the objects of the official
category `Published2.DiskSurface` of finite disjoint unions of disks without boundary.

## Main result

* `Published2.Links.FactorizationHomology.nonempty_diskCover_iff`
-/

universe w

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology

/-- **Covers by disjoint planes.**  An oriented surface is covered by finitely many disjoint
embedded planes exactly when it is an object of the official category of finite disjoint unions of
planes. -/
theorem nonempty_diskCover_iff (D : Surface.{w} false) :
    Nonempty (Bridge.DiskCover D) ↔ ∃ X : DiskSurface.{w} false false, X.toSurface = D := by
  refine ⟨fun ⟨c⟩ => ⟨⟨D, c.card, fun _ => ∅, c.emb, fun _ => Finset.mem_singleton_self _,
    fun _ => trivial, c.disjoint, c.cover⟩, rfl⟩, ?_⟩
  rintro ⟨X, rfl⟩
  exact Bridge.nonempty_diskCover X.2

end Published2.Links.FactorizationHomology
