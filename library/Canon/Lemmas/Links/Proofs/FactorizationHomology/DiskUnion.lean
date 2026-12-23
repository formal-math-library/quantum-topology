import Canon.HomologyTheories.Proofs.Model.Category
import Canon.Published3.FactorizationHomology.DiskUnions

/-!
# Disjoint unions of disks

The topological category `HomologyTheories.MfldCat n` of finitary manifolds has a property of being
a disjoint union of disks, `HomologyTheories.MfldCat.IsDiskUnion`; the property
`Published3.IsDiskUnion` is about all spaces. They agree on finitary manifolds, and every disjoint
union of disks is a finitary manifold.

## Main results

* `Published.Links.DiskUnion.isDiskUnion_iff`: the two properties agree on finitary manifolds.
* `Published.Links.DiskUnion.isDiskUnion_iff_exists`: on all spaces, the second property is that of
  a finitary manifold with the first one.
-/

open Topology

namespace Published.Links.DiskUnion

universe u

variable {n : ℕ}

/-- **The two notions agree on finitary manifolds.** An object of the category of finitary manifolds
is a disjoint union of disks in the sense of `HomologyTheories.MfldCat.IsDiskUnion` exactly when its
space is one in the sense of `Published3.IsDiskUnion`. -/
theorem isDiskUnion_iff (M : HomologyTheories.MfldCat.{u} n) :
    M.IsDiskUnion ↔ Published3.IsDiskUnion n M :=
  Iff.rfl

/-- A disjoint union of disks is a finitary manifold: it is covered by the disks. -/
theorem isFinitaryManifold {M : Type u} [TopologicalSpace M] (h : Published3.IsDiskUnion n M) :
    FactorizationHomology.IsFinitaryManifold n M := by
  obtain ⟨m, ⟨e⟩⟩ := h
  refine ⟨e.symm.t2Space, m,
    fun i => ⟨{x | (e x).1 = i}, (isOpen_discrete {i}).preimage (continuous_fst.comp e.continuous)⟩,
    top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨(e x).1, rfl⟩,
    fun s ⟨i, hi⟩ ⟨x, hx⟩ => ?_⟩
  -- disks with a common point are equal
  have hs : ∀ j ∈ s, (e x).1 = j := Set.mem_iInter₂.1 hx
  have he : IsEmbedding fun v : EuclideanSpace ℝ (Fin n) => e.symm (i, v) :=
    e.symm.isEmbedding.comp (isEmbedding_prodMkRight i)
  refine ⟨((Homeomorph.setCongr (Set.ext fun y => ⟨?_, fun hy => ?_⟩)).trans he.toHomeomorph.symm)⟩
  · exact fun hy => ⟨(e y).2, by rw [← show (e y).1 = i from Set.mem_iInter₂.1 hy i hi]; simp⟩
  · obtain ⟨v, rfl⟩ := hy
    exact Set.mem_iInter₂.2 fun j hj => by simp [← hs i hi, ← hs j hj]

/-- **The two notions on all spaces.** A space is a disjoint union of disks in the sense of
`Published3.IsDiskUnion` exactly when it is a finitary manifold and, as an
object of the category of finitary manifolds, a disjoint union of disks in the sense of
`HomologyTheories.MfldCat.IsDiskUnion`. -/
theorem isDiskUnion_iff_exists (M : TopCat.{u}) :
    Published3.IsDiskUnion n M ↔
      ∃ h : FactorizationHomology.IsFinitaryManifold n M,
        HomologyTheories.MfldCat.IsDiskUnion ⟨M, h⟩ :=
  ⟨fun h => ⟨isFinitaryManifold h, h⟩, fun ⟨_, h⟩ => h⟩

end Published.Links.DiskUnion
