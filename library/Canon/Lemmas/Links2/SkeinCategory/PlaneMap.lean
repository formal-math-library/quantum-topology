import Canon.FactorizationHomology.DiskCells
import Canon.Lemmas.RibbonGraph.Surface.Pullback
import Canon.RibbonGraph.Surface.Oriented
import Mathlib.Data.Finset.Sort

/-!
# Embeddings of planes in the coordinates of `ℝ × ℝ`

The planes of `FactorizationHomology.Disk2Op.PlanesEmbedding` are Euclidean planes, those of the
skein categories are `ℝ × ℝ`. The maps of an embedding of planes are read on `ℝ × ℝ` and keep their
properties.

## Main definitions

* `Published2.SkeinCategory.planeMap c i`: the map of the `i`-th plane on `ℝ × ℝ`.
* `Published2.SkeinCategory.planeImage c i`: its image.
* `Published2.SkeinCategory.planesInto c j`: the planes that go into the plane `j`.
-/

open FactorizationHomology.Disk2Op RibbonGraphB TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Published2.SkeinCategory

variable {m n : ℕ} (c : PlanesEmbedding m n)

/-- The map of the plane `ℝ × ℝ` by which the embedding `c` sends the `i`-th plane into a plane. -/
def planeMap (i : Fin m) (p : ℝ × ℝ) : ℝ × ℝ :=
  planeEquiv.symm (c.map i (planeEquiv p))

theorem contMDiff_planeMap (i : Fin m) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (planeMap c i) :=
  (planeEquiv.symm.contDiff.comp ((c.smooth i).comp planeEquiv.contDiff)).contMDiff

theorem planeMap_injective (i : Fin m) : Function.Injective (planeMap c i) :=
  planeEquiv.symm.injective.comp ((c.injective i).comp planeEquiv.injective)

theorem det_planeMap_pos (i : Fin m) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap c i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  have h : HasFDerivAt (planeMap c i) ((planeEquiv.symm : _ →L[ℝ] ℝ × ℝ).comp
      ((fderiv ℝ (c.map i) (planeEquiv p)).comp (planeEquiv : ℝ × ℝ →L[ℝ] _))) p :=
    planeEquiv.symm.hasFDerivAt.comp p
      ((((c.smooth i).differentiable (by simp)) _).hasFDerivAt.comp p planeEquiv.hasFDerivAt)
  rw [mfderiv_eq_fderiv, h.fderiv]
  exact (c.positive i (planeEquiv p)).trans_eq
    (LinearMap.det_conj (fderiv ℝ (c.map i) (planeEquiv p)).toLinearMap
      planeEquiv.symm.toLinearEquiv).symm

/-- The image of the `i`-th plane under the embedding `c`, an open subset of the plane into which it
goes. -/
def planeImage (i : Fin m) : Opens (ℝ × ℝ) :=
  ⟨Set.range (planeMap c i), isOpen_range_embedding (contMDiff_planeMap c i) (det_planeMap_pos c i)⟩

/-- Planes that go into the same plane have disjoint images. -/
theorem disjoint_planeImage {i i' : Fin m} (h : i ≠ i') (hi : c.index i = c.index i') :
    Disjoint (planeImage c i : Set (ℝ × ℝ)) (planeImage c i') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have hpq : c.map i' (planeEquiv q) = c.map i (planeEquiv p) := planeEquiv.symm.injective hq
  rcases lt_or_gt_of_ne h with h | h
  · exact c.apart i i' h hi _ _ hpq.symm
  · exact c.apart i' i h hi.symm _ _ hpq

/-- The planes that the embedding `c` sends into the plane `j`, in increasing order. -/
def planesInto (j : Fin n) : Fin (Finset.card {i | c.index i = j}) ↪o Fin m :=
  Finset.orderEmbOfFin {i | c.index i = j} rfl

theorem range_planesInto (j : Fin n) : Set.range (planesInto c j) = {i | c.index i = j} :=
  (Finset.range_orderEmbOfFin {i | c.index i = j} rfl).trans (Finset.coe_filter_univ _)

theorem index_planesInto (j : Fin n) (l : Fin (Finset.card {i | c.index i = j})) :
    c.index (planesInto c j l) = j :=
  (range_planesInto c j).subset (Set.mem_range_self l)

/-- The images of the planes that go into the plane `j` are pairwise disjoint. -/
theorem pairwise_disjoint_planeImage (j : Fin n) : Pairwise fun l l' =>
    Disjoint (planeImage c (planesInto c j l) : Set (ℝ × ℝ)) (planeImage c (planesInto c j l')) :=
  fun l l' h => disjoint_planeImage c ((planesInto c j).injective.ne h)
    ((index_planesInto c j l).trans (index_planesInto c j l').symm)

end Published2.SkeinCategory
