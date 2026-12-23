import Canon.Lemmas.Links2.Proofs.Partition.BoundedShape
import Canon.Other.Proofs.Lemmas.Combinatorics.BoundedShapeStrip
import Canon.Published2.Partition.VerticalStrip

/-!
# Vertical strips on shapes with a bounded number of rows

Adding a vertical strip to a shape with at most `n` rows is adding the same strip to its Young
diagram.

## Main results

* `Published2.Links.Partition.canAddStrip_iff`: the strips that can be added agree.
* `Published2.Links.Partition.toYoung_addStrip`: the shapes with the strip added agree.
-/

namespace Published2.Links.Partition

open Canon YoungDiagram

variable {n k : ℕ} (μ : BoundedShape n k) (S : Finset (Fin n))

/-- The row lengths of a shape after adding one box in each row of `S`. -/
theorem shapeRow_add_strip (i : ℕ) :
    (shapeRow μ i + if i ∈ S.map Fin.valEmbedding then 1 else 0) =
      if h : i < n then μ.1 ⟨i, h⟩ + if ⟨i, h⟩ ∈ S then 1 else 0 else 0 := by
  have h : ∀ hi : i < n, i ∈ S.map Fin.valEmbedding ↔ ⟨i, hi⟩ ∈ S := fun hi =>
    Finset.mem_map' Fin.valEmbedding (a := ⟨i, hi⟩)
  have h' : i ∈ S.map Fin.valEmbedding → i < n := fun hi => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hi
    exact a.2
  grind [shapeRow]

/-- For every shape with at most `n` rows and every set `S` of these rows, one box can be added to
each row of `S`, in the sense of `Canon.BoundedShape.CanAddStrip`, exactly when this strip can be
added to the Young diagram of the shape. -/
theorem canAddStrip_iff :
    μ.CanAddStrip S ↔ Published2.Partition.CanAddStrip (toYoung μ) (S.map Fin.valEmbedding) := by
  simp only [Published2.Partition.CanAddStrip, rowLen_toYoung, shapeRow_add_strip]
  refine ⟨fun h => antitone_shapeRow (μ.addStrip S h), fun h i j hij => ?_⟩
  simpa only [Fin.is_lt, dite_true] using h (Fin.le_def.1 hij)

/-- The Young diagram of the shape `Canon.BoundedShape.addStrip` is the Young diagram of the given
shape with the same strip added. -/
theorem toYoung_addStrip (h : μ.CanAddStrip S) :
    toYoung (μ.addStrip S h) =
      Published2.Partition.addStrip (toYoung μ) (S.map Fin.valEmbedding)
        ((canAddStrip_iff μ S).1 h) := by
  refine SetLike.ext fun ⟨i, j⟩ => ?_
  have hrow : shapeRow (μ.addStrip S h) i =
      shapeRow μ i + if i ∈ S.map Fin.valEmbedding then 1 else 0 := (shapeRow_add_strip μ S i).symm
  rw [mem_iff_lt_rowLen, rowLen_toYoung, hrow, ← mem_cells, Published2.Partition.addStrip,
    Finset.mem_union, Finset.mem_image, mem_cells, mem_iff_lt_rowLen]
  simp only [rowLen_toYoung]
  grind

end Published2.Links.Partition
