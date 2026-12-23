import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Polygon
import Canon.Lemmas.Links2.PlanePolygon.EdgePath
import Canon.Published3.Geometry.PolygonalChain

/-!
# Simple polygons and chains of segments in the plane

The proofs number the vertices of a polygon in the plane by the natural numbers, with a period.  Its
first vertices are a simple polygon exactly when the polygon is simple for the proofs, and the
chains of edges are the polygonal chains.

## Main results

* `Published3.Links.SimplePolygon.isSimple_iff`
* `Published3.Links.SimplePolygon.chain_eq_polygonalChain`
-/

open LowDimensionalTopology.Tower.Plane

namespace Published3.Links.SimplePolygon

variable {m : ℕ} {v : ℕ → ℂ}

/-- The next vertex of a polygon. -/
theorem apply_finRotate (hv : ∀ j, v (j + m) = v j) (i : Fin m) :
    v (finRotate m i) = v (i + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := i.2; omega⟩
  by_cases hi : i = Fin.last n
  · rw [hi, finRotate_last, Fin.val_last, Fin.val_zero, ← hv 0, zero_add]
  · rw [coe_finRotate_of_ne_last hi]

/-- The edges of the polygon with the first `m` vertices. -/
theorem edgePath_eq (hv : ∀ j, v (j + m) = v j) (i : Fin m) (s : ℝ) :
    (⟨fun i : Fin m => v i⟩ : Polygon ℂ m).edgePath ℝ i s = edgeAt v i s := by
  rw [Polygon.edgePath, AffineMap.lineMap_apply_module, edgeAt]
  exact congrArg _ (congrArg _ (apply_finRotate hv i))

/-- **Simple polygons.** A sequence of points of the plane is a simple polygon with `m` vertices for
the proofs exactly when it has period `m` and its first `m` points are the vertices of a simple
polygon. -/
theorem isSimple_iff : IsSimple m v ↔
    (∀ j, v (j + m) = v j) ∧
      Published2.Polygon.IsSimple (⟨fun i : Fin m => v i⟩ : Polygon ℂ m) := by
  constructor
  · intro h
    refine ⟨h.periodic, Published2.Polygon.isSimple_iff_injOn_edgePath.2
      ⟨by have := h.three_le; omega, fun x hx y hy hxy => ?_⟩⟩
    simp only [edgePath_eq h.periodic] at hxy
    obtain ⟨h1, h2⟩ := h.eq_of_edgeAt _ x.1.2 _ y.1.2 _ hx.2 _ hy.2 hxy
    exact Prod.ext (Fin.ext h1) h2
  · rintro ⟨hp, h⟩
    have h0 := h.injOn_edgePath
    refine ⟨h.three_le, hp, fun a ha b hb s hs t ht hst => ?_⟩
    have h1 := @h0 (⟨a, ha⟩, s) ⟨trivial, hs⟩ (⟨b, hb⟩, t) ⟨trivial, ht⟩
      (by simpa only [edgePath_eq hp] using hst)
    exact ⟨congrArg (fun x => x.1.1) h1, congrArg Prod.snd h1⟩

/-- **Polygonal chains.** The chain of `n` edges from the vertex `i` on is the polygonal chain. -/
theorem chain_eq_polygonalChain (i n : ℕ) :
    chain v i (i + n) = polygonalChain fun k : Fin (n + 1) => v (i + k) := by
  ext x
  simp only [mem_chain, polygonalChain, Set.mem_iUnion, affineSegment_eq_segment, Fin.val_castSucc,
    Fin.val_succ]
  constructor
  · rintro ⟨l, h1, h2, hx⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact ⟨⟨k, by omega⟩, hx⟩
  · rintro ⟨k, hx⟩
    exact ⟨i + k, by omega, by omega, hx⟩

end Published3.Links.SimplePolygon
