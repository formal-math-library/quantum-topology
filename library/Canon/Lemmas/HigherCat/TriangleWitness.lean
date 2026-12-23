import Canon.Lemmas.HigherCat.HoArrow

/-!
# The triangles of an invertible arrow

An arrow of a simplicial space is invertible when its class in the homotopy category has a left and
a right inverse.  These are witnessed by two triangles, in which the arrow is the first and the
second side, up to paths in the space of arrows, and the long sides are joined to identity arrows.

## Main result

* `HigherCat.IsInvertible.exists_triangles`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {X : SimplicialObject SSet.{u}}

/-- A composition relation between classes of arrows is witnessed by a triangle whose sides lie in
the path components of the arrows. -/
theorem IsComposite.exists_triangle {x y z : (X _⦋0⦌) _⦋0⦌} {u : SSet.π₀ (mapSpace X x y)}
    {v : SSet.π₀ (mapSpace X y z)} {w : SSet.π₀ (mapSpace X x z)} (h : IsComposite X u v w) :
    ∃ t : (X _⦋2⦌) _⦋0⦌,
      SSet.π₀.mk ((X.δ 2).app (op ⦋0⦌) t) = SSet.mapπ₀ (hoPullback.fst _ _) u ∧
      SSet.π₀.mk ((X.δ 0).app (op ⦋0⦌) t) = SSet.mapπ₀ (hoPullback.fst _ _) v ∧
      SSet.π₀.mk ((X.δ 1).app (op ⦋0⦌) t) = SSet.mapπ₀ (hoPullback.fst _ _) w := by
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  have h₂ : compSpace.first X x y z ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ X.δ 2 :=
    hoPullback.map_fst _ _ _ _ _
  have h₀ : compSpace.second X x y z ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ X.δ 0 :=
    hoPullback.map_fst _ _ _ _ _
  have h₁ : compSpace.composite X x y z ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ X.δ 1 :=
    hoPullback.map_fst _ _ _ _ _
  exact ⟨(hoPullback.fst _ _).app _ t, congrArg (fun f => SSet.π₀.mk (f.app _ t)) h₂.symm,
    congrArg (fun f => SSet.π₀.mk (f.app _ t)) h₀.symm,
    congrArg (fun f => SSet.π₀.mk (f.app _ t)) h₁.symm⟩

/-- **The triangles of an invertible arrow.** -/
theorem IsInvertible.exists_triangles {e : (X _⦋1⦌) _⦋0⦌} (h : IsInvertible X e) :
    (∃ t : (X _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((X.δ 2).app (op ⦋0⦌) t) = SSet.π₀.mk e ∧
      SSet.π₀.mk ((X.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) (edgeSource X e))) ∧
    ∃ t : (X _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((X.δ 0).app (op ⦋0⦌) t) = SSet.π₀.mk e ∧
      SSet.π₀.mk ((X.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) (edgeTarget X e)) := by
  have he : SSet.mapπ₀ (hoPullback.fst _ _) (SSet.π₀.mk (mapSpace.ofEdge X e)) = SSet.π₀.mk e :=
    HoArrow.edgeClass_ofEdge e
  have hi (x : (X _⦋0⦌) _⦋0⦌) : SSet.mapπ₀ (hoPullback.fst _ _)
      (SSet.π₀.mk (mapSpace.idPoint X x)) = SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) x) :=
    (congrArg HoArrow.edgeClass (HoArrow.id_eq_ofEdge x)).trans (HoArrow.edgeClass_ofEdge _)
  obtain ⟨⟨g, h₁⟩, g', h₂⟩ := h
  obtain ⟨t, ht, -, ht'⟩ := h₁.exists_triangle
  obtain ⟨s, -, hs, hs'⟩ := h₂.exists_triangle
  exact ⟨⟨t, ht.trans he, ht'.trans (hi _)⟩, ⟨s, hs.trans he, hs'.trans (hi _)⟩⟩

end HigherCat
