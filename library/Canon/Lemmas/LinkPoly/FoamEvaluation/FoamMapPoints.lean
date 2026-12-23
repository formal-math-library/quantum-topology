/-
Foams with their vertices moved by an injective map.
-/
import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.EvaluationIso
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport

/-!
# Foams with moved vertices

An injective map of the vertices of a foam gives a foam with the same triangles, cyclic orders and
facets, a relabelling of the foam.

* `GlFoam.Foam.mapPoints`: the foam with moved vertices.
* `GlFoam.Foam.mapPointsRelabelling`: it is a relabelling.
-/

namespace GlFoam

open Triangulation

variable {α β : Type} [DecidableEq α] [DecidableEq β] {T : ℕ} {vertex : Fin T → Fin 3 → α}
  {φ : α → β}

namespace Triangulation

omit [DecidableEq α] [DecidableEq β] in
/-- The edge of a moved side. -/
theorem edge_comp (s : Fin T × Fin 3) :
    edge (fun t => φ ∘ vertex t) s = (edge vertex s).map φ := by
  simp [edge, tail, head]

/-- Moved triangles meet along the same edges. -/
theorem sidesAlong_comp (hφ : Function.Injective φ) (s : Fin T × Fin 3) :
    sidesAlong (fun t => φ ∘ vertex t) s = sidesAlong vertex s := by
  ext x
  simp [sidesAlong, edge_comp, (Sym2.map.injective hφ).eq_iff]

/-- Bindings are kept. -/
theorem isBinding_comp (hφ : Function.Injective φ) (s : Fin T × Fin 3) :
    IsBinding (fun t => φ ∘ vertex t) s ↔ IsBinding vertex s := by
  simp [IsBinding, sidesAlong_comp hφ]

/-- Thick sides are kept. -/
theorem isThick_comp (hφ : Function.Injective φ) (next : Fin T × Fin 3 → Fin T × Fin 3)
    (s : Fin T × Fin 3) :
    IsThick (fun t => φ ∘ vertex t) next s ↔ IsThick vertex next s := by
  simp [IsThick, isBinding_comp hφ, tail, hφ.ne_iff]

/-- Triangles share the same regular edges. -/
theorem regularAdj_comp (hφ : Function.Injective φ) (t t' : Fin T) :
    RegularAdj (fun t => φ ∘ vertex t) t t' ↔ RegularAdj vertex t t' := by
  simp [RegularAdj, IsRegular, sidesAlong_comp hφ, edge_comp, (Sym2.map.injective hφ).eq_iff]

/-- The facets of moved triangles are those of the triangles. -/
def compFacet (hφ : Function.Injective φ) :
    Facet (fun t => φ ∘ vertex t) ≃ Facet vertex :=
  Quot.congr (Equiv.refl _) fun t t' => regularAdj_comp hφ t t'

end Triangulation

namespace Foam

variable (F : Foam α) (hφ : Function.Injective φ)

/-- The foam with its vertices moved by an injective map. -/
def mapPoints : Foam β where
  numTriangles := F.numTriangles
  vertex t := φ ∘ F.vertex t
  prev := F.prev
  vertex_injective t := hφ.comp (F.vertex_injective t)
  triangle_injective t t' h := F.triangle_injective <| by
    simp only at h ⊢
    rw [← Finset.image_image, ← Finset.image_image] at h
    exact Finset.image_injective hφ h
  sides_le s := by
    rw [sidesAlong_comp hφ]
    exact F.sides_le s
  regular_opposite s s' hne he hr := by
    rw [edge_comp, edge_comp, (Sym2.map.injective hφ).eq_iff] at he
    refine congrArg φ (F.regular_opposite s s' hne he ?_)
    rwa [Triangulation.IsRegular, ← sidesAlong_comp hφ]
  prev_of_not_binding s hs := F.prev_of_not_binding s fun h => hs ((isBinding_comp hφ s).2 h)
  prev_of_binding s hs := by
    obtain ⟨h₁, h₂⟩ := F.prev_of_binding s ((isBinding_comp hφ s).1 hs)
    exact ⟨by rw [edge_comp, edge_comp, h₁], h₂⟩
  exists_thick s hs := by
    simpa only [isThick_comp hφ] using F.exists_thick s ((isBinding_comp hφ s).1 hs)
  thickness f := F.thickness (compFacet hφ f)
  thickness_pos f := F.thickness_pos _
  flow s hs := F.flow s ((isThick_comp hφ F.prev s).1 hs)
  link v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    have h : IsTransport F.vertex F.prev (fun t => φ ∘ F.vertex t) F.prev id φ :=
      ⟨Function.injective_id, hφ, fun _ _ => rfl, fun _ => rfl⟩
    exact h.link_map (fun t' _ => ⟨t', rfl⟩)
      (F.link _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩))
  compatible v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    have h : IsTransport F.vertex F.prev (fun t => φ ∘ F.vertex t) F.prev id φ :=
      ⟨Function.injective_id, hφ, fun _ _ => rfl, fun _ => rfl⟩
    exact h.compatible_map (fun t' _ => ⟨t', rfl⟩)
      (F.compatible _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩))

/-- The foam with moved vertices is a relabelling of the foam. -/
def mapPointsRelabelling : F.Relabelling (F.mapPoints hφ) where
  tri := Equiv.refl _
  point := φ
  shift _ := 0
  injOn := hφ.injOn
  vertex_eq t k := congrArg (fun j => φ (F.vertex t j)) (add_zero k)
  next_eq s := by
    show F.prev (s.1, s.2 + 0) = ((F.prev s).1, (F.prev s).2 + 0)
    rw [add_zero, add_zero]
  thickness_eq _ := rfl

end Foam

end GlFoam
