/-
The exchange of two disjoint triangles is not isotopic to the identity.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Topology.Isotopy
import Canon.Surface.IdealTriangulation.Moves

/-!
# The exchange of two disjoint triangles

An isotopy keeps every point in its component.  In the disjoint union of two ideal triangles the
homeomorphism that exchanges them therefore carries the triangulation by the two triangles to one
that is not isotopic to it with the same indices of the edges.
-/

namespace Published2.ModularGroupoid

open Surface Surface.IdealTriangulation

/-- The labels of the sides of two triangles that are not glued. -/
def pairSide : Fin 2 → Fin 3 → Fin 2 × Fin 3 := fun f k => (f, k)

/-- The disjoint union of two ideal triangles, triangulated by them. -/
def trianglePair : IdealTriangulation (IdealRealization pairSide) (Fin 2) (Fin 2 × Fin 3) :=
  ofSide pairSide (fun e => ⟨e.1, e.2, rfl⟩) fun _ _ _ hpq _ => Or.inl hpq

/-- The component of a point of the disjoint union. -/
def component : IdealRealization pairSide → Fin 2 :=
  IdealRealization.faceIndex pairSide fun _ _ h => absurd h fun ⟨_, _, hne, hs, _⟩ => hne hs

/-- The homeomorphism that exchanges the two triangles. -/
def exchange : IdealRealization pairSide ≃ₜ IdealRealization pairSide :=
  IdealRealization.mapHomeomorph (Equiv.swap 0 1)
    ((Equiv.swap 0 1).prodCongr (Equiv.refl (Fin 3))) fun _ _ => rfl

/-- The exchange of the labels of the edges. -/
def exchangeLabel : Fin 2 × Fin 3 ≃ Fin 2 × Fin 3 :=
  (Equiv.swap 0 1).prodCongr (Equiv.refl (Fin 3))

/-- The exchange carries every edge to the edge with the exchanged label. -/
theorem exchange_image_edgeSet (e : Fin 2 × Fin 3) :
    exchange '' trianglePair.edgeSet e = trianglePair.edgeSet (exchangeLabel e) := by
  have h (e : Fin 2 × Fin 3) :
      exchange '' trianglePair.edgeSet e ⊆ trianglePair.edgeSet (exchangeLabel e) := by
    rintro _ ⟨_, ⟨f, k, x, he, hx, rfl⟩, rfl⟩
    exact ⟨Equiv.swap 0 1 f, k, x, congrArg exchangeLabel he, hx, rfl⟩
  refine (h e).antisymm fun s hs => ⟨exchange s, ?_, ?_⟩
  · have h1 := h _ ⟨s, hs, rfl⟩
    rwa [show exchangeLabel (exchangeLabel e) = e from
      Prod.ext (Equiv.swap_apply_self 0 1 e.1) rfl] at h1
  · obtain ⟨f, k, x, -, -, rfl⟩ := hs
    change trianglePair.faceMap (Equiv.swap 0 1 (Equiv.swap 0 1 f)) x = _
    rw [Equiv.swap_apply_self]

/-- A point of an edge lies in the component of the edge. -/
theorem component_of_mem_edgeSet {e : Fin 2 × Fin 3} {s : IdealRealization pairSide}
    (hs : s ∈ trianglePair.edgeSet e) : component s = e.1 := by
  obtain ⟨g, l, x, he, -, rfl⟩ := hs
  exact congrArg Prod.fst he

/-- The triangulation of the disjoint union of two triangles is not isotopic to its image under the
exchange of the triangles, the edges with the same index corresponding. -/
theorem not_isIsotopic_congr_exchange :
    ¬ trianglePair.IsIsotopic (trianglePair.congr exchange) (Equiv.refl _) := by
  rintro ⟨g, hg, he⟩
  obtain ⟨G, h0, h1, -⟩ := Homeomorph.isotopic_iff.1 hg
  let x : IdealRealization pairSide :=
    trianglePair.faceMap 0 ⟨sideAt 0 (1 / 2), sideAt_mem 0 (by norm_num) (by norm_num)⟩
  have hmem : x ∈ trianglePair.edgeSet (0, 0) := ⟨0, 0, _, rfl, sideAt_add_two 0 (1 / 2), rfl⟩
  have h2 : g x ∈ trianglePair.edgeSet (1, 0) := by
    have h3 : g x ∈ (trianglePair.congr exchange).edgeSet (Equiv.refl _ (0, 0)) :=
      he (0, 0) ▸ Set.mem_image_of_mem g hmem
    rwa [congr_edgeSet, exchange_image_edgeSet] at h3
  have h4 : component (G (0, x)) = component (G (1, x)) :=
    PreconnectedSpace.constant (f := fun t : unitInterval => component (G (t, x))) inferInstance
      ((IdealRealization.continuous_faceIndex _ _).comp (by fun_prop))
  rw [h0, h1, component_of_mem_edgeSet h2] at h4
  exact absurd ((component_of_mem_edgeSet hmem).symm.trans h4) (by decide)

end Published2.ModularGroupoid
