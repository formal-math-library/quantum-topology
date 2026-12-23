/-
The square torus with its horizontal and vertical foliation.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Surface.TorusEigenFoliation
import Canon.Lemmas.Surface.TorusType

/-!
# The square torus

## Main definitions

* `Published2.Links.HalfTranslation.squareTorus`: the torus with the foliations that the horizontal
  and the vertical lines of the plane give.
-/

open Filter Set Topology

namespace Published2.Links.HalfTranslation

/-- The plane covers the torus. -/
theorem isCoveringMap_planeCover : IsCoveringMap Torus.planeCover :=
  (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp).comp_homeomorph
    Complex.equivRealProdCLM.toHomeomorph

/-- The torus is a closed surface, without punctures. -/
theorem isPuncturedSurface_torus :
    Surface.IsPuncturedSurface (id : Circle × Circle → Circle × Circle) 1 0 :=
  ⟨Surface.isOfType_of_homeomorph_standard Surface.torusHomeomorphStandard, .id, by simp, by simp⟩

/-- The torus with the foliations that the horizontal and the vertical lines of the plane give: the
natural coordinates are the branches of the inverse of the covering. -/
def squareTorus :
    Surface.TransverseMeasuredFoliations (id : Circle × Circle → Circle × Circle) where
  t2Space := inferInstance
  isOpenEmbedding := .id
  finite_punctures := by simp
  singular := ∅
  charts := {e | ∀ w ∈ e.source, Torus.planeCover (e w) = w}
  finite_singular := finite_empty
  disjoint_singular _ _ := disjoint_empty _
  exists_chart x _ := by
    obtain ⟨z, rfl⟩ := Torus.surjective_planeCover x
    obtain ⟨s, hz, hs⟩ := Torus.isLocalHomeomorph_planeCover z
    refine ⟨s.symm, fun w hw => ?_, hs ▸ s.map_source hz⟩
    rw [hs]
    exact s.right_inv hw
  compatible e he e' he' x hx := by
    refine ⟨1, e' x - e x, ?_⟩
    filter_upwards [Torus.eventually_eq_add_of_planeCover e e' (e.continuousAt hx.1)
      (e'.continuousAt hx.2) (by
        filter_upwards [e.open_source.mem_nhds hx.1, e'.open_source.mem_nhds hx.2] with w h h'
        rw [he w h, he' w h'])] with w hw
    simp [hw]
  prongs q hq := by simp at hq

end Published2.Links.HalfTranslation
