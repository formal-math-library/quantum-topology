/-
Tubes of subsets: the neighbourhood of the knot.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.SolidTorusOpen

/-!
# Building tubes

A tube of a subset `K` (`Knot.IsTube`) is an embedding of the solid torus `S¹ × D²` that maps the
core circle onto `K` and whose image is a neighbourhood of `K`.  This file gives the ways in
which the last condition is obtained.

## Main results

* `Knot.IsTube.of_isEmbedding`: the condition is automatic in a space charted on Euclidean
  `3`-space, such as Euclidean `3`-space itself and the `3`-sphere, by invariance of domain.
* `Knot.IsTube.image_mem_nhdsSet`: a tube maps every neighbourhood of the core circle onto a
  neighbourhood of the knot.
* `Knot.IsTube.comp_of_image_core`: a tube composed with an embedding of the solid torus into
  itself that keeps the core circle and covers a neighbourhood of it.
* `Knot.IsTube.comp_of_surjective`: the case of a homeomorphism of the solid torus.
-/

open Set Metric Topology

namespace Knot

variable {M : Type*} [TopologicalSpace M] {K : Set M} {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- In a space charted on Euclidean `3`-space, every embedding of the solid torus is a tube of
the image of its core circle. -/
theorem IsTube.of_isEmbedding [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hν : IsEmbedding ν)
    (hK : ν '' {p | (p.2 : ℂ) = 0} = K) : IsTube K ν :=
  ⟨hν, hK, hK ▸ range_mem_nhdsSet_image_core_of_chartedSpace hν.continuous hν.injective⟩

/-- A tube maps every neighbourhood of the core circle onto a neighbourhood of the knot. -/
theorem IsTube.image_mem_nhdsSet (h : IsTube K ν) {A : Set (Circle × closedBall (0 : ℂ) 1)}
    (hA : A ∈ 𝓝ˢ {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0}) : ν '' A ∈ 𝓝ˢ K := by
  obtain ⟨O, hO, hKO, hOr⟩ := mem_nhdsSet_iff_exists.1 h.2.2
  obtain ⟨U, hU, hcU, hUA⟩ := mem_nhdsSet_iff_exists.1 hA
  obtain ⟨V, hV, rfl⟩ := h.1.isInducing.isOpen_iff.1 hU
  refine mem_nhdsSet_iff_exists.2 ⟨O ∩ V, hO.inter hV, fun y hy => ⟨hKO hy, ?_⟩, ?_⟩
  · rw [← h.2.1] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hcU hx
  · rintro y ⟨hyO, hyV⟩
    obtain ⟨x, rfl⟩ := hOr hyO
    exact ⟨x, hUA hyV, rfl⟩

/-- A tube of `K` composed with an embedding of the solid torus into itself that maps the core
circle onto itself and whose image is a neighbourhood of the core circle is a tube of `K`. -/
theorem IsTube.comp_of_image_core (h : IsTube K ν)
    {e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1} (he : IsEmbedding e)
    (hcore : e '' {p | (p.2 : ℂ) = 0} = {p | (p.2 : ℂ) = 0})
    (hr : range e ∈ 𝓝ˢ {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0}) :
    IsTube K (ν ∘ e) := by
  refine ⟨h.1.comp he, ?_, ?_⟩
  · rw [image_comp, hcore, h.2.1]
  · rw [range_comp]
    exact h.image_mem_nhdsSet hr

/-- A tube of `K` composed with an embedding of the solid torus onto itself that maps the core
circle onto itself is a tube of `K`. -/
theorem IsTube.comp_of_surjective (h : IsTube K ν)
    {e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1} (he : IsEmbedding e)
    (hs : Function.Surjective e) (hcore : e '' {p | (p.2 : ℂ) = 0} = {p | (p.2 : ℂ) = 0}) :
    IsTube K (ν ∘ e) :=
  h.comp_of_image_core he hcore (by rw [hs.range_eq]; exact Filter.univ_mem)

end Knot
