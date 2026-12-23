/-
A fibration of a knot complement by Seifert surfaces is a surface bundle with one fibre.
-/
import Canon.Lemmas.Knot.FibreSequence
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Topology.CircleBundle

/-!
# A fibred knot complement is a surface bundle over the circle

Let `p` be a fibration of the complement of the knot `K` by Seifert surfaces
(`Knot.IsFibration`): it is locally trivial, each point of the circle having a trivialisation
whose fibre is the fibre of `p` over that point, and the closure of every fibre is a Seifert
surface of `K`.  This file restates such a fibration in the form that a textbook gives to a fibred
knot: the complement of `K` is the total space of a locally trivial fibre bundle over the circle
with one fibre, a connected surface.

## Main results

* `Knot.IsSeifertSurface.exists_chart_diff`: a Seifert surface without the knot is locally
  homeomorphic to the plane.
* `Knot.IsFibration.exists_chart_fibre`, `Knot.IsFibration.connectedSpace_fibre`: every fibre of
  a fibration of a knot complement is a connected surface without boundary.
* `Knot.IsFibration.exists_trivialization_fibre`: the fibration is locally trivial with the fibre
  over any one point of the circle as its fibre.
* `Knot.Tube.exists_isEmbedding_solidTorus`: a tube of a knot, read as an embedding of the solid
  torus `S¹ × D²` whose core circle is the knot.
-/

open Set Metric Topology Bundle
open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {p : ↥(K.carrierᶜ) → Circle} {F : Set M}

/-- **A Seifert surface without the knot is locally homeomorphic to the plane.**  Every point of
`F \ K`, for a Seifert surface `F` of the knot `K`, lies in the domain of an open partial
homeomorphism from `F \ K` to the plane: `F \ K` is homeomorphic to an open subset of a standard
closed surface. -/
theorem IsSeifertSurface.exists_chart_diff (hF : IsSeifertSurface K F) (x : ↥(F \ K.carrier)) :
    ∃ Φ : OpenPartialHomeomorph ↥(F \ K.carrier) (EuclideanSpace ℝ (Fin 2)), x ∈ Φ.source := by
  obtain ⟨g, D, hD, -, ⟨Ψ⟩⟩ := hF.exists_homeomorph_diff
  have hU : IsOpen (D '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall 0 1).image hD.continuous).isClosed.isOpen_compl
  let U : TopologicalSpace.Opens (Surface.standard g) := ⟨_, hU⟩
  have hne : Nonempty U := ⟨Ψ x⟩
  let c : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin 2)) :=
    (chartAt (EuclideanSpace ℝ (Fin 2)) ((Ψ x : U) : Surface.standard g)).subtypeRestr hne
  have hc : (Ψ x : U) ∈ c.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_chart_source (EuclideanSpace ℝ (Fin 2)) ((Ψ x : U) : Surface.standard g)
  refine ⟨Ψ.toOpenPartialHomeomorph.trans c, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨mem_univ _, hc⟩

/-- A fibre of a fibration of a knot complement is homeomorphic to the closure of its image in
the ambient manifold, a Seifert surface, without the knot. -/
theorem IsFibration.nonempty_homeomorph_fibre_closure_diff (h : IsFibration K p) (z : Circle) :
    Nonempty (↥(p ⁻¹' {z}) ≃ₜ
      ↥(closure (Subtype.val '' (p ⁻¹' {z})) \ K.carrier)) := by
  have hset : Subtype.val '' (p ⁻¹' {z}) =
      closure (Subtype.val '' (p ⁻¹' {z})) \ K.carrier := by
    rw [h.closure_fibre z, union_sdiff_right, (disjoint_image_fibre p z).sdiff_eq_left]
  exact ⟨(IsEmbedding.subtypeVal.homeomorphImage (p ⁻¹' {z})).trans (Homeomorph.setCongr hset)⟩

/-- **The fibres of a fibration of a knot complement are surfaces without boundary.**  Every
point of a fibre lies in the domain of an open partial homeomorphism from the fibre to the
plane. -/
theorem IsFibration.exists_chart_fibre (h : IsFibration K p) (z : Circle) (x : ↥(p ⁻¹' {z})) :
    ∃ Φ : OpenPartialHomeomorph ↥(p ⁻¹' {z}) (EuclideanSpace ℝ (Fin 2)), x ∈ Φ.source := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_fibre_closure_diff z
  obtain ⟨Φ, hΦ⟩ := (h.2 z).exists_chart_diff (e x)
  refine ⟨e.toOpenPartialHomeomorph.trans Φ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨mem_univ _, hΦ⟩

/-- **The fibres of a fibration of a knot complement are connected spaces.** -/
theorem IsFibration.connectedSpace_fibre (h : IsFibration K p) (z : Circle) :
    ConnectedSpace ↥(p ⁻¹' {z}) :=
  isConnected_iff_connectedSpace.1 (h.isPathConnected_fibre z).isConnected

/-- **A fibration of a knot complement is locally trivial with one fibre.**  For a fibration `p`
of the complement of `K` and a point `z₀` of the circle, every point `z` of the circle lies in
the base set of a local trivialisation of `p` whose fibre is the fibre of `p` over `z₀`: the
circle is connected, so all the fibres are homeomorphic. -/
theorem IsFibration.exists_trivialization_fibre (h : IsFibration K p) (z₀ z : Circle) :
    ∃ e : Trivialization ↥(p ⁻¹' {z₀}) p, z ∈ e.baseSet := by
  obtain ⟨e, he⟩ := h.1 z
  obtain ⟨φ⟩ := Trivialization.nonempty_homeomorph_fiber h.1 z z₀
  exact ⟨e.transFiberHomeomorph φ, he⟩

/-- **A tube of a knot as an embedded solid torus.**  A tube `T` of the knot `K` in a Hausdorff
3-manifold gives a topological embedding `ν` of the solid torus `S¹ × D²` whose core circle is
the knot: `ν (e^{it}, 0) = K t` for every real `t`. -/
theorem Tube.exists_isEmbedding_solidTorus [T2Space M] (T : Tube K) :
    ∃ ν : Circle × closedBall (0 : ℂ) 1 → M, IsEmbedding ν ∧
      ∀ t : ℝ, ν (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩) = K 0 t := by
  refine ⟨T.solidTorusMap 0 ∘ Prod.swap,
    (T.isClosedEmbedding_solidTorusMap 0).isEmbedding.comp (Homeomorph.prodComm _ _).isEmbedding,
    fun t => ?_⟩
  show T.solidTorusMap 0 (⟨0, mem_closedBall_self zero_le_one⟩, Circle.exp t) = K 0 t
  rw [T.solidTorusMap_exp, T.core]

/-- A map of the circle that follows the parametrization of a knot, `f (e^{it}) = K t`, has the
image of the knot as its range. -/
theorem range_eq_carrier_of_forall_exp {K : Link (𝓡 3) M 1} {f : Circle → M}
    (hf : ∀ t : ℝ, f (Circle.exp t) = K 0 t) : Set.range f = K.carrier := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨0, Complex.arg (v : ℂ), by rw [← hf, Circle.exp_arg]⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨Circle.exp t, by rw [hf t, Subsingleton.elim i 0]⟩

end Knot
