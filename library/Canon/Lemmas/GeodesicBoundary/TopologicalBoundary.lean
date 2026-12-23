/-
The boundary of a hyperbolic atlas with totally geodesic boundary is that of the manifold.
-/
import Canon.Lemmas.GeodesicBoundary.Planes
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.TopManifold.BoundaryCharts

/-!
# The boundary in half-space charts

A chart of a space onto a relatively open part of a closed half-space of hyperbolic 3-space is a
chart of a 3-manifold with boundary.  So it sends the boundary points of the manifold, and no
others, to the bounding plane.

* `ComparisonTheorems.GeodesicBoundary.exists_openPartialHomeomorph`: the chart of the 3-manifold.
* `ComparisonTheorems.GeodesicBoundary.mem_boundary_iff`: the boundary points in the domain of a chart.
* `ComparisonTheorems.GeodesicBoundary.mem_modelBoundary_iff`: the same for Mathlib's boundary.
-/

open Set Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped Manifold

noncomputable section

namespace ComparisonTheorems.GeodesicBoundary

/-- Euclidean coordinates: the first is the real part of the first coordinate of `ℂ × ℝ`. -/
def euclideanCoords : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q.1.re, q.1.im, q.2]
  invFun x := (⟨x 0, x 1⟩, x 2)
  left_inv q := rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) (by fun_prop)

/-- The half-space `0 ≤ Re z` of hyperbolic space, as a part of the Euclidean half-space. -/
def sideCoords (p : side) : EuclideanHalfSpace 3 :=
  ⟨euclideanCoords (coords p), p.2⟩

/-- The half-space of hyperbolic space is an open part of the Euclidean half-space. -/
theorem isOpenEmbedding_sideCoords : IsOpenEmbedding sideCoords :=
  (euclideanCoords.isOpenEmbedding.comp isOpenEmbedding_coords).restrictPreimage
    {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0}

variable {M : Type*} [TopologicalSpace M] {φ : PartialHomeomorph M UpperHalfSpace}
  {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {U : Set UpperHalfSpace}

/-- A chart onto an open part of a half-space, moved to the half-space `0 ≤ Re z`. -/
def sideChart (hφ : φ.target ⊆ g '' side) (x : φ.source) : side :=
  ⟨g.symm (φ x), by
    obtain ⟨p, hp, e⟩ := hφ (φ.map_source x.2)
    rw [← e, g.symm_apply_apply]
    exact hp⟩

/-- A chart onto an open part of a half-space is an open embedding. -/
theorem isOpenEmbedding_sideChart (hU : IsOpen U) (hφ : φ.target = U ∩ g '' side) :
    IsOpenEmbedding (sideChart (hφ.subset.trans inter_subset_right)) := by
  have hc : Continuous fun x : φ.source => φ x :=
    continuousOn_iff_continuous_domRestrict.1 φ.continuousOn
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((g.symm.continuous.comp hc).subtype_mk _) (fun x y hxy => ?_) fun V hV => ?_
  · exact Subtype.ext (φ.injOn x.2 y.2 (g.symm.injective (congrArg Subtype.val hxy)))
  · -- the inverse of the chart is continuous
    have hT : Continuous fun y : φ.target => (⟨φ.symm y, φ.map_target y.2⟩ : φ.source) :=
      (continuousOn_iff_continuous_domRestrict.1 φ.continuousOn_symm).subtype_mk _
    obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (hV.preimage hT)
    have himg : sideChart (hφ.subset.trans inter_subset_right) '' V =
        (fun p : side => g p) ⁻¹' (O ∩ U) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hg : g (sideChart (hφ.subset.trans inter_subset_right) x) = φ x := g.apply_symm_apply _
        rw [mem_preimage, hg]
        refine ⟨(Set.ext_iff.1 hOV ⟨φ x, φ.map_source x.2⟩).2 ?_,
          (hφ.subset (φ.map_source x.2)).1⟩
        simpa only [mem_preimage, φ.left_inv x.2] using hx
      · rintro ⟨hpO, hpU⟩
        have hp : g p ∈ φ.target := hφ.superset ⟨hpU, p, p.2, rfl⟩
        refine ⟨⟨φ.symm (g p), φ.map_target hp⟩, (Set.ext_iff.1 hOV ⟨g p, hp⟩).1 hpO, ?_⟩
        refine Subtype.ext ?_
        show g.symm (φ (φ.symm (g p))) = p
        rw [φ.right_inv hp, g.symm_apply_apply]
    rw [himg]
    exact (hO.inter hU).preimage (g.continuous.comp continuous_subtype_val)

/-- A chart onto an open part of a closed half-space of hyperbolic 3-space is, near each point of
its domain, a chart of a 3-manifold with boundary. -/
theorem exists_openPartialHomeomorph (hs : IsOpen φ.source) (hU : IsOpen U)
    (hφ : φ.target = U ∩ g '' side) {x : M} (hx : x ∈ φ.source) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      x ∈ Φ.source ∧ (Φ x).1 0 = (g.symm (φ x)).z.re := by
  have : Nonempty φ.source := ⟨⟨x, hx⟩⟩
  let incl := hs.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : φ.source → M)
  refine ⟨incl.symm.trans ((isOpenEmbedding_sideCoords.comp
    (isOpenEmbedding_sideChart hU hφ)).toOpenPartialHomeomorph _), ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨⟨⟨x, hx⟩, mem_univ _, rfl⟩, mem_univ _⟩
  · show (sideCoords (sideChart _ (incl.symm x))).1 0 = _
    rw [show incl.symm x = ⟨x, hx⟩ from incl.left_inv (x := ⟨x, hx⟩) (mem_univ _)]
    rfl

/-- **The boundary of the manifold in half-space charts**: a chart onto an open part of a closed
half-space of hyperbolic 3-space sends exactly the boundary points of the manifold to the plane that
bounds the half-space. -/
theorem mem_boundary_iff (hs : IsOpen φ.source) (hU : IsOpen U) (hφ : φ.target = U ∩ g '' side)
    {x : M} (hx : x ∈ φ.source) : x ∈ TopManifold.boundary 3 M ↔ φ x ∈ g '' verticalPlane := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := exists_openPartialHomeomorph hs hU hφ hx
  rw [TopManifold.Charts.mem_boundary_iff_of_mem_source Φ hxΦ, hΦ]
  constructor
  · exact fun h => ⟨g.symm (φ x), h, g.apply_symm_apply _⟩
  · rintro ⟨p, hp, e⟩
    rw [← e, g.symm_apply_apply]
    exact hp

/-- The same for Mathlib's boundary of a manifold with charts in the Euclidean half-space. -/
theorem mem_modelBoundary_iff [ChartedSpace (EuclideanHalfSpace 3) M] (hs : IsOpen φ.source)
    (hU : IsOpen U) (hφ : φ.target = U ∩ g '' side) {x : M} (hx : x ∈ φ.source) :
    x ∈ (𝓡∂ 3).boundary M ↔ φ x ∈ g '' verticalPlane := by
  rw [← TopManifold.Charts.boundary_eq_modelBoundary, mem_boundary_iff hs hU hφ hx]

end ComparisonTheorems.GeodesicBoundary
