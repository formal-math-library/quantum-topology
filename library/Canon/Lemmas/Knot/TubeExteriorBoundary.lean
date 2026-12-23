/-
The boundary of a link exterior, as a topological 3-manifold, is the union of the boundary tori.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.TopManifold.Boundary

/-!
# The boundary of a link exterior

Let `T : Knot.Tube L` be a tubular neighbourhood of a link in a Hausdorff 3-manifold `M` without
boundary.  The boundary of the exterior `T.exterior`, a space with the subspace topology, in the
intrinsic sense of `TopManifold.boundary`, is the union of the boundary tori of the tube.

* `Knot.Tube.notMem_boundary_exterior`: a point of the exterior off the closed tubular
  neighbourhood is not a boundary point; it has a neighbourhood that is open in `M`.
* `Knot.Tube.mem_boundary_exterior`: a point of a boundary torus is a boundary point of the
  exterior; a collar of the torus in the exterior is the image under the tube of the points
  `(t, w)` with `‖w‖ ≥ 1`, which the inversion `w ↦ w⁻¹` turns into a punctured closed disc.
* `Knot.Tube.boundary_exterior`: the boundary of the exterior is the union of the boundary tori.
* `Knot.Tube.boundary_exterior_knot`: for a knot it is the boundary torus.
-/

open scoped Manifold
open Set Metric Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- On a strip of width `2π` in the circle coordinate a parametrization of a tube is
injective. -/
theorem injOn_strip (T : Tube L) (i : Fin n) (t₀ : ℝ) :
    InjOn (T i) {q : ℝ × ℂ | q.1 ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi)} := by
  rintro ⟨s, w⟩ hs ⟨t, w'⟩ ht h
  obtain ⟨-, hw, k, hk⟩ := T.injective h
  have hs' : s ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi) := hs
  have ht' : t ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi) := ht
  have h1 : |s - t| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [hs'.1, hs'.2, ht'.1, ht'.2]
  have h2 : |(k : ℝ)| < 1 := by
    rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    by_contra hcon
    push Not at hcon
    nlinarith [Real.pi_pos]
  have h3 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [h3] at hk
  have h4 : s = t := by
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  rw [h4, hw]

/-- A point of the exterior that lies off the closed tubular neighbourhood is not a boundary
point of the exterior: around it the exterior is an open subset of the ambient manifold. -/
theorem notMem_boundary_exterior [T2Space M] (T : Tube L) {y : T.exterior}
    (hy : (y : M) ∉ T.closedTube) : y ∉ TopManifold.boundary 3 T.exterior := by
  have hU : IsOpen T.closedTubeᶜ := T.isClosed_closedTube.isOpen_compl
  have hsub : T.closedTubeᶜ ⊆ T.exterior := by
    intro x hx hx'
    apply hx
    rw [T.closedTube_eq]
    exact Or.inl hx'
  have hf : IsOpenEmbedding (inclusion hsub) :=
    IsOpenEmbedding.inclusion hsub (hU.preimage continuous_subtype_val)
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hf ⟨(y : M), hy⟩
  have hy' : inclusion hsub ⟨(y : M), hy⟩ = y := Subtype.ext rfl
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  rw [hy', TopManifold.boundary_subtype_of_isOpen hU, hM] at h
  exact fun hmem => (h.1 hmem).elim

/-- A point of a boundary torus is a boundary point of the exterior. -/
theorem mem_boundary_exterior (T : Tube L) {y : T.exterior} {i : Fin n}
    (hy : (y : M) ∈ T.boundaryTorus i) : y ∈ TopManifold.boundary 3 T.exterior := by
  obtain ⟨⟨t₀, w₀⟩, ⟨-, hw₀⟩, hyT⟩ := hy
  have hw₀' : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.1 hw₀
  have hw₀ne : w₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw₀'
    exact zero_ne_one hw₀'
  -- the strip of the tube around the point, without the core
  let A : Set (ℝ × ℂ) := {q | q.1 ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi) ∧ q.2 ≠ 0}
  have hA : IsOpen A :=
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_compl_singleton.preimage continuous_snd)
  have hTA : IsOpenEmbedding fun q : A => T i (q : ℝ × ℂ) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((T.continuous i).comp continuous_subtype_val) (fun p q h => ?_)
      ((T.isOpenMap i).comp hA.isOpenEmbedding_subtypeVal.isOpenMap)
    exact Subtype.ext (T.injOn_strip i t₀ p.2.1 q.2.1 h)
  -- the model: a strip of the product of the line with the punctured closed disc
  let V : Set (ℝ × closedBall (0 : ℂ) 1) :=
    {p | p.1 ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi) ∧ (p.2 : ℂ) ≠ 0}
  have hV : IsOpen V :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_compl_singleton.preimage (continuous_subtype_val.comp continuous_snd))
  have hnorm : ∀ p : V, 1 ≤ ‖((p : ℝ × closedBall (0 : ℂ) 1).2 : ℂ)⁻¹‖ := by
    intro p
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.2 p.2.2)).2 (mem_closedBall_zero_iff.1 p.1.2.2)
  -- the inversion of the disc coordinate, from the model into the strip
  let g : V → A := fun p =>
    ⟨((p : ℝ × closedBall (0 : ℂ) 1).1, ((p : ℝ × closedBall (0 : ℂ) 1).2 : ℂ)⁻¹),
      p.2.1, inv_ne_zero p.2.2⟩
  have hgc : Continuous g := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact Continuous.inv₀ (by fun_prop) fun p => p.2.2
  have hg : IsEmbedding g := by
    have hh : Continuous fun q : A => ((q : ℝ × ℂ).1, ((q : ℝ × ℂ).2)⁻¹) := by
      refine Continuous.prodMk (by fun_prop) ?_
      exact Continuous.inv₀ (by fun_prop) fun q => q.2.2
    refine IsEmbedding.of_comp hgc hh ?_
    have he : ((fun q : A => ((q : ℝ × ℂ).1, ((q : ℝ × ℂ).2)⁻¹)) ∘ g) =
        (Prod.map id Subtype.val) ∘ (Subtype.val : V → ℝ × closedBall (0 : ℂ) 1) := by
      funext p
      change ((p : ℝ × closedBall (0 : ℂ) 1).1,
        (((p : ℝ × closedBall (0 : ℂ) 1).2 : ℂ)⁻¹)⁻¹) = _
      rw [inv_inv]
      rfl
    rw [he]
    exact (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  -- the collar of the boundary torus in the exterior
  let j : V → T.exterior := fun p =>
    ⟨T i ((p : ℝ × closedBall (0 : ℂ) 1).1, ((p : ℝ × closedBall (0 : ℂ) 1).2 : ℂ)⁻¹),
      T.apply_mem_exterior_iff.2 (hnorm p)⟩
  have hjc : Continuous j := Continuous.subtype_mk (hTA.continuous.comp hgc) _
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.of_comp hjc continuous_subtype_val (hTA.isEmbedding.comp hg), ?_⟩
    have hr : range j = Subtype.val ⁻¹' (range fun q : A => T i (q : ℝ × ℂ)) := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨g p, rfl⟩
      · rintro ⟨q, hq⟩
        have hq1 : 1 ≤ ‖(q : ℝ × ℂ).2‖ := by
          have hz : T i ((q : ℝ × ℂ).1, (q : ℝ × ℂ).2) ∈ T.exterior := by
            have : T i (q : ℝ × ℂ) = (z : M) := hq
            rw [show ((q : ℝ × ℂ).1, (q : ℝ × ℂ).2) = (q : ℝ × ℂ) from rfl, this]
            exact z.2
          exact T.apply_mem_exterior_iff.1 hz
        have hq2 : ‖((q : ℝ × ℂ).2)⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ hq1
        refine ⟨⟨((q : ℝ × ℂ).1, ⟨((q : ℝ × ℂ).2)⁻¹, mem_closedBall_zero_iff.2 hq2⟩),
          q.2.1, inv_ne_zero q.2.2⟩, Subtype.ext ?_⟩
        change T i ((q : ℝ × ℂ).1, (((q : ℝ × ℂ).2)⁻¹)⁻¹) = (z : M)
        rw [inv_inv]
        exact hq
    rw [hr]
    exact hTA.isOpen_range.preimage continuous_subtype_val
  -- the point of the model over the given point
  have hw₀inv : ‖w₀⁻¹‖ = 1 := by rw [norm_inv, hw₀', inv_one]
  let p₀ : V := ⟨(t₀, ⟨w₀⁻¹, mem_closedBall_zero_iff.2 hw₀inv.le⟩),
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, inv_ne_zero hw₀ne⟩
  have hjp : j p₀ = y := by
    refine Subtype.ext ?_
    change T i (t₀, (w₀⁻¹)⁻¹) = (y : M)
    rw [inv_inv]
    exact hyT
  rw [← hjp, TopManifold.mem_boundary_iff_of_isOpenEmbedding hj,
    TopManifold.boundary_subtype_of_isOpen hV]
  change ((t₀, (⟨w₀⁻¹, mem_closedBall_zero_iff.2 hw₀inv.le⟩ : closedBall (0 : ℂ) 1)) :
    ℝ × closedBall (0 : ℂ) 1) ∈ TopManifold.boundary (2 + 1) (ℝ × closedBall (0 : ℂ) 1)
  rw [TopManifold.mem_boundary_prod_iff' (k := 2) (m := 1)
    ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩
    (Manifold3.exists_complexClosedBall_chart _), TopManifold.boundary_complexClosedBall]
  exact hw₀inv

/-- **The boundary of a link exterior.**  The boundary of the exterior of a link in a Hausdorff
3-manifold without boundary, as a topological `3`-manifold, is the union of the boundary tori of
the tube. -/
theorem boundary_exterior [T2Space M] (T : Tube L) :
    TopManifold.boundary 3 T.exterior = Subtype.val ⁻¹' ⋃ i, T.boundaryTorus i := by
  ext y
  constructor
  · intro hy
    by_contra hne
    refine T.notMem_boundary_exterior (y := y) (fun hc => ?_) hy
    rw [T.closedTube_eq] at hc
    rcases hc with hc | hc
    · exact y.2 hc
    · exact hne hc
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact T.mem_boundary_exterior hi

/-- The boundary of the exterior of a knot in a Hausdorff 3-manifold without boundary, as a
topological `3`-manifold, is the boundary torus of the tube. -/
theorem boundary_exterior_knot [T2Space M] {K : Link (𝓡 3) M 1} (T : Tube K) :
    TopManifold.boundary 3 T.exterior = Subtype.val ⁻¹' T.boundaryTorus 0 := by
  rw [T.boundary_exterior]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rwa [Subsingleton.elim i 0] at hi
  · intro hx
    exact mem_iUnion.2 ⟨0, hx⟩

end Knot.Tube
