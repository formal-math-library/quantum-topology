/-
Components of the surface of a cobordism of links, and the ends of its orbifold.
-/
import Canon.InstantonFloer.CobordismMap
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Zeros
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry

/-!
# Components of surfaces

Each component of a surface in `ℝ × S³` runs out to one of the ends, or it is closed.  So each point
of the orbifold with this surface as its singular set is joined in its stratum to late points of the
ends, or to a given point on its closed component.

## Main results

* `FurtherProofs.Orbifold.ConeStructure.isSlight_zeros`: submanifolds with local equations have
  codimension two.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_lt_time`: late points of the ends.
* `FurtherProofs.Orbifold.IsStructureOf.exists_isPreconnected`: strata with closed components.
* `FurtherProofs.Orbifold.IsStructureOf.meetStrata`: **the ends meet all strata** if the surface
  has no closed component.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Module SingularInstanton
open Metric (sphere)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Submanifolds with local equations** have codimension two. -/
theorem ConeStructure.isSlight_zeros {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [J.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
    (D : ConeStructure J M) (hF : 2 ≤ finrank ℝ F) : IsSlight J D.zeros := by
  have : IsManifold J 1 M := .of_le (n := ∞) (by simp)
  refine .of_equations D.isClosed_zeros hF (F := ℂ) (by simp) fun x hx => ?_
  obtain ⟨k, hk⟩ := D.exists_mem_source x
  have h1 := (D.isEquationSystem.isOpen k).mem_nhds hk
  exact ⟨D.equation k, ((D.isEquationSystem.contMDiffOn k).contMDiffAt h1).of_le (by simp),
    D.isEquationSystem.surjective hk hx,
    Filter.mem_of_superset h1 fun y hy => (D.isEquationSystem.eq_zero_iff hy).2⟩

variable {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

/-- The component of a point of a surface is compact, or it has arbitrarily early or late points. -/
private theorem exists_connected (hS : ∀ p ∈ S, ‖p.2‖ = 1)
    {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hq : cylinderPoint q ∈ S) (r : ℝ) :
    ∃ C : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsPreconnected C ∧ q ∈ C ∧
      cylinderPoint '' C = connectedComponentIn S (cylinderPoint q) ∧
        (Bornology.IsBounded (connectedComponentIn S (cylinderPoint q)) ∨ ∃ y ∈ C, r < |y.1|) := by
  set K := connectedComponentIn S (cylinderPoint q)
  have hKS : K ⊆ S := connectedComponentIn_subset S _
  have hK : cylinderPoint '' (cylinderPoint ⁻¹' K) = K := by
    refine image_preimage_eq_of_subset fun p hp => ?_
    exact exists_cylinderPoint_eq (hS p (hKS hp))
  refine ⟨cylinderPoint ⁻¹' K, ?_, mem_connectedComponentIn hq, hK, or_iff_not_imp_right.2 ?_⟩
  · rw [← isClosedEmbedding_cylinderPoint.isInducing.isPreconnected_image, hK]
    exact isPreconnected_connectedComponentIn
  · intro h
    push Not at h
    refine ((isCompact_Icc (a := -r) (b := r)).isBounded.prod
      (Metric.isBounded_closedBall (x := (0 : ℍ[ℝ])) (r := 1))).subset fun p hp => ?_
    obtain ⟨y, rfl⟩ := exists_cylinderPoint_eq (hS p (hKS hp))
    exact ⟨abs_le.1 (h y hp), mem_closedBall_zero_iff.2 (hS _ (hKS hp)).le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **Points with an early or late first coordinate** are late points of the ends. -/
theorem QuaternionBundle.Ends.exists_forall_lt_time (W : F.Ends N ε) (R : ℝ) :
    ∃ r : ℝ, ∀ q : ConeManifold D, r < |q.1| → R < W.time q := by
  obtain ⟨r, hr⟩ := ((W.isEndSystem.isCompact_le R).image
    (f := fun y : ConeManifold D => |y.1|) (continuous_abs.comp continuous_fst)).bddAbove
  exact ⟨r, fun y hy => not_le.1 fun h => (hr ⟨y, h, rfl⟩).not_gt hy⟩

/-- **All points are joined to late points of the ends** or to a point of the set `Z`, in their
strata, if this set meets all closed components of the surface. -/
theorem IsStructureOf.exists_isPreconnected (hD : IsStructureOf D S G) (hS : ∀ p ∈ S, ‖p.2‖ = 1)
    (W : F.Ends N ε) {Z : Set (ConeManifold D)}
    (hZ : ∀ p ∈ S, Bornology.IsBounded (connectedComponentIn S p) →
      ∃ z ∈ Z, cylinderPoint z ∈ connectedComponentIn S p) (q : ConeManifold D) (R : ℝ) :
    ∃ K, IsPreconnected K ∧ q ∈ K ∧ (∃ y ∈ K, y ∈ Z ∨ R < W.time y) ∧
      ∀ y ∈ K, y ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ↔
        q ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) := by
  obtain ⟨r, hr⟩ := W.exists_forall_lt_time R
  have h1 (y : ConeManifold D) : y ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (ConeManifold D) ↔ cylinderPoint y ∈ S := by
    rw [ConeManifold.singularSet_eq]
    exact hD.mem_zeros_iff y
  by_cases hq : cylinderPoint q ∈ S
  · obtain ⟨C, hC, hqC, hCS, h⟩ := exists_connected hS hq r
    refine ⟨C, hC, hqC, ?_, fun z hz => iff_of_true ((h1 z).2 (connectedComponentIn_subset S _
      (hCS.le (mem_image_of_mem _ hz)))) ((h1 q).2 hq)⟩
    obtain h | ⟨y, hy, hyr⟩ := h
    · obtain ⟨z, hz, hzC⟩ := hZ _ hq h
      obtain ⟨y, hy, hyz⟩ := hCS.ge hzC
      exact ⟨y, hy, .inl (isClosedEmbedding_cylinderPoint.injective hyz ▸ hz)⟩
    · exact ⟨y, hy, .inr (hr y hyr)⟩
  · have : PreconnectedSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      inferInstanceAs (PreconnectedSpace (ConeManifold D))
    have h2 := D.isSlight_zeros (by simp)
    have h3 := h2.isPreconnected_diff isOpen_univ isPreconnected_univ
    obtain ⟨y, hy, hy'⟩ := h2.dense_compl.inter_open_nonempty
      {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | r < |q.1|}
        (isOpen_lt continuous_const (continuous_abs.comp continuous_fst))
        ⟨(|r| + 1, q.2), by
          show r < abs (|r| + 1)
          rw [abs_of_pos (by positivity)]
          exact (le_abs_self r).trans_lt (lt_add_one _)⟩
    have h4 (z : ConeManifold D) : z ∈ univ \ D.zeros ↔ cylinderPoint z ∉ S :=
      (and_iff_right trivial).trans (not_congr (hD.mem_zeros_iff z))
    exact ⟨univ \ D.zeros, h3, (h4 q).2 hq, ⟨y, ⟨trivial, hy'⟩, .inr (hr y hy)⟩,
      fun z hz => not_iff_not.1 (iff_of_true (mt (h1 z).1 ((h4 z).1 hz)) (mt (h1 q).1 hq))⟩

/-- **The ends meet all strata** of the orbifold of a surface without closed components. -/
theorem IsStructureOf.meetStrata (hD : IsStructureOf D S G) (hS : ∀ p ∈ S, ‖p.2‖ = 1)
    (hT : HasNoClosedComponent S) {W : F.Ends N ε} : W.MeetStrata := fun q => by
  obtain ⟨C, hC, hqC, ⟨y, hyC, hy⟩, hCS⟩ := hD.exists_isPreconnected hS W (Z := ∅)
    (fun p hp h => ((Set.ext_iff.1 hT p).2 ⟨hp, h⟩).elim) q 0
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hy.resolve_left id)
  exact ⟨C, hC, hqC, ⟨k, _, hyC, (W.endAt k).map.map_source hp⟩, hCS⟩

end FurtherProofs.Orbifold
