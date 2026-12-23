/-
The thickened torus is irreducible.
-/
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Lemmas.Schoenflies.Transfer
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.Irreducible

/-!
# The thickened torus

The product `T² × [0, 1]` of the torus and the interval is irreducible: a bicollared sphere misses
the two ends, so it lies in a copy of `T² × ℝ`.
-/

open Metric Set Topology

namespace Published2.HakenStage

/-- The product of the 2-sphere and the line has no boundary. -/
theorem boundary_sphere_prod_real :
    TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) = ∅ :=
  TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
    TopManifold.exists_chart_prod (k := 2) (m := 1)
      ⟨chartAt (EuclideanSpace ℝ (Fin 2)) p.1, mem_chart_source _ _⟩
      ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩

/-- Every inner point of the unit interval is a value of `t ↦ 1 / 2 + arctan t / π`. -/
theorem mem_range_arctanUnitInterval {y : unitInterval} (h0 : y ≠ 0) (h1 : y ≠ 1) :
    y ∈ range Manifold3.LevelTorus.arctanUnitInterval := by
  have hpi := Real.pi_pos
  have hlo : 0 < (y : ℝ) := unitInterval.pos_iff_ne_zero.2 h0
  have hhi : (y : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
  refine ⟨Real.tan (Real.pi * ((y : ℝ) - 1 / 2)), Subtype.ext ?_⟩
  rw [Manifold3.LevelTorus.coe_arctanUnitInterval, Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp
  ring

/-- The product of the torus and the interval is irreducible. -/
theorem isIrreducible_thickTorus :
    Manifold3.IsIrreducible ((Circle × Circle) × unitInterval) := fun c hc => by
  refine Manifold3.exists_ball_of_bicollar_of_isOpenEmbedding
    (fun _ h => Manifold3.exists_ball_of_bicollar_torus_prod_real h) (fun c hc => ?_) c hc
  refine ⟨Prod.map id Manifold3.LevelTorus.arctanUnitInterval,
    IsOpenEmbedding.id.prodMap Manifold3.LevelTorus.isOpenEmbedding_arctanUnitInterval, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h : c p ∉ TopManifold.boundary 3 ((Circle × Circle) × unitInterval) := by
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc, boundary_sphere_prod_real]
    exact notMem_empty p
  rw [TopManifold.boundary_torus_prod_unitInterval] at h
  obtain ⟨t, ht⟩ := mem_range_arctanUnitInterval (fun h0 => h (Or.inl h0)) fun h1 => h (Or.inr h1)
  exact ⟨((c p).1, t), Prod.ext rfl ht⟩

end Published2.HakenStage
