/-
The surfaces of a cube of resolutions run out to the outgoing end.
-/
import Canon.Lemmas.Supplements.InstantonFloer.CrossingSaddle
import Canon.Lemmas.FurtherProofs.SingularCobordism.OpenComponents
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleArcs
import Canon.Lemmas.FurtherProofs.SingularCube.Vertices

/-!
# Strata of the cobordisms of a cube of resolutions

The surfaces of a cube of resolutions consist of saddles and products.  So each point of them, and
each point of their complements, is joined to a late time in its stratum.

## Main result

* `FurtherProofs.SingularCube.exists_isPreconnected_late`
-/

open scoped Manifold
open InstantonFloer.CubeExample Metric Set SingularInstanton

namespace FurtherProofs.SingularCube

open Orbifold

/-- **All strata of the cobordisms of a cube of resolutions meet the outgoing end.** -/
theorem exists_isPreconnected_late {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
    {v u : Fin P.numCrossings → Fin 2} (h : u ≤ v)
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {G : Gram4} (hD : IsStructureOf D (hopfSurface (X.surface v u h).carrier (X.ball u)) G)
    (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ C, IsPreconnected C ∧ q ∈ C ∧ (∃ y ∈ C, 1 < y.1) ∧ ∀ y ∈ C, y ∈ D.zeros ↔ q ∈ D.zeros := by
  have hline (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      IsPreconnected (range fun s : ℝ => (s, z)) :=
    isPreconnected_range (continuous_id.prodMk continuous_const)
  by_cases hq : q ∈ D.zeros
  · simp only [hq, iff_true]
    by_cases hz : ∀ s : ℝ, (s, q.2) ∈ D.zeros
    · exact ⟨_, hline q.2, ⟨q.1, rfl⟩, ⟨(2, q.2), ⟨2, rfl⟩, one_lt_two⟩, forall_mem_range.2 hz⟩
    -- a saddle
    obtain ⟨x, hx, hqx⟩ | ⟨θ, hθ⟩ := (hD.mem_zeros_iff q).1 hq
    · have hb : toQuaternion (Knot.stereoInv x) ∈ crossingBalls X.chart {i | v i ≠ u i} := by
        by_contra hb
        rw [← show toQuaternion q.2 = _ from hqx] at hb
        exact hz fun s => (hD.mem_zeros_iff _).2 ((mem_hopfSurface_iff X h hb s).2
          ((mem_hopfSurface_iff X h hb q.1).1 ((hD.mem_zeros_iff q).1 hq)))
      obtain ⟨i, hi, hxi⟩ := stereo_mem_crossingBalls.1 hb
      have h1 := (X.surface_standard v u h i hi).trans
        (congrArg _ (Supplements.crossingSaddle_eq 1))
      obtain ⟨⟨p, t⟩, ⟨hp, hpt⟩, hpx⟩ := h1.le ⟨hx, hxi, trivial⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpx
      obtain ⟨A, hA, hAc, hpA, hA0, p₁, hp₁, hn⟩ := exists_isPreconnected_turnEquation 1 hp hpt
      obtain ⟨_, _, _, _, -, -, -, hφ, -⟩ := X.isDirectedCube.1
      let g (p : EuclideanSpace ℝ (Fin 3)) := Knot.stereoInv (X.chart i p)
      have hg : Continuous g := Knot.continuous_stereoInv.comp (hφ i).1.1.continuous
      have hD' {s : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1)
          (hp' : turnEquation 1 (s, p) = 0) : (s, g p) ∈ D.zeros :=
        (hD.mem_zeros_iff _).2 (.inl ⟨_, (h1.ge ⟨(p, s), ⟨hp, hp'⟩, rfl⟩).1, rfl⟩)
      have h2 (s : ℝ) : turnEquation 1 (s, p₁) = 0 ↔ IsRayPoint p₁ :=
        turnEquation_eq_zero_iff_ray 1 (x := (s, p₁)) (by norm_num [hn])
      refine ⟨(fun p => (q.1, g p)) '' A ∪ range fun s : ℝ => (s, g p₁),
        .union (q.1, g p₁) ⟨p₁, hp₁, rfl⟩ ⟨q.1, rfl⟩
          (hAc.image _ (continuous_const.prodMk hg).continuousOn) (hline _),
        .inl ⟨p, hpA, Prod.ext rfl (Subtype.ext
          (Quaternion.linearIsometryEquivTuple.symm.injective hqx)).symm⟩,
        ⟨(2, g p₁), .inr ⟨2, rfl⟩, one_lt_two⟩, ?_⟩
      rintro _ (⟨p', hp', rfl⟩ | ⟨s, rfl⟩)
      exacts [hD' (mem_closedBall_zero_iff.1 (hA hp')) (hA0 p' hp'),
        hD' hn.le ((h2 s).2 ((h2 q.1).1 (hA0 p₁ hp₁)))]
    · exact (hz fun s => (hD.mem_zeros_iff _).2 (.inr ⟨θ, hθ⟩)).elim
  · have : PreconnectedSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      inferInstanceAs (PreconnectedSpace (ConeManifold D))
    have h2 := D.isSlight_zeros (by simp)
    have h3 := h2.isPreconnected_diff isOpen_univ isPreconnected_univ
    obtain ⟨y, hy, hy'⟩ := h2.dense_compl.inter_open_nonempty
      {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 1 < q.1}
        (isOpen_lt continuous_const continuous_fst) ⟨(2, q.2), one_lt_two (α := ℝ)⟩
    exact ⟨univ \ D.zeros, h3, ⟨trivial, hq⟩, ⟨y, ⟨trivial, hy'⟩, hy⟩,
      fun z hz => iff_of_false hz.2 hq⟩

end FurtherProofs.SingularCube
