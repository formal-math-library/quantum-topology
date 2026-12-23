import Canon.Lemmas.FurtherNotions.SingularManifold.FootVectors
import Canon.Lemmas.FurtherNotions.SingularManifold.Strata

/-!
# The cut-open strata depend continuously on the tangent vectors

The point and vector of a cut-open stratum are continuous in the tangent vector that gives them, and
over the core of the stratum so is the inverse.
-/

open Bundle HigherBord Set Function Filter

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}

/-- The point of the cut-open stratum is continuous in the point of the stratum. -/
theorem IsBody.continuous_fst_cut (B : C.IsBody r β) (j : Fin (k + 1)) :
    Continuous fun y : S.Stratum j => mapFirst (stretch C.a) (k - j) (C.profile β j y) := by
  refine continuous_pi fun q => ?_
  have h1 := (B.contMDiff_profile (j := j) q).continuous
  unfold mapFirst
  split_ifs
  · exact continuous_stretch.comp h1
  · exact h1

/-- The point and vector of the cut-open stratum are continuous in the tangent vector. -/
theorem IsBody.continuous_cut (B : C.IsBody r β) (j : Fin (k + 1)) : Continuous (C.cut β r j) := by
  refine ((B.continuous_fst_cut j).comp (FiberBundle.continuous_proj _ _)).prodMk ?_
  exact (continuous_extendZero r).comp ((contMDiff_snd_tangentBundle_modelSpace (n := 0)
    (Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ)).continuous.comp
      ((B.isProfile j).smooth.continuous_tangentMap (by simp)))

/-- The point of the stratum is determined by that of the cut-open stratum. -/
theorem IsBody.injective_fst_cut (B : C.IsBody r β) (j : Fin (k + 1)) :
    Injective fun y : S.Stratum j => mapFirst (stretch C.a) (k - j) (C.profile β j y) :=
  fun _ _ h => (B.isProfile j).injective (funext fun p : Fin r =>
    congrFun (mapFirst_injective stretch_injective _ h) p)

/-- Tangent vectors at the points of the core converge when the points and vectors of the cut-open
stratum do. -/
theorem IsBody.tendsto_of_tendsto_cut [T2Space M] (B : C.IsBody r β) {j : Fin (k + 1)} {α : Type*}
    {l : Filter α} {u : α → TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)}
    {v : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)} (hu : ∀ q, (u q).1 ∈ C.core j)
    (h : Tendsto (fun q => C.cut β r j (u q)) l (𝓝 (C.cut β r j v))) : Tendsto u l (𝓝 v) := by
  have ha := C.pos
  refine tendsto_of_tendsto_mfderiv ((B.isProfile j).smooth.of_le (by simp))
    ((B.isProfile j).immersive v.1) ?_ ?_
  · refine (C.isCompact_le j (C.a / 2) (by linarith)).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall hu) fun y _ hy => B.injective_fst_cut j ?_
    have h1 := hy.continuousAt_comp (B.continuous_fst_cut j).continuousAt
    exact eq_of_nhds_neBot (ClusterPt.mono h1 ((continuous_fst.tendsto _).comp h))
  · have h1 : Continuous fun e : PointVector => fun p : Fin r => e.2 p :=
      continuous_pi fun p => (continuous_apply (p : ℕ)).comp continuous_snd
    have h2 : ∀ w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j),
        (fun p : Fin r => (C.cut β r j w).2 p) =
          mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, Fin r → ℝ) (C.coords β r j) w.1 w.2 := fun w =>
      funext fun p => dif_pos p.2
    have h3 := (h1.tendsto _).comp h
    refine (h3.congr fun q => h2 (u q)).trans_eq ?_
    exact congrArg 𝓝 (h2 v)

end ConeMaps.CollarSystem

end CobordismSingularities
