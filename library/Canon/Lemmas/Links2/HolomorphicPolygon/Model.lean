/-
Regular holomorphic polygons in a complex vector space.
-/
import Canon.Published2.HolomorphicPolygon.Regular
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Holomorphic polygons in a vector space

In `ℂ^d` no chart enters the linearised equation of a holomorphic polygon and the conditions on its
infinitesimal deformations.

## Main results

* `Published2.HolomorphicPolygon.linearization_model`: the linearised equation.
* `Published2.HolomorphicPolygon.hasVertexDecay_model_iff`: the decay at a vertex.
* `Published2.HolomorphicPolygon.mem_deformations_model_iff`: the infinitesimal deformations.
-/

open scoped Manifold ContDiff Topology

open FloerAnalysis HeegaardFloer Metric

noncomputable section

namespace Published2.HolomorphicPolygon

variable {d m : ℕ}

theorem extChartAt_model (p : Fin d → ℂ) :
    (extChartAt 𝓘(ℝ, Fin d → ℂ) p : (Fin d → ℂ) → Fin d → ℂ) = id := by
  rw [extChartAt_model_space_eq_id]
  rfl

/-- In a vector space the derivative of the chart is the identity. -/
theorem mfderiv_extChartAt_model (p q : Fin d → ℂ) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) p) q :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = ContinuousLinearMap.id ℝ _ := by
  rw [extChartAt_model]
  exact mfderiv_id

/-- In a vector space a family is its own chart expression. -/
theorem familyInChart_model (J : ℂ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (p : Fin d → ℂ) (q : ℂ × (Fin d → ℂ)) :
    familyInChart (X := Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) J p q = J q.1 q.2 := by
  have h0' : ((extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm : (Fin d → ℂ) → Fin d → ℂ) = id := by
    rw [extChartAt_model_space_eq_id]
    rfl
  have h2 : (mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm
      (Set.range 𝓘(ℝ, Fin d → ℂ)) q.2 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      ContinuousLinearMap.id ℝ _ := by
    rw [h0', modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
    exact mfderiv_id
  have h3 : (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm q.2 = q.2 := congrFun h0' q.2
  ext1 v
  change (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) p)
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm q.2) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (J q.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm q.2)
      ((mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm
        (Set.range 𝓘(ℝ, Fin d → ℂ)) q.2 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v)) = J q.1 q.2 v
  rw [h2, mfderiv_extChartAt_model, h3]
  rfl

/-- **The linearised equation in a vector space.** -/
theorem linearization_model (J : ℂ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (u ξ : ℂ → Fin d → ℂ) (z : ℂ) :
    linearization (X := Fin d → ℂ) J u ξ z =
      fderiv ℝ ξ z 1 + J z (u z) (fderiv ℝ ξ z Complex.I) +
        fderiv ℝ (J z) (u z) (ξ z) (fderiv ℝ u z Complex.I) := by
  have h1 : (fun w => (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)) (u w) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (ξ w)) = ξ :=
    funext fun w => by rw [mfderiv_extChartAt_model]; rfl
  have h2 : (fun e => familyInChart (X := Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) J (u z) (z, e)) = J z :=
    funext fun e => familyInChart_model J (u z) (z, e)
  change fderiv ℝ (fun w => (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)) (u w) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (ξ w)) z 1 +
      J z (u z) (fderiv ℝ (fun w => (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)) (u w) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (ξ w)) z
          Complex.I) +
      fderiv ℝ (fun e => familyInChart (X := Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) J (u z) (z, e))
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) (u z)) (ξ z)
        (fderiv ℝ ((extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) : (Fin d → ℂ) → Fin d → ℂ) ∘ u) z
          Complex.I) = _
  rw [h1, h2, extChartAt_model]
  rfl

/-- In a vector space a vector field along a map is smooth where the map and the field are. -/
theorem contMDiffOn_field_model_iff {u ξ : ℂ → Fin d → ℂ} {s : Set ℂ} :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) s ↔
      ContDiffOn ℝ ∞ u s ∧ ContDiffOn ℝ ∞ ξ s := by
  simp only [← contMDiffOn_iff_contDiffOn]
  refine ⟨fun h => ⟨fun z hz => ?_, fun z hz => ?_⟩, fun h z hz => ?_⟩
  · exact (Bundle.contMDiffWithinAt_totalSpace.1 (h z hz)).1
  · have h2 := (Bundle.contMDiffWithinAt_totalSpace.1 (h z hz)).2
    simpa only [trivializationAt_model_space_apply] using h2
  · rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨h.1 z hz, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact h.2 z hz

/-- The function `ν` of the open disk decays at the point `v` of the circle, with its first
derivatives, exponentially in the coordinates of a strip. -/
def DecaysAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ν : ℂ → F) (v : ℂ) : Prop :=
  ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ z in 𝓝[ball 0 1] v,
    ‖ν z‖ ≤ C * ‖z - v‖ ^ δ ∧ ‖fderiv ℝ ν z‖ ≤ C * ‖z - v‖ ^ (δ - 1)

theorem DecaysAt.tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : ℂ → F} {v : ℂ}
    (h : DecaysAt ν v) : Filter.Tendsto ν (𝓝[ball 0 1] v) (𝓝 0) := by
  obtain ⟨δ, hδ, C, hC⟩ := h
  refine squeeze_zero_norm' (hC.mono fun _ h => h.1) ?_
  have h1 : Filter.Tendsto (fun z => C * ‖z - v‖ ^ δ) (𝓝 v) (𝓝 (C * ‖v - v‖ ^ δ)) :=
    ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr hδ.le).continuousAt
      |>.const_mul C
  rw [sub_self, norm_zero, Real.zero_rpow hδ.ne', mul_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- Only the values in the disk near the point count for the decay. -/
theorem decaysAt_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ν ν' : ℂ → F} {v : ℂ}
    (h : ν =ᶠ[𝓝[ball 0 1] v] ν') : DecaysAt ν v ↔ DecaysAt ν' v := by
  refine exists_congr fun δ => and_congr_right fun _ => exists_congr fun C => ?_
  refine Filter.eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 h] with z hz h1
  rw [isOpen_ball.nhdsWithin_eq hz] at h1
  rw [h1.self_of_nhds, Filter.EventuallyEq.fderiv_eq h1]

/-- In a vector space no chart enters the decay at a vertex. -/
theorem hasVertexDecay_model_iff {u ξ : ℂ → Fin d → ℂ} {v : ℂ} :
    HasVertexDecay (X := Fin d → ℂ) u ξ v ↔ DecaysAt ξ v := by
  refine iff_of_eq (congrArg (DecaysAt · v) (funext fun z => ?_))
  exact DFunLike.congr_fun (mfderiv_extChartAt_model (u v) (u z)) (ξ z)

/-- In a vector space a field along a smooth polygon is smooth and tangent to the sides where its
values are. -/
theorem isTangentToSides_model_iff {P : PolygonVertices m} {T : Fin (m + 1) → Set (Fin d → ℂ)}
    {u ξ : ℂ → Fin d → ℂ}
    (hu : ContDiffOn ℝ ∞ u
      (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I))) :
    IsTangentToSides (X := Fin d → ℂ) P T u ξ ↔
      ContDiffOn ℝ ∞ ξ
        (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) ∧
      ∀ j, ∀ t ∈ Set.Ioo (P.angle j.succ) (P.angle j.castSucc),
        ξ (Complex.exp (t * Complex.I)) ∈
          tangentVectors (T j) (u (Complex.exp (t * Complex.I))) :=
  and_congr_left fun _ => contMDiffOn_field_model_iff.trans (and_iff_right hu)

/-- **The infinitesimal deformations in a vector space.** -/
theorem mem_deformations_model_iff {P : PolygonVertices m} {T : Fin (m + 1) → Set (Fin d → ℂ)}
    {u ξ : ℂ → Fin d → ℂ}
    (hu : ContDiffOn ℝ ∞ u
      (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I))) :
    ξ ∈ deformations (X := Fin d → ℂ) P T u ↔
      (ContDiffOn ℝ ∞ ξ
        (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) ∧
      ∀ j, ∀ t ∈ Set.Ioo (P.angle j.succ) (P.angle j.castSucc),
        ξ (Complex.exp (t * Complex.I)) ∈
          tangentVectors (T j) (u (Complex.exp (t * Complex.I)))) ∧
      ∀ j : Fin (m + 1), DecaysAt ξ (Complex.exp (P.angle j.castSucc * Complex.I)) :=
  and_congr (isTangentToSides_model_iff hu) (forall_congr' fun _ => hasVertexDecay_model_iff)

end Published2.HolomorphicPolygon

end
