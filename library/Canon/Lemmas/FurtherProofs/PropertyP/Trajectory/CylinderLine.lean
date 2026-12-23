/-
Solutions of the perturbed equation of anti-self-duality on a part of a cylinder are gradient lines.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TemporalPath

/-!
# Gradient lines on parts of a cylinder

A connection on the part of the cylinder over an open set of times, which solves the perturbed
equation of anti-self-duality over a closed set of times, is there a gradient line of the perturbed
Chern-Simons function, with the time reversed and in a smooth twisted gauge which removes the
component in the direction of time.  The perturbation may depend on the time.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.exists_movingLine`
* `FurtherProofs.PropertyP.IsConnectionOver.exists_gradientLine`: the perturbation is constant.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FarTopology.InstantonClosed (formVelocity IsSmoothFamily)
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}
  {f : InstantonFloer.Closed.OrientedFrame o} {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {P : InstantonFloer.Closed.PerturbationFamily f} {π : P.Element} {O J : Set ℝ}
  {B : Fin 4 → ℝ × N → ℍ[ℝ]}

/-- **Solutions on a part of a cylinder are gradient lines** of a perturbation which depends on the
time. -/
theorem IsConnectionOver.exists_movingLine {π : ℝ → P.Element} (hB : IsConnectionOver (𝓡 3) q O B)
    (ht : IsTwist f.toFun q) (hO : IsOpen O) (hJ : IsClosed J) (hJO : J ⊆ O)
    (hflow : ∀ t ∈ J, ∀ i y, curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y) +
      curvature (isLocalFrameOn_cylinderFrame f.isFrame) B (i + 1).succ (i + 2).succ (t, y) +
        P.gradient (π t) (fun i y => B i.succ (t, y)) i y = 0) :
    ∃ (u : ℝ → N → ℍ[ℝ]) (C : ℝ → Fin 3 → N → ℍ[ℝ]), IsSmoothFamily u ∧
      (∀ t, u t ∈ gaugeGroup (𝓡 3) q) ∧ IsConnectionPath (𝓡 3) q C ∧ ∀ t ∈ J,
        (∀ y, HasDerivAt (fun s => u s y) (-B 0 (t, y) * u t y) t) ∧
        C (-t) = gaugeTransform f.toFun (u t) (fun i y => B i.succ (t, y)) ∧
        formVelocity C (-t) = InstantonFloer.Closed.vectorField P (π t) (C (-t)) ∧
        ∀ i y, ‖formVelocity C (-t) i y‖ =
          ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y)‖ := by
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ)
    hO.isClosed_compl hJ (disjoint_compl_left_iff_subset.2 hJO)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  let D : Fin 4 → ℝ × N → ℍ[ℝ] := fun i p => χ p.1 • B i p
  have hD : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (D i) := fun i p => by
    by_cases hp : p.1 ∈ O
    · exact (χ.contMDiff.comp contMDiff_fst).contMDiffAt.smul (hB.contMDiffAt i p hp)
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (hχ0 p.1 hp)] with z hz
      simp only [D, hz, zero_smul]
  have hχO : ∀ t ∉ O, χ t = 0 := fun t ht => (hχ0 t ht).self_of_nhds
  have hre : ∀ i p, (D i p).re = 0 := fun i p => by
    by_cases hp : p.1 ∈ O
    · simp [D, hB.re_eq_zero i p hp]
    · simp [D, hχO _ hp]
  have htw : ∀ i g t x, D i (t, g • x) = q g * D i (t, x) * (q g)⁻¹ := fun i g t x => by
    by_cases hp : t ∈ O
    · simp only [D, hB.smul i g t x hp, mul_smul_comm, smul_mul_assoc]
    · simp [D, hχO t hp]
  have heq : ∀ t ∈ J, ∀ i y, D i =ᶠ[𝓝 (t, y)] B i := fun t ht i y => by
    filter_upwards [continuous_fst.continuousAt.eventually (hχ1 t ht)] with p hp
    simp only [D, hp, one_smul]
  have hslice : ∀ t ∈ J, timeSlice D t = fun i y => B i.succ (t, y) :=
    fun t ht => funext fun i => funext fun y => (heq t ht i.succ y).eq_of_nhds
  have hcurv : ∀ t ∈ J, ∀ i k y, curvature (isLocalFrameOn_cylinderFrame f.isFrame) D i k (t, y) =
      curvature (isLocalFrameOn_cylinderFrame f.isFrame) B i k (t, y) :=
    fun t ht i k y => curvature_congr _ (fun i => heq t ht i y) i k
  obtain ⟨u, hu, hug, hud, C, hC, hCs, hCc, hCv, hCf⟩ := exists_temporalPath (P := P) (π := π) ht hD
    hre htw (J := J) fun t ht i y => by
      rw [hcurv t ht, hcurv t ht, hslice t ht]
      exact hflow t ht i y
  refine ⟨u, C, hu, hug, ⟨hCc, hCs⟩, fun t ht => ⟨fun y => ?_, ?_,
    by simpa using hCf (-t) (by rwa [neg_neg]), fun i y => ?_⟩⟩
  · rw [← (heq t ht 0 y).eq_of_nhds]
    exact hud t y
  · rw [hC, neg_neg, hslice t ht]
  · rw [hCv, neg_neg, norm_neg, norm_mul, norm_mul, norm_inv, (hug t).2.1, inv_one, one_mul,
      mul_one, hcurv t ht]

/-- **Solutions on a part of a cylinder are gradient lines.** -/
theorem IsConnectionOver.exists_gradientLine (hB : IsConnectionOver (𝓡 3) q O B)
    (ht : IsTwist f.toFun q) (hO : IsOpen O) (hJ : IsClosed J) (hJO : J ⊆ O)
    (hflow : ∀ t ∈ J, ∀ i y, curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y) +
      curvature (isLocalFrameOn_cylinderFrame f.isFrame) B (i + 1).succ (i + 2).succ (t, y) +
        P.gradient π (fun i y => B i.succ (t, y)) i y = 0) :
    ∃ (u : ℝ → N → ℍ[ℝ]) (C : ℝ → Fin 3 → N → ℍ[ℝ]), IsSmoothFamily u ∧
      (∀ t, u t ∈ gaugeGroup (𝓡 3) q) ∧ IsConnectionPath (𝓡 3) q C ∧ ∀ t ∈ J,
        (∀ y, HasDerivAt (fun s => u s y) (-B 0 (t, y) * u t y) t) ∧
        C (-t) = gaugeTransform f.toFun (u t) (fun i y => B i.succ (t, y)) ∧
        formVelocity C (-t) = InstantonFloer.Closed.vectorField P π (C (-t)) ∧
        ∀ i y, ‖formVelocity C (-t) i y‖ =
          ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y)‖ :=
  hB.exists_movingLine (π := fun _ => π) ht hO hJ hJO hflow

end FurtherProofs.PropertyP
