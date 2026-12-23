/-
Slices over which solutions with little energy are close to finitely many flat connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# Quiet systems of flat connections

On the cylinder over a closed framed three-manifold the equation of anti-self-duality is perturbed
by a term of the connections on the slices.  Flat connections of the three-manifold are a quiet
system for this term if every solution with little energy between two times is exponentially close
to one of them, in the distance from these times, and they have no parallel twisted functions.  This
is all that the analysis on a four-manifold with this end or neck uses.

## Main definitions

* `FurtherProofs.PropertyP.IsQuietSlice`: a connection which at one time is close to a constant
  path.
* `FurtherProofs.PropertyP.SliceTerm.IsSlowSolution`: solutions with little energy.
* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem`: quiet systems.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.isSlowSolution_Icc`: solutions between two times.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace J y}

/-- At the time `t` the transform of the connection `B` by `w` has no component in the direction of
time and is within `r` of the form `x` on the slice, and the curvature is at most `r`. -/
structure IsQuietSlice (hf : IsLocalFrameOn J E ∞ f univ) (B : Fin 4 → ℝ × N → ℍ[ℝ])
    (w : ℝ → N → ℍ[ℝ]) (x : Fin 3 → N → ℍ[ℝ]) (t r : ℝ) : Prop where
  hasDerivAt (y : N) : HasDerivAt (fun s => w s y) (-B 0 (t, y) * w t y) t
  norm_sub_le (i : Fin 3) (y : N) : ‖gaugeTransform f (w t) (timeSlice B t) i y - x i y‖ ≤ r
  sqrt_energyDensity_le (y : N) : √(energyDensity (isLocalFrameOn_cylinderFrame hf) B (t, y)) ≤ r

variable {hf : IsLocalFrameOn J E ∞ f univ} {G κ : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- At the times in `T` the connection `B` on the cylinder solves the equation with the term `S`,
with energy at most `ε` in the direction of time. -/
structure SliceTerm.IsSlowSolution (S : SliceTerm hf q) (T : Set ℝ) (B : Fin 4 → ℝ × N → ℍ[ℝ])
    (ε : ℝ) : Prop where
  exists_isConnectionOver : ∃ O : Set ℝ, IsOpen O ∧ T ⊆ O ∧ IsConnectionOver J q O B
  eq_zero (t : ℝ) (i : Fin 3) (y : N) : t ∈ T →
    selfDualCurvature (isLocalFrameOn_cylinderFrame hf) B i (t, y) +
      S.toFun (timeSlice B t) i y = 0
  integral_le (a b : ℝ) : a ≤ b → Icc a b ⊆ T → ∫ t in a..b, ∫ y, ∑ i : Fin 3,
    ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f ≤ ε

/-- The critical points `x` are flat and have no parallel twisted functions, and all solutions with
little energy on parts of the cylinder are exponentially close to one of them. -/
structure SliceTerm.IsQuietSystem (S : SliceTerm hf q) (x : κ → Fin 3 → N → ℍ[ℝ]) : Prop where
  isCritical (k : κ) : S.IsCritical (x k)
  toFun_eq_zero (k : κ) : S.toFun (x k) = 0
  eq_zero (k : κ) (φ : N → ℍ[ℝ]) : IsTwistedTest J q φ → (∀ i y, covDeriv f (x k) φ i y = 0) →
    φ = 0
  /-- Solutions between two times. -/
  exists_near_Icc : ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, ∀ (B : Fin 4 → ℝ × N → ℍ[ℝ]) (a b : ℝ), a + 2 ≤ b →
    S.IsSlowSolution (Icc a b) B ε → ∃ k, ∃ w : ℝ → N → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × N => w p.1 p.2) ∧
      (∀ t, w t ∈ gaugeGroup J q) ∧ ∀ t ∈ Icc (a + 1) (b - 1),
        IsQuietSlice hf B w (x k) t (K * Real.exp (-δ * min (t - a) (b - t)))
  /-- Solutions after one time. -/
  exists_near_Ici : ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, ∀ (B : Fin 4 → ℝ × N → ℍ[ℝ]) (a : ℝ),
    S.IsSlowSolution (Ici a) B ε → ∃ k, ∃ w : ℝ → N → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × N => w p.1 p.2) ∧
      (∀ t, w t ∈ gaugeGroup J q) ∧ ∀ t ≥ a + 1,
        IsQuietSlice hf B w (x k) t (K * Real.exp (-δ * (t - a)))
  /-- Solutions before one time. -/
  exists_near_Iic : ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, ∀ (B : Fin 4 → ℝ × N → ℍ[ℝ]) (b : ℝ),
    S.IsSlowSolution (Iic b) B ε → ∃ k, ∃ w : ℝ → N → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × N => w p.1 p.2) ∧
      (∀ t, w t ∈ gaugeGroup J q) ∧ ∀ t ≤ b - 1,
        IsQuietSlice hf B w (x k) t (K * Real.exp (-δ * (b - t)))

/-- **Solutions with little energy between two times.** -/
theorem SliceTerm.isSlowSolution_Icc [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
    {S : SliceTerm hf q} {O : Set ℝ} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {a b ε : ℝ} (hO : IsOpen O)
    (habO : Icc a b ⊆ O) (hB : IsConnectionOver J q O B)
    (h0 : ∀ t ∈ Icc a b, ∀ i y, selfDualCurvature (isLocalFrameOn_cylinderFrame hf) B i (t, y) +
      S.toFun (timeSlice B t) i y = 0)
    (hε : ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ
      (t, y)‖ ^ 2 ∂frameVolume f ≤ ε) : S.IsSlowSolution (Icc a b) B ε where
  exists_isConnectionOver := ⟨O, hO, habO, hB⟩
  eq_zero t i y ht := h0 t ht i y
  integral_le c d hcd hcdab := by
    have := isLocallyFiniteMeasure_frameVolume hf
    obtain ⟨hac, -⟩ := hcdab (left_mem_Icc.2 hcd)
    obtain ⟨-, hdb⟩ := hcdab (right_mem_Icc.2 hcd)
    refine (intervalIntegral.integral_mono_interval hac hcd hdb (.of_forall fun t =>
      integral_nonneg fun y => Finset.sum_nonneg fun _ _ => by positivity) ?_).trans hε
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hac.trans (hcd.trans hdb))).2
      (integrable_restrict_prod hf (F := fun p => ∑ i : Fin 3,
        ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ p‖ ^ 2) fun p hp =>
          tendsto_finsetSum _ fun i _ => Filter.Tendsto.pow
            (hB.continuousAt_curvature hf hO (habO hp) 0 i.succ).norm 2).integral_prod_left

end FurtherProofs.PropertyP
