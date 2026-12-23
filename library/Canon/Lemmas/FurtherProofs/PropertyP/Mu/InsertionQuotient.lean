/-
Difference quotients of the conditions of insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PointChart
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TransportQuotient

/-!
# Difference quotients of conditions

If connections and points tend to a connection and to points, and their differences, times numbers
`t n`, tend to a form and to tangent vectors, then the differences of the values of the conditions
of insertions, times `t n`, tend to the derivative of the conditions.

## Main result

* `FurtherProofs.PropertyP.Insertions.tendsto_smul_value_sub`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ Φ} {A l : Fin 4 → M → ℍ[ℝ]} {x : ι → M} {O : Set M}
  {D : Type*} {𝓕 : Filter D} {w w' : D → Fin 4 → M → ℍ[ℝ]} {v v' : D → ι → ℍ[ℝ]} {ξ : ι → ℍ[ℝ]}
  {t : D → ℝ}

/-- **Difference quotients of the conditions** tend to their derivative. -/
theorem Insertions.tendsto_smul_value_sub (he : IsLocalFrameOn I E ∞ e univ)
    (hC : ∀ i, IsTransportWeight (C.path i) (C.weight i))
    (hΦ : ∀ i, ContMDiffAt I 𝓘(ℝ, Φ) 1 (C.place i) (x i))
    (hO : ∀ i k, ∀ x ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, x) ∈ O) (hOo : IsOpen O)
    (hA : IsConnection I q A) (hl : ∀ i, ContinuousOn (l i) O) (hl0 : ∀ i, ∀ x ∈ O, (l i x).re = 0)
    (hw : IsSmallFamily 𝓕 e O w) (hw' : IsSmallFamily 𝓕 e O w')
    (hwl : IsVanishingFamily 𝓕 O fun n i x => t n • (w n i x - w' n i x) - l i x)
    (hv : Tendsto v 𝓕 (𝓝 0)) (hv' : Tendsto v' 𝓕 (𝓝 0))
    (hξ : Tendsto (fun n => t n • (v n - v' n)) 𝓕 (𝓝 ξ)) :
    Tendsto (fun n => t n • (C.value q (A + w n) (fun i => frameShift e (x i) (v n i)) -
      C.value q (A + w' n) fun i => frameShift e (x i) (v' n i))) 𝓕
        (𝓝 (C.derivForm q A l x + C.derivPoints q A x ξ)) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have hvi : Tendsto (fun n => v n i) 𝓕 (𝓝 0) := (tendsto_pi_nhds.1 hv) i
  have hvi' : Tendsto (fun n => v' n i) 𝓕 (𝓝 0) := (tendsto_pi_nhds.1 hv') i
  have hξi : Tendsto (fun n => t n • (v n i - v' n i)) 𝓕 (𝓝 (ξ i)) := (tendsto_pi_nhds.1 hξ) i
  obtain ⟨ρ, hρ, hψ⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_contMDiffAt_frameShift (e := e) (x := x i))
  obtain ⟨D, hD, hlim⟩ := (hC i).tendsto_smul_transportSum_sub (q := q) he hρ
    (fun v hv => (hψ v hv).contMDiffWithinAt) (hO i) hOo (fun j => (hA j).1.contMDiffOn)
    (fun j y _ => (hA j).2.1 y) hl hl0 hw hw' hwl hvi hvi' hξi
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (transportSum q (C.path i) (C.weight i) A) (x i) := by
    have h2 := (hC i).contMDiffAt_transportSum (q := q) (Z := ℝ) (A := fun _ => A) (z := 0)
      (x := x i) 1 (Eventually.of_forall fun _ j => (hA j).1.continuous)
      (Eventually.of_forall fun _ j => (hA j).2.1) fun k _ s _ j =>
        ((hA j).1.of_le (by simp)).contMDiffAt.comp (0, (C.path i k).point (s, x i)) contMDiffAt_snd
    exact (h2.comp (x i) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have h2 : D = frameDifferential e (transportSum q (C.path i) (C.weight i) A) (x i) :=
    hD.unique (hasFDerivAt_comp_frameShift h1)
  have h3 : ContDiffAt ℝ 1 (fun v => C.place i (frameShift e (x i) v)) 0 := by
    have h4 := (hψ 0 (Metric.mem_ball_self hρ)).of_le (m := 1) (by simp)
    exact (ContMDiffAt.comp (0 : ℍ[ℝ]) (by simpa using hΦ i) h4).contDiffAt
  have h4 := (h3.hasStrictFDerivAt one_ne_zero).tendsto_smul_sub hvi hvi' hξi
  rw [(hasFDerivAt_comp_frameShift ((hΦ i).mdifferentiableAt one_ne_zero)).fderiv] at h4
  have h5 : (C.derivForm q A l x + C.derivPoints q A x ξ) i =
      (transportSumDeriv q (C.path i) (C.weight i) A l (x i) + D (ξ i),
        frameDifferential e (C.place i) (x i) (ξ i)) := by
    rw [h2]
    exact Prod.ext rfl (zero_add _)
  rw [frameShift_zero] at hlim
  rw [h5]
  exact hlim.prodMk_nhds h4

end FurtherProofs.PropertyP
