/-
Limits of the derivatives of the conditions of insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FrameCoordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionQuotient
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TransportLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.BorderLimit

/-!
# Limits of the derivatives of conditions

If connections, forms and points converge, then the derivatives of the conditions of insertions
converge to those of the limits.

## Main results

* `FurtherProofs.PropertyP.Insertions.tendsto_derivForm`: the derivatives in the connection.
* `FurtherProofs.PropertyP.Insertions.tendsto_derivPoints`: the derivatives in the points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ]
  {C : Insertions e G ι κ Φ} {x : ι → M} {O : Set M} {D : Type*} {𝓕 : Filter D} {y : D → ι → M}

namespace Insertions

/-- **Limits of the derivatives in the connection.** -/
theorem tendsto_derivForm (hC : ∀ i, IsTransportWeight (C.path i) (C.weight i)) (hO : IsOpen O)
    (hx : ∀ i k, x i ∈ tsupport (C.weight i k) → ∀ s ∈ Icc (0 : ℝ) 1,
      (C.path i k).point (s, x i) ∈ O)
    {A a : D → Fin 4 → M → ℍ[ℝ]} {A₀ a₀ : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ᶠ n in 𝓕, ∀ j, Continuous (A n j) ∧ ∀ z, (A n j z).re = 0)
    (hA₀ : ∀ j, Continuous (A₀ j) ∧ ∀ z, (A₀ j z).re = 0)
    (hlim : IsVanishingFamily 𝓕 O fun n => A n - A₀)
    (ha : ∀ᶠ n in 𝓕, ∀ j, ContinuousOn (a n j) O ∧ ∀ z ∈ O, (a n j z).re = 0)
    (ha₀ : ∀ j, ContinuousOn (a₀ j) O ∧ ∀ z ∈ O, (a₀ j z).re = 0)
    (hlim' : IsVanishingFamily 𝓕 O fun n => a n - a₀) (hy : Tendsto y 𝓕 (𝓝 x)) :
    Tendsto (fun n => C.derivForm q (A n) (a n) (y n)) 𝓕 (𝓝 (C.derivForm q A₀ a₀ x)) :=
  tendsto_pi_nhds.2 fun i => ((hC i).tendsto_transportSumDeriv hO (hx i) hA hA₀ hlim ha ha₀ hlim'
    (tendsto_pi_nhds.1 hy i)).prodMk_nhds tendsto_const_nhds

variable [Fintype ι] [NormedSpace ℝ Φ] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **Limits of the derivatives in the points.** -/
theorem tendsto_derivPoints (he : IsLocalFrameOn I E ∞ e univ)
    (hC : ∀ i, IsTransportWeight (C.path i) (C.weight i))
    (hΦ : ∀ i, ContMDiff I 𝓘(ℝ, Φ) 1 (C.place i))
    (hO : ∀ i k, ∀ x ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, x) ∈ O) (hOo : IsOpen O)
    {A : Fin 4 → M → ℍ[ℝ]} {w : D → Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hA' : ∀ᶠ n in 𝓕, IsConnection I q (A + w n)) (hw : IsSmallFamily 𝓕 e O w)
    (hy : Tendsto y 𝓕 (𝓝 x)) :
    Tendsto (fun n => C.derivPoints q (A + w n) (y n)) 𝓕 (𝓝 (C.derivPoints q A x)) := by
  refine tendsto_of_forall_apply fun ξ => ?_
  have hyi := tendsto_pi_nhds.1 hy
  have hcoord : ∀ i, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameCoordinates e (x i)) (x i) := fun i =>
    (contMDiffOn_frameCoordinates (x i)).contMDiffAt
      ((chartAt H (x i)).open_source.mem_nhds (mem_chart_source H (x i)))
  set v : D → ι → ℍ[ℝ] := fun n i => frameCoordinates e (x i) (y n i) with hv
  set η : D → ι → ℍ[ℝ] := fun n i => frameDifferential e (frameCoordinates e (x i)) (y n i) (ξ i)
  have h1 : Tendsto (fun p : D × ℝ => p.1) (𝓕 ×ˢ 𝓝[≠] 0) 𝓕 := tendsto_fst
  have h2 : Tendsto (fun p : D × ℝ => p.2) (𝓕 ×ˢ 𝓝[≠] 0) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hw' : IsSmallFamily (𝓕 ×ˢ 𝓝[≠] (0 : ℝ)) e O fun p => w p.1 :=
    ⟨h1.eventually hw.contMDiffOn, h1.eventually hw.re_eq_zero,
      fun hK hKO ε hε => h1.eventually (hw.norm_le hK hKO ε hε)⟩
  have hv0 : Tendsto (fun p : D × ℝ => v p.1) (𝓕 ×ˢ 𝓝[≠] 0) (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => by
      have h3 := ((hcoord i).continuousAt.tendsto.comp (hyi i)).comp h1
      rwa [frameCoordinates_self] at h3
  have hη : Tendsto (fun p : D × ℝ => η p.1) (𝓕 ×ˢ 𝓝[≠] 0) (𝓝 ξ) := tendsto_pi_nhds.2 fun i => by
    have h3 : Continuous fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L (ξ i) := by fun_prop
    exact (h3.tendsto _).comp
      (((tendsto_frameDifferential_frameCoordinates he (x i)).comp (hyi i)).comp h1)
  have hlim := tendsto_smul_value_sub (q := q) (x := x) (t := fun p : D × ℝ => p.2⁻¹)
    (v := fun p => v p.1 + p.2 • η p.1) (ξ := ξ) he hC (fun i => (hΦ i).contMDiffAt) hO hOo hA
    (fun _ => continuousOn_const (c := (0 : ℍ[ℝ]))) (fun _ _ _ => rfl) hw' hw'
    (fun K hK hKO ε hε => .of_forall fun p i x hx => by simpa using hε.le)
    (by simpa using hv0.add (h2.smul hη)) hv0 (hη.congr' (by
      filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hp, one_smul]))
  have hl0 : C.derivForm q A (fun _ _ => 0) x = 0 := funext fun i => Prod.ext
    (Finset.sum_eq_zero fun k _ => by
      simp [PathSystem.holonomyDeriv, transportDeriv, dressed, PathSystem.along]) rfl
  rw [hl0, zero_add] at hlim
  -- the limits for a fixed connection and fixed points
  have hfix : ∀ᶠ n in 𝓕, Tendsto (fun s : ℝ => s⁻¹ •
      (C.value q (A + w n) (fun i => frameShift e (x i) ((v n + s • η n) i)) -
        C.value q (A + w n) fun i => frameShift e (x i) (v n i))) (𝓝[≠] 0)
          (𝓝 (C.derivPoints q (A + w n) (y n) ξ)) := by
    filter_upwards [hA', eventually_all.2 fun i =>
      (hyi i).eventually (eventually_hasDerivAt_frameShift he (x i)), eventually_all.2 fun i =>
        (hyi i).eventually (eventually_hasDerivAt_frameShift he (x i))] with n h3 h4 h5
    refine tendsto_pi_nhds.2 fun i => ?_
    have h6 := hasDerivAt_iff_tendsto_slope_zero.1 (h4 i ℍ[ℝ] _ (ξ i)
      (((hC i).contMDiff_transportSum (q := q) h3).mdifferentiable (by simp) (y n i)))
    have h7 := hasDerivAt_iff_tendsto_slope_zero.1 (h5 i Φ _ (ξ i)
      ((hΦ i).mdifferentiable one_ne_zero (y n i)))
    simp only [zero_add, zero_smul, add_zero] at h6 h7
    exact h6.prodMk_nhds h7
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hfix, (Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε)).curry] with n h3 h4
  exact (le_of_tendsto (h3.dist tendsto_const_nhds) (h4.mono fun s hs => hs.le)).trans_lt
    (half_lt_self hε)

end Insertions

end FurtherProofs.PropertyP
