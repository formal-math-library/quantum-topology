/-
The charges of the connections with given limits at cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndFunctions

/-!
# Charges and classes of limits

The charges of two connections on a four-manifold with cylindrical ends differ by an integer if
their limits are gauge equivalent on each end.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_gaugeTransform_eq`: a gauge transformation far
  out between connections with the same limits.
* `FurtherProofs.InstantonKnot.exists_int_charge_eq_of_mem_withLimits`: the charges.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ}

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B : M → FormSpace}

namespace QuaternionBundle.End

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] (e : F.End J)
  {a : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {g : e.toEnd.Slice → ℍ[ℝ]} {v : M → ℍ[ℝ]}
  {p : ℝ × e.toEnd.Slice}

/-- A gauge transformation of the slice as one of the end. -/
theorem isSmoothAt_of_eventuallyEq (hp : p ∈ e.toEnd.map.source) (hg : e.bundle.IsSmooth g)
    (hv : v ∘ e.toEnd.map =ᶠ[𝓝 p] fun q => g q.2) : F.IsSmoothAt v (e.toEnd.map p) := by
  have h1 : e.bundle.toMetricBundle.cylinder.IsSmooth fun q : ℝ × e.toEnd.Slice => g q.2 :=
    fun k => (hg k).comp contMDiff_snd.contMDiffOn fun _ hq => hq
  exact (e.isIdentification.contMDiffAt_read_comp_iff hp (T.mem_source_index _)
    (e.toEnd.frame.cylinder.mem_source_index p)).1 ((h1.isSmoothAt p).congr_of_eventuallyEq hv)

/-- The transform of a connection which does not depend on the time. -/
theorem gaugeTransform_map_eq (hp : p ∈ e.toEnd.map.source) (hg : e.bundle.IsSmooth g)
    (hv : v ∘ e.toEnd.map =ᶠ[𝓝 p] fun q => g q.2) (hA : A (e.toEnd.map p) = liftForm (a p.2)) :
    F.gaugeTransform v A (e.toEnd.map p) = liftForm (e.bundle.gaugeTransform g a p.2) := by
  have h1 : e.bundle.toMetricBundle.cylinder.IsSmooth fun q : ℝ × e.toEnd.Slice => g q.2 :=
    fun k => (hg k).comp contMDiff_snd.contMDiffOn fun _ hq => hq
  have h2 := fun i => (e.isIdentification.deriv_comp hp
    (e.isSmoothAt_of_eventuallyEq hp hg hv).isDiffAt i).symm.trans
      (MetricBundle.deriv_congr_of_eventuallyEq hv i)
  have h3 : v (e.toEnd.map p) = g p.2 := hv.self_of_nhds
  ext i : 1
  rw [gaugeTransform_apply, hA, h2, h3]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [MetricBundle.cylinder_deriv_zero (h1.isSmoothAt p).isDiffAt]
    simp [liftForm]
  · rw [MetricBundle.cylinder_deriv_succ (h1.isSmoothAt p).isDiffAt]
    exact (e.bundle.gaugeTransform_apply g a p.2 i).symm

end QuaternionBundle.End

/-- **A gauge transformation far out** between connections which are constant there and have the
same limits. -/
theorem IsEndSystem.exists_gaugeTransform_eq [FiniteDimensional ℝ E] [T2Space M]
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {Φ : κ → F.End J}
    {x : ∀ k, (Φ k).term.CriticalClass} (h : IsEndSystem τ fun k => (Φ k).toEnd) {R R' : ℝ}
    (hA : ∀ k, (Φ k).IsConstantAfter A (x k) R) (hB : ∀ k, (Φ k).IsConstantAfter B (x k) R') :
    ∃ (w : M → ℍ[ℝ]) (K : Set M), F.IsSmooth w ∧ IsCompact K ∧
      ∀ y ∉ K, ‖w y‖ = 1 ∧ F.gaugeTransform w A y = B y := by
  choose a ha hAa using hA
  choose b hb hBb using hB
  choose g hg hgab using fun k => (Quotient.exact ((ha k).trans (hb k).symm) :
    (Φ k).bundle.IsGaugeEquivalent (a k).1 (b k).1)
  obtain ⟨v, hv⟩ := h.exists_map_eq_apply fun k p => g k p.2
  set L : Set M := {x | τ x ≤ max 0 (max R R')}
  have key : ∀ y ∉ L, F.IsSmoothAt v y ∧ ‖v y‖ = 1 ∧ F.gaugeTransform v A y = B y :=
      fun y hy => by
    have hy' := max_lt_iff.1 (not_le.1 (show ¬τ y ≤ max 0 (max R R') from hy))
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy'.1
    rw [h.apply_map k p hp] at hy'
    have hvp : v ∘ (Φ k).toEnd.map =ᶠ[𝓝 p] fun q => g k q.2 := by
      filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hv k q hq
    refine ⟨(Φ k).isSmoothAt_of_eventuallyEq hp (hg k).1 hvp, (congrArg _ (hv k p hp)).trans
      ((hg k).2 p.2), ?_⟩
    rw [(Φ k).gaugeTransform_map_eq hp (hg k).1 hvp (hAa k p.1 p.2 (max_lt_iff.1 hy'.2).1), hgab]
    exact (hBb k p.1 p.2 (max_lt_iff.1 hy'.2).2).symm
  obtain ⟨w, K, hw, hK, hLK, hwv⟩ :=
    exists_isSmooth_eq h.isExhaustion (h.isCompact_le _) fun y hy => (key y hy).1
  refine ⟨w, K, hw, hK, fun y hy => ?_⟩
  obtain ⟨-, h1, h2⟩ := key y fun h => hy (hLK h)
  refine ⟨by rw [hwv y hy, h1], ?_⟩
  rw [← h2]
  refine gaugeTransform_congr ?_
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz using hwv z hz

/-- **The charges of connections with the same limits differ by integers.** -/
theorem exists_int_charge_eq_of_mem_withLimits [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [T2Space M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (hE : finrank ℝ E = 4) {Φ : κ → F.End J} {x : ∀ k, (Φ k).term.CriticalClass}
    (h : IsEndSystem τ fun k => (Φ k).toEnd) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hAx : A ∈ withLimits Φ x) (hBx : B ∈ withLimits Φ x) (hEA : F.HasBoundedEnergy τ A)
    (hEB : F.HasBoundedEnergy τ B) (hiA : Integrable (F.chargeDensity A) T.volume)
    (hiB : Integrable (F.chargeDensity B) T.volume) : ∃ k : ℤ, F.charge B = F.charge A + k := by
  obtain ⟨A₀, R, -, ⟨u, hu, huA⟩, hAc⟩ := hAx
  obtain ⟨B₀, R', -, ⟨u', hu', huB⟩, hBc⟩ := hBx
  obtain ⟨w, K, hw, hK, hwK⟩ := h.exists_gaugeTransform_eq hAc hBc
  have hm : ∀ p, MemLp (fun y => F.gaugeTransform u A y - A₀ y) p T.volume →
      MemLp (fun y => F.gaugeTransform u' B y - B₀ y) p T.volume →
        MemLp (fun y => F.gaugeTransform u' B y - F.gaugeTransform w (F.gaugeTransform u A) y) p
          (T.volume.restrict Kᶜ) := fun p hpA hpB => by
    have hKm := hK.measurableSet.compl
    refine ((hpB.restrict _).sub (memLp_gaugeTransform_sub (hpA.restrict _) hw
      ((ae_restrict_mem hKm).mono fun y hy => (hwK y hy).1))).ae_eq
        ((ae_restrict_mem hKm).mono fun y hy => ?_)
    simp only [Pi.sub_apply, (hwK y hy).2]
    abel
  have hd : ∀ {A u}, F.IsConnection A → u ∈ F.gaugeGroup →
      F.chargeDensity (F.gaugeTransform u A) = F.chargeDensity A := fun hA hu => funext fun y =>
    chargeDensity_gaugeTransform (hA.1.isDiffAt y) (hu.1.isSmoothAt y)
      (ne_zero_of_mem_gaugeGroup hu y)
  rw [← charge_gaugeTransform hA hu, ← charge_gaugeTransform hB hu']
  exact exists_int_charge_eq hE h.isExhaustion (hA.gaugeTransform hu) (hB.gaugeTransform hu') hw hK
    (fun y hy => (hwK y hy).1) (hm 2 huA.memLp_two huB.memLp_two)
    (hm 4 huA.memLp_four huB.memLp_four) (hEA.gaugeTransform hA hu) (hEB.gaugeTransform hB hu')
    ((hd hA hu).symm ▸ hiA) ((hd hB hu').symm ▸ hiB)

end FurtherProofs.InstantonKnot
