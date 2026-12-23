/-
The energy of connections on a four-orbifold near given times of its ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.EndEnergy

/-!
# The energy near given times

On a four-orbifold with cylindrical ends let connections have less and less energy in the slices of
all ends near given times.  Then they have less and less energy near these times.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.tendsto_lintegral_near`: the energy tends to zero.
-/

open scoped Topology
open Set Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε)

/-- **The energy near given times** is that of the slices on the ends. -/
theorem tendsto_lintegral_near {ι : Type*} {l : Filter ι} {A : ι → M → FormSpace}
    (hA : ∀ n, F.IsConnection (A n)) {t : ι → ℝ} (ht : Tendsto t l atTop)
    {D : ∀ k, ι → ℝ × (N k).Slice → FormSpace}
    (hD : ∀ k n, (N k).bundle.cylinder.IsConnection (D k n))
    (hDA : ∀ k n (p : ℝ × (N k).Slice), 1 < ε k * p.1 → D k n =ᶠ[𝓝 p] A n ∘ (W.endAt k).map)
    (h : ∀ k r, 0 ≤ r → Tendsto (fun n => ∫ s in (ε k * t n - r)..(ε k * t n + r),
      (N k).bundle.sliceEnergy (D k n) s) l (𝓝 0)) (r : ℝ) :
    Tendsto (fun n => ∫⁻ x in {x | |W.time x - t n| ≤ r}, F.endDensity W.time (A n) x ∂T.volume) l
      (𝓝 0) := by
  have := Fintype.ofFinite κ
  set r' := max r 0 + 1
  have hr : r < r' := (le_max_left r 0).trans_lt (lt_add_one _)
  have hr0 : 0 ≤ r' := (le_max_right r 0).trans (lt_add_one _).le
  have h1 : Tendsto (fun n => ∑ k, ENNReal.ofReal (∫ s in (ε k * t n - r')..(ε k * t n + r'),
      (N k).bundle.sliceEnergy (D k n) s)) l (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun k _ => ENNReal.tendsto_ofReal (h k r' hr0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [ht.eventually_ge_atTop (r' + 1)] with n hn
  have h2 (k : κ) : ∫⁻ x in {x | t n - r' < W.time x ∧ W.time x ≤ t n + r'} ∩
      (W.endAt k).map.target, F.endDensity W.time (A n) x ∂T.volume =
        ENNReal.ofReal (∫ s in (ε k * t n - r')..(ε k * t n + r'),
          (N k).bundle.sliceEnergy (D k n) s) := by
    rw [← W.ofReal_abs_integral_sliceEnergy (hA n) (hD k n) (by linarith) (by linarith)
      fun p hp => hDA k n p (by linarith)]
    have h3 : 0 ≤ ∫ s in (ε k * t n - r')..(ε k * t n + r'), (N k).bundle.sliceEnergy (D k n) s :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sliceEnergy_nonneg _ _
    rw [← abs_of_nonneg h3]
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> rw [h]
    · simp only [one_mul]
    · rw [intervalIntegral.integral_symm, abs_neg]
      ring_nf
  simp only [← h2]
  refine (lintegral_mono_set fun x (hx : |W.time x - t n| ≤ r) => ?_).trans
    ((lintegral_iUnion_le _ _).trans_eq (tsum_fintype _))
  obtain ⟨h3, h4⟩ := abs_le.1 hx
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (x := x) (by linarith)
  exact mem_iUnion.2 ⟨k, ⟨by linarith, by linarith⟩, (W.endAt k).map.map_source hp⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
