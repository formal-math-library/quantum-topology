/-
Connections over an orbifold lose charge where their energy concentrates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.OpenLoss
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Calm

/-!
# The charge of bubbles

Connections over an orbifold have some charge near finitely many points.  Off smaller and smaller
holes at these points they are transforms of connections whose energy does not concentrate.  Then
they have more charge than those, by at least a quarter of `ν`, where the orders of the local groups
divide `8 / ν`.

## Main result

* `FurtherProofs.Orbifold.HasIndexStep.exists_forall_le_charge_sub`
-/

open scoped Quaternion Topology
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {ι : Type*} {l : Filter ι}
  {A : ι → M → FormSpace} {S : Set M}

/-- **Energy which does not concentrate** at finitely many points is small near them. -/
private theorem exists_nhdsSet_lintegral_le (hS : S.Finite) (h : ∀ x ∈ S, F.IsCalmAt l A x) {δ : ℝ}
    (hδ : 0 < δ) : ∃ V ∈ 𝓝ˢ S, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ := by
  induction S, hS using Set.Finite.induction_on generalizing δ with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨V₁, hV₁, h1⟩ := h x (mem_insert x S) (δ / 2) (half_pos hδ)
    obtain ⟨V₂, hV₂, h2⟩ := ih (fun y hy => h y (mem_insert_of_mem x hy)) (half_pos hδ)
    refine ⟨V₁ ∪ V₂, by rw [nhdsSet_insert]; exact union_mem_sup hV₁ hV₂, ?_⟩
    filter_upwards [h1, h2] with n h3 h4
    refine (lintegral_union_le _ _ _).trans ((add_le_add h3 h4).trans_eq ?_)
    rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

/-- **The charge which is lost** near finitely many points is at least a quarter of `ν`. -/
theorem HasIndexStep.exists_forall_le_charge_sub [I.Boundaryless] [T2Space M] {ν : ℕ}
    (hM : HasIndexStep ν I M) (hS : S.Finite) (hA : ∀ n, F.IsConnection (A n)) {c : ℝ} (hc : 0 < c)
    {V₀ : Set M} (hV₀ : V₀ ∈ 𝓝ˢ S) (hcV : ∀ V ∈ 𝓝ˢ S, V ⊆ V₀ → MeasurableSet V →
      ∀ᶠ n in l, c ≤ ∫ x in V, F.chargeDensity (A n) x ∂T.volume) :
    ∃ O, IsOpen O ∧ S ⊆ O ∧ ∀ {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} {D : Set M}
      {A' A'' : ι → M → FormSpace} {v : ι → M → ℍ[ℝ]}, T'.volume = T.volume →
      (∀ n, F'.IsConnection (A' n)) → (∀ x, F'.IsCalmAt l A' x) → IsCompact D → D ∈ 𝓝ˢ S → D ⊆ O →
      (∀ n, F.IsConnection (A'' n)) →
      (∀ᶠ n in l, ∀ x ∈ D, F'.chargeDensity (A' n) x = F.chargeDensity (A'' n) x) →
      (∀ V ∈ 𝓝ˢ S, ∀ᶠ n in l, ∀ x ∈ D \ V, (F.IsSmoothAt (v n) x ∧ ‖v n x‖ = 1) ∧
        A'' n x = F.gaugeTransform (v n) (A n) x) →
      ∀ᶠ n in l, Real.pi ^ 2 / 4 * ν ≤
        ∫ x in interior D, (F.chargeDensity (A n) x - F'.chargeDensity (A' n) x) ∂T.volume := by
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  obtain ⟨N, hN, hcp⟩ := hM.exists_nhdsSet_charge_of_pair F hS
  refine ⟨interior (N ∩ V₀), isOpen_interior,
    subset_interior_iff_mem_nhdsSet.2 (Filter.inter_mem hN hV₀),
    fun {T' F' D A' A'' v} hvol hA' hcalm hD hSD hDO hA'' hin hv => ?_⟩
  obtain ⟨V₁, hV₁, hn₁⟩ := exists_nhdsSet_lintegral_le hS (fun x _ => hcalm x) (half_pos hc)
  -- a small neighbourhood `V` of the points, and a smaller compact one
  set V := interior (D ∩ V₁)
  have hV : V ∈ 𝓝ˢ S :=
    isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 (inter_mem hSD hV₁))
  obtain ⟨Z, hZ, hSZ, hZV⟩ := exists_compact_between hS.isCompact isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 (inter_mem hSD hV₁))
  rw [subset_interior_iff_mem_nhdsSet] at hSZ
  have hVD : V ⊆ interior D := interior_mono inter_subset_left
  have hDi : interior D ⊆ D := interior_subset
  filter_upwards [hin, hv Z hSZ, hn₁, hcV V hV
    (hVD.trans (hDi.trans (hDO.trans (interior_subset.trans inter_subset_right))))
      isOpen_interior.measurableSet] with n h2 h3 h4 h5
  have hf := continuous_chargeDensity (hA n)
  have hf'' := continuous_chargeDensity (hA'' n)
  have hi {f : M → ℝ} (hf : Continuous f) {Y : Set M} (hY : Y ⊆ D) : IntegrableOn f Y T.volume :=
    (hf.continuousOn.integrableOn_compact hD).mono_set hY
  have h7 (x : M) (hx : x ∈ interior D \ Z) :
      F.chargeDensity (A n) x - F.chargeDensity (A'' n) x = 0 := by
    have h8 (y : M) (hy : y ∈ interior D \ Z) := h3 y ⟨hDi hy.1, hy.2⟩
    exact sub_eq_zero.2 (((HasSameCurvature.of_eventuallyEq (eventually_of_mem
      ((isOpen_interior.sdiff hZ.isClosed).mem_nhds hx) fun y hy => (h8 y hy).2)).trans
        (.gaugeTransform ((hA n).1.isDiffAt x) (h8 x hx).1.1 (h8 x hx).1.2)).chargeDensity_eq).symm
  obtain ⟨m, hm, hmi⟩ := hcp (v := v n) (hA n) (hA'' n) isOpen_interior
    (hDi.trans (hDO.trans (interior_subset.trans inter_subset_left))) hZ (hZV.trans hVD)
      fun x hx => h3 x ⟨hDi hx.1, hx.2⟩
  -- the charge which is lost is positive
  have h8 : 0 < Real.pi ^ 2 / 4 * (m : ℝ) := by
    have hVX := hVD.trans hDi
    have he := hi (continuous_energyDensity (hA' n)) hVX
    have h9 : ∫ x in V, F'.energyDensity (A' n) x ∂T.volume ≤ c / 2 := by
      refine (ENNReal.ofReal_le_ofReal_iff (half_pos hc).le).1 (le_trans ?_ h4)
      rw [ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ (F'.energyDensity_nonneg _)), hvol]
      exact lintegral_mono_set (interior_subset.trans inter_subset_right)
    have h10 := setIntegral_mono_on (hi hf'' hVX) he isOpen_interior.measurableSet fun x hx =>
      (h2 x (hDi (hVD hx))).symm.trans_le
        ((le_abs_self _).trans (F'.abs_chargeDensity_le (A' n) x))
    rw [← hmi, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_interior.measurableSet
      hVD fun x hx => h7 x ⟨hx.1, fun h => hx.2 (hZV h)⟩, integral_sub (hi hf hVX) (hi hf'' hVX)]
    linarith
  have h9 : (ν : ℤ) ≤ m := Int.le_of_dvd (Int.cast_pos.1 (pos_of_mul_pos_right h8 (by positivity)))
    hm
  rw [setIntegral_congr_fun isOpen_interior.measurableSet
        fun x hx => congrArg (F.chargeDensity (A n) x - ·) (h2 x (hDi hx)), hmi]
  gcongr
  exact_mod_cast h9

end FurtherProofs.Orbifold
