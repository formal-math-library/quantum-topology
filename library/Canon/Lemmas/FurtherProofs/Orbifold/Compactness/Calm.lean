/-
Points at which the energy of connections on an orbifold does not concentrate.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Points without concentration

In a sequence of connections over an orbifold each connection may live on another bundle.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsCalmAt F l A x`: near `x` the connections `A n` have
  little energy.
* `FurtherProofs.Orbifold.QuaternionBundle.AreCalmAt F' l A x`: the same for a sequence of
  bundles.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.AreCalmAt.of_energyDensity_eq`: connections with the
  same energy near `x`.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_lintegral_le_of_isCalmAt`: the energy on compact
  sets.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {ι : Type*} {T' T'' : ι → MetricFrame I M 4}

/-- The energy of the connections `A n` does not concentrate at `x`. -/
def IsCalmAt (F : QuaternionBundle T) (l : Filter ι) (A : ι → M → FormSpace) (x : M) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
    ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ

/-- The energy of the connections `A n` on the bundles `F' n` does not concentrate at `x`. -/
def AreCalmAt (F' : ∀ n, QuaternionBundle (T' n)) (l : Filter ι) (A : ι → M → FormSpace)
    (x : M) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
    ∫⁻ y in V, ENNReal.ofReal ((F' n).energyDensity (A n) y) ∂(T' n).volume ≤ ENNReal.ofReal δ

variable {F : QuaternionBundle T} {F' : ∀ n, QuaternionBundle (T' n)}
  {F'' : ∀ n, QuaternionBundle (T'' n)} {l : Filter ι} {A A' : ι → M → FormSpace} {x : M}
  {U : Set M}

/-- **Connections with the same energy near `x`** concentrate there both or not at all. -/
theorem AreCalmAt.of_energyDensity_eq (h : AreCalmAt F' l A x)
    (hT : ∀ n, (T'' n).volume = (T' n).volume) (hU : U ∈ 𝓝 x)
    (hA : ∀ᶠ n in l, ∀ y ∈ U, (F'' n).energyDensity (A' n) y = (F' n).energyDensity (A n) y) :
    AreCalmAt F'' l A' x := fun δ hδ => by
  obtain ⟨V, hV, hn⟩ := h δ hδ
  refine ⟨interior (U ∩ V), interior_mem_nhds.2 (inter_mem hU hV), ?_⟩
  filter_upwards [hn, hA] with n h1 h2
  rw [hT, setLIntegral_congr_fun isOpen_interior.measurableSet
    fun y hy => congrArg ENNReal.ofReal (h2 y (interior_subset hy).1)]
  exact (lintegral_mono_set (interior_subset.trans inter_subset_right)).trans h1

/-- The same for two bundles. -/
theorem IsCalmAt.of_energyDensity_eq {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
    (h : F.IsCalmAt l A x) (hT : T'.volume = T.volume) (hU : U ∈ 𝓝 x)
    (hA : ∀ᶠ n in l, ∀ y ∈ U, F'.energyDensity (A' n) y = F.energyDensity (A n) y) :
    F'.IsCalmAt l A' x :=
  AreCalmAt.of_energyDensity_eq (F' := fun _ => F) (F'' := fun _ => F') h (fun _ => hT) hU hA

/-- The same for a sequence of bundles and one bundle. -/
theorem areCalmAt_iff (hT : ∀ n, (T' n).volume = T.volume) (hU : U ∈ 𝓝 x)
    (hA : ∀ᶠ n in l, ∀ y ∈ U, (F' n).energyDensity (A n) y = F.energyDensity (A' n) y) :
    AreCalmAt F' l A x ↔ F.IsCalmAt l A' x :=
  ⟨fun h => AreCalmAt.of_energyDensity_eq (F'' := fun _ => F) h (fun n => (hT n).symm) hU
    (hA.mono fun _ hn y hy => (hn y hy).symm),
    fun h => AreCalmAt.of_energyDensity_eq (F' := fun _ => F) h hT hU hA⟩

/-- **Energy which concentrates at `x` only**, for connections with the same energy near `x` off
smaller and smaller holes. -/
theorem exists_lintegral_sdiff_le_of_eq (hT : ∀ n, (T' n).volume = T.volume)
    (h : ∀ δ : ℝ, 0 < δ → ∃ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ V', ENNReal.ofReal ((F' n).energyDensity (A n) y) ∂(T' n).volume ≤
        ENNReal.ofReal δ) (hU : U ∈ 𝓝 x) (hA : ∀ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ U \ V,
      (F' n).energyDensity (A n) y = F.energyDensity (A' n) y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ V', ENNReal.ofReal (F.energyDensity (A' n) y) ∂T.volume ≤ ENNReal.ofReal δ := by
  obtain ⟨V, hV, h1⟩ := h δ hδ
  refine ⟨interior (U ∩ V), interior_mem_nhds.2 (inter_mem hU hV), fun V' hV' => ?_⟩
  filter_upwards [h1 _ (interior_mem_nhds.2 hV'), hA _ (interior_mem_nhds.2 hV')] with n h2 h3
  rw [hT] at h2
  refine (lintegral_mono_set (sdiff_subset_sdiff_right interior_subset)).trans
    ((setLIntegral_congr_fun (isOpen_interior.measurableSet.diff isOpen_interior.measurableSet)
      fun y hy => congrArg ENNReal.ofReal (h3 y ⟨(interior_subset hy.1).1, hy.2⟩).symm).trans_le
        ((lintegral_mono_set (t := V \ interior V') fun y hy =>
          ⟨(interior_subset hy.1).2, hy.2⟩).trans h2))

/-- **Connections which agree near `x`** concentrate there both or not at all. -/
theorem IsCalmAt.congr (h : F.IsCalmAt l A x) (hU : U ∈ 𝓝 x)
    (hA : ∀ᶠ n in l, EqOn (A' n) (A n) U) : F.IsCalmAt l A' x := by
  refine h.of_energyDensity_eq rfl (interior_mem_nhds.2 hU) (hA.mono fun n hn y hy => ?_)
  have h1 : A' n =ᶠ[𝓝 y] A n := mem_of_superset (isOpen_interior.mem_nhds hy)
    fun z hz => hn (interior_subset hz)
  simp only [energyDensity, curvature_congr h1]

/-- **Energy which does not concentrate** is bounded on compact sets. -/
theorem exists_lintegral_le_of_isCalmAt {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∈ K, F.IsCalmAt l A x) : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ y in K, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ C := by
  refine hK.induction_on (p := fun S => ∃ C : ℝ≥0, ∀ᶠ n in l,
    ∫⁻ y in S, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ C) ⟨0, by simp⟩
    (fun S S' hS ⟨C, hC⟩ => ⟨C, hC.mono fun n hn => (lintegral_mono_set hS).trans hn⟩)
    (fun S S' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C + C', (hC.and hC').mono fun n hn =>
      (lintegral_union_le _ _ _).trans (add_le_add hn.1 hn.2)⟩) fun x hx => ?_
  obtain ⟨V, hV, hn⟩ := h x hx 1 one_pos
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, 1, by simpa using hn⟩

end FurtherProofs.Orbifold.QuaternionBundle
