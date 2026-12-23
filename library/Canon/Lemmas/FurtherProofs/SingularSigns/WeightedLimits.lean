/-
The weighted spaces of a cobordism as spaces of limits over its orbifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevLimits
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismNorms
import Canon.Lemmas.FurtherProofs.SingularSigns.LimitFunctions

/-!
# Weighted spaces by limits

The weighted Sobolev spaces of a cobordism with data of singular instanton homology consist of
limits of smooth sections with compact support.  Multiplied with the weight they are limits in the
norms over the orbifold.

## Main result

* `FarTopology.Excision.CobordismData.exists_weightedMap`: the weighted spaces over the orbifold.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Filter MeasureTheory InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

/-- Norms in square mean by integrals. -/
private theorem tendsto_eLpNorm_iff {M κ : Type*} [MeasurableSpace M] {μ : Measure M} {l : Filter κ}
    {f : κ → M → ℝ≥0∞} : Tendsto (fun n => eLpNorm (f n) 2 μ) l (𝓝 0) ↔
      Tendsto (fun n => ∫⁻ x, f n x ^ 2 ∂μ) l (𝓝 0) := by
  have h (n : κ) : eLpNorm (f n) 2 μ ^ 2 = ∫⁻ x, f n x ^ 2 ∂μ := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f n) (p := 2) two_ne_zero
    norm_num at h1
    exact_mod_cast h1
  simp only [← h]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · simpa [Function.comp_def] using ((ENNReal.continuous_pow 2).tendsto _).comp h1
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 (ε ^ 2) (ENNReal.pow_pos hε 2)] with n hn
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hn

/-- The norm of order four. -/
private theorem normSq_four_le (hk : 4 ≤ k) (C : Set (Coord 4)) (v : Coord 4 → G) :
    normSq 0 4 C v ≤ normSq 0 k C v :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.succ_le_succ hk))

/-- A continuous function which is a limit of functions that are small in the mean. -/
private theorem eqOn_zero_of_tendsto {Ω : Set (Coord 4)} (hΩ : IsOpen Ω) {v : ℕ → Coord 4 → G}
    {u : Coord 4 → G} (hv : ∀ n, ContDiffOn ℝ ∞ (v n) Ω)
    (hu : ContinuousOn u Ω) (h : ∀ z, Tendsto (fun n => v n z) atTop (𝓝 (u z)))
    (h0 : ∀ C ⊆ Ω, IsCompact C → Tendsto (fun n => normSq 0 0 C (v n)) atTop (𝓝 0)) :
    EqOn u 0 Ω := fun z hz => by
  obtain ⟨K, hK, hzK, hKΩ⟩ := exists_compact_subset hΩ hz
  have h1 : ∫⁻ y in K, ‖u y‖ₑ ^ 2 = 0 := by
    have h2 := h0 K hKΩ hK
    simp only [SobolevLimits.normSq_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      ← ofReal_norm, norm_iteratedFDeriv_zero] at h2
    simp only [ofReal_norm] at h2
    have h3 (y : Coord 4) : liminf (fun n => ‖v n y‖ₑ ^ 2) atTop = ‖u y‖ₑ ^ 2 :=
      (((ENNReal.continuous_pow 2).tendsto _).comp (h y).enorm).liminf_eq
    refine le_zero_iff.1 ?_
    calc ∫⁻ y in K, ‖u y‖ₑ ^ 2 = ∫⁻ y in K, liminf (fun n => ‖v n y‖ₑ ^ 2) atTop := by
          simp only [h3]
      _ ≤ liminf (fun n => ∫⁻ y in K, ‖v n y‖ₑ ^ 2) atTop := lintegral_liminf_le' fun n =>
        (((hv n).continuousOn.mono hKΩ).enorm.aemeasurable hK.measurableSet).pow_const 2
      _ = 0 := h2.liminf_eq
  have h2 := (lintegral_eq_zero_iff' (((hu.mono hKΩ).enorm.aemeasurable
    hK.measurableSet).pow_const 2)).1 h1
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (U := interior K) ?_ isOpen_interior
    (hu.mono (interior_subset.trans hKΩ)) continuousOn_const hzK
  filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset h2] with y hy
  simpa using hy

/-- Linear maps which only depend on one component. -/
private theorem exists_eq_apply [FiniteDimensional ℝ G] {Z ι κ V : Type*} [AddCommGroup Z]
    [Module ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : Z →ₗ[ℝ] ι → κ → G}
    (hd : Function.Surjective d) (f : Z →ₗ[ℝ] V) {i : ι} {z : κ} (h : ∀ u, d u i z = 0 → f u = 0) :
    ∃ L : G →L[ℝ] V, ∀ u, f u = L (d u i z) := by
  obtain ⟨s, hs⟩ := (LinearMap.proj z ∘ₗ LinearMap.proj i ∘ₗ d).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun a => (hd fun _ _ => a).imp fun u hu => congrFun₂ hu i z)
  refine ⟨LinearMap.toContinuousLinearMap (f ∘ₗ s), fun u => sub_eq_zero.1 <|
    (map_sub f u (s (d u i z))).symm.trans (h _ ?_)⟩
  rw [map_sub]
  exact sub_eq_zero.2 (LinearMap.congr_fun hs (d u i z)).symm

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {P : BifoldBundle E.atlas} {κ : Type*} [Finite κ]
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {Φ : BifoldEnds E.metric P N ε ρ}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} [MeasurableSpace W] [BorelSpace W]
  [LindelofSpace W] {m : Φ.Model E.isOriented E.isConvex S δ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle m.frame V} {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {Z₁ : Submodule ℝ Z}
  {η : ℝ} {r : Z →ₗ[ℝ] Bifold E.atlas → V} {d : Z →ₗ[ℝ] E.atlas.Index → Coord 4 → G}

omit [Finite κ] [MeasurableSpace W] [BorelSpace W] in
/-- Components of sections are zero where the section is. -/
private theorem eq_zero_of_read (h : m.IsFamily F (fun u : Z₁ => r u) fun i u => d u i) {u : Z}
    (hu : u ∈ Z₁) {i : E.atlas.Index} {z : Coord 4} (hz : z ∈ E.atlas.domain i)
    (h0 : r u (E.atlas.chart i z) = 0) : d u i z = 0 := by
  obtain ⟨C, hC⟩ := (h.isReadAt hz).exists_enorm_iteratedFDeriv_le h.isSmooth 0
  have h1 : F.orderSize 0 (r u) (E.atlas.chart i z) = 0 := (congrArg enorm h0).trans enorm_zero
  have h2 : ‖iteratedFDeriv ℝ 0 (d u i) z‖ₑ = 0 := le_zero_iff.1 <|
    (hC.self_of_nhds ⟨u, hu⟩ 0 le_rfl).trans_eq ((congrArg (_ * ·) h1).trans (mul_zero _))
  rwa [enorm_eq_zero, ← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at h2

variable (hd : ∀ u ∈ Z₁, ∀ i, ContDiffOn ℝ ∞ (d u i) (E.atlas.domain i) ∧
    ∀ z ∉ E.atlas.domain i, d u i z = 0)
  (hs : ∀ t : ℝ, ∀ u ∈ Z₁, ∃ v ∈ Z₁, ∀ i z,
    d v i z = Real.exp (t * time left right (E.atlas.chart i z)) • d u i z)
  (hL : ∀ x, ∃ i z, E.atlas.chart i z = x ∧ ∃ L : G →L[ℝ] V, ∀ u, r u x = L (d u i z))

omit [Finite κ] [LindelofSpace W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W] in
include hL in
/-- Sections which are multiplied with the weight. -/
private theorem read_eq_smul {u v : Z} {t : ℝ}
    (h : ∀ i z, d v i z = Real.exp (t * time left right (E.atlas.chart i z)) • d u i z)
    (x : Bifold E.atlas) : r v x = Real.exp (t * time left right x) • r u x := by
  obtain ⟨i, z, rfl, L, hL⟩ := hL x
  rw [hL, hL, h, map_smul]

omit [Finite κ] [LindelofSpace W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W] in
include hL in
/-- Limits at every point. -/
private theorem tendsto_read {u : Z} {v : ℕ → Z}
    (h : ∀ i z, Tendsto (fun n => d (v n) i z) atTop (𝓝 (d u i z))) (x : Bifold E.atlas) :
    Tendsto (fun n => r (v n) x) atTop (𝓝 (r u x)) := by
  obtain ⟨i, z, rfl, L, hL⟩ := hL x
  simp only [hL]
  exact (L.continuous.tendsto _).comp (h i z)

variable [FiniteDimensional ℝ G] (hΦ : AreEnds Φ)
  (hF : m.IsFamily F (fun u : Z₁ => r u) fun i u => d u i) (hδ : 0 ≤ δ)
  (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))

include hΦ hF hδ hτ hd hs

/-- Sections in the weighted space are limits over the orbifold. -/
private theorem exists_sequence (hk : 4 ≤ k) {u : Z} {v : ℕ → Z} (hv : ∀ n, v n ∈ Z₁)
    (h : TendsToIn E.leftEnd E.rightEnd η k (fun n => d (v n)) (d u)) : ∃ w : ℕ → Z₁,
      (∀ n i z, d (w n) i z = Real.exp (η * time left right (E.atlas.chart i z)) • d (v n) i z) ∧
      Tendsto (fun n : ℕ × ℕ => ∫⁻ x, F.orderSize k (r (w n.1 - w n.2 : Z₁)) x ^ 2 ∂m.frame.volume)
        atTop (𝓝 0) ∧
      (Tendsto (fun n => ∫⁻ x, F.orderSize 0 (r (w n)) x ^ 2 ∂m.frame.volume) atTop (𝓝 0) →
        d u = 0) := by
  have := FiniteDimensional.complete ℝ G
  choose w hw hwv using fun n => hs η (v n) (hv n)
  refine ⟨fun n => ⟨w n, hw n⟩, hwv, ?_, fun h0 => ?_⟩
  · refine (hΦ.tendsto_normSq_iff hF hδ hτ η k
      (v := fun n : ℕ × ℕ => ⟨w n.1, hw n.1⟩ - ⟨w n.2, hw n.2⟩)
      (ψ := fun n i => d (v n.1) i - d (v n.2) i) (fun n i => ((hd _ (hv _) i).1.sub
        (hd _ (hv _) i).1)) fun n i z hz => ?_).1 h.2
    refine (congrFun₂ (map_sub d (w n.1) (w n.2)) i z).trans ?_
    exact (congrArg₂ (· - ·) (hwv n.1 i z) (hwv n.2 i z)).trans (smul_sub _ _ _).symm
  · refine funext fun i => funext fun z => ?_
    by_cases hz : z ∈ E.atlas.domain i
    · obtain ⟨u', hu', hvu'⟩ := SobolevLimits.exists_limit (E.atlas.isOpen_domain i)
        (fun n => (hd _ (hv n) i).1) fun C hC hCc => tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds (h.2.1 i C hC hCc) (fun _ => zero_le) fun n => normSq_four_le hk C _
      have h1 : EqOn (d u i) u' (E.atlas.domain i) := fun y hy => tendsto_nhds_unique (h.1 i y)
        ((hvu' {y} (singleton_subset_iff.2 hy) isCompact_singleton).tendsto_at rfl)
      have h2 := (hΦ.tendsto_normSq_iff hF hδ hτ η 0 (v := fun n => ⟨w n, hw n⟩)
        (ψ := fun n i => d (v n) i) (fun n i => (hd _ (hv _) i).1) fun n i z _ => hwv n i z).2 h0
      exact eqOn_zero_of_tendsto (E.atlas.isOpen_domain i) (fun n => (hd _ (hv n) i).1)
        (hu'.congr h1) (h.1 i) (h2.1 i) hz
    · exact tendsto_nhds_unique (h.1 i z) (by simp only [(hd _ (hv _) i).2 z hz, tendsto_const_nhds,
        Pi.zero_apply])

/-- Limits over the orbifold are sections in the weighted space. -/
private theorem exists_tendsToIn (hk : 4 ≤ k) (hd' : Function.Surjective d) {w : ℕ → Z₁}
    (h : Tendsto (fun n : ℕ × ℕ => ∫⁻ x, F.orderSize k (r (w n.1 - w n.2 : Z₁)) x ^ 2
      ∂m.frame.volume) atTop (𝓝 0)) : ∃ (v : ℕ → Z) (u : Z), (∀ n, v n ∈ Z₁) ∧
      (∀ n i z, d (w n) i z = Real.exp (η * time left right (E.atlas.chart i z)) • d (v n) i z) ∧
        TendsToIn E.leftEnd E.rightEnd η k (fun n => d (v n)) (d u) := by
  have := FiniteDimensional.complete ℝ G
  choose v hv hvw using fun n => hs (-η) (w n) (w n).2
  have hwv (n : ℕ) (i : E.atlas.Index) (z : Coord 4) : d (w n) i z =
      Real.exp (η * time left right (E.atlas.chart i z)) • d (v n) i z := by
    rw [hvw, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  have h1 := (hΦ.tendsto_normSq_iff hF hδ hτ η k (v := fun n : ℕ × ℕ => w n.1 - w n.2)
    (ψ := fun n i => d (v n.1) i - d (v n.2) i) (fun n i => ((hd _ (hv _) i).1.sub
      (hd _ (hv _) i).1)) fun n i z _ => (congrFun₂ (map_sub d (w n.1 : Z) (w n.2)) i z).trans
        ((congrArg₂ (· - ·) (hwv n.1 i z) (hwv n.2 i z)).trans (smul_sub _ _ _).symm)).2 h
  choose u' _ hu' using fun i => SobolevLimits.exists_limit (E.atlas.isOpen_domain i)
    (fun n => (hd _ (hv n) i).1) fun C hC hCc => tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (h1.1 i C hC hCc) (fun _ => zero_le) fun n => normSq_four_le hk C _
  obtain ⟨u, hu⟩ := hd' fun i => (E.atlas.domain i).indicator (u' i)
  refine ⟨v, u, hv, hwv, fun i z => ?_, h1⟩
  simp only [hu]
  by_cases hz : z ∈ E.atlas.domain i
  · rw [indicator_of_mem hz]
    exact (hu' i {z} (singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at rfl
  · simp only [indicator_of_notMem hz, (hd _ (hv _) i).2 z hz, tendsto_const_nhds]

variable {B G' : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] {D : Submodule ℝ (Bifold E.atlas → V)}
  {j : D →ₗ[ℝ] B} {ν : Seminorm ℝ D} {L : B →L[ℝ] Lp G' 2 m.frame.volume} {T : V →L[ℝ] G'}
  {Z₀ : Submodule ℝ Z}

/-- **The weighted space over the orbifold.**  The smooth sections `Z₁` have the components `d` in
the charts and are read over the orbifold by `r`.  The limits `Z₀` of those with compact support, in
the norm with the weight `η`, are multiplied with the weight the limits in a Banach space `B` of the
sections `D` which decay.  Smooth sections with such a limit over the orbifold have it in the norm
with the weight. -/
theorem exists_weightedMap (hk : 4 ≤ k) (hd' : Function.Bijective d)
    (hr : ∀ x, ∃ i z, E.atlas.chart i z = x ∧ ∀ u, d u i z = 0 → r u x = 0)
    (hZ₀ : ∀ u, u ∈ Z₀ ↔ ∃ v : ℕ → Z, (∀ n, v n ∈ Z₁ ∧ IsCompactlySupported (d (v n))) ∧
      TendsToIn E.leftEnd E.rightEnd η k (fun n => d (v n)) (d u))
    (hD : ∀ w : Bifold E.atlas → V, HasCompactSupport w → (w ∈ D ↔ ∃ u ∈ Z₁, r u = w))
    (hν : ∀ w : D, eLpNorm (F.orderSize k w) 2 m.frame.volume = ENNReal.ofReal (ν w))
    (hj : ∀ w : D, eLpNorm (F.orderSize 0 w) 2 m.frame.volume ≤ ‖j w‖ₑ)
    (hj' : ∃ C, ∀ w, ‖j w‖ ≤ C * ν w) (hL' : Function.Injective L)
    (hLj : ∀ w : D, L (j w) =ᵐ[m.frame.volume] fun x => T (w.1 x))
    (hp : ∀ w : D, ∃ v : ℕ → D, (∀ n, HasCompactSupport (v n : Bifold E.atlas → V)) ∧
      Tendsto (fun n => ν (v n - w)) atTop (𝓝 0)) :
    ∃ e : Z₀ →ₗ[ℝ] B, Function.Injective e ∧ (∀ u : Z₀, L (e u) =ᵐ[m.frame.volume] fun x =>
      Real.exp (η * time left right x) • T (r u x)) ∧ e.range = limitSpace j ν ∧
        ∀ (u : Z₀) (v : ℕ → Z) (w : ℕ → D), (∀ n, v n ∈ Z₁) →
          (∀ n x, (w n).1 x = Real.exp (η * time left right x) • r (v n) x) →
            TendsToBy j ν w (e u) →
              TendsToIn E.leftEnd E.rightEnd η k (fun n => d (v n)) (d u) := by
  have hL : ∀ x, ∃ i z, E.atlas.chart i z = x ∧ ∃ L : G →L[ℝ] V, ∀ u, r u x = L (d u i z) :=
    fun x => by
      obtain ⟨i, z, hx, h⟩ := hr x
      exact ⟨i, z, hx, exists_eq_apply hd'.2 (LinearMap.proj (x : Bifold E.atlas) ∘ₗ r) h⟩
  let g : Z →ₗ[ℝ] Bifold E.atlas → G' :=
    { toFun := fun u x => Real.exp (η * time left right x) • T (r u x)
      map_add' := fun u v => funext fun x => by simp
      map_smul' := fun t u => funext fun x => by simp [smul_comm t] }
  have hg {u : Z} {v : ℕ → Z} {w : ℕ → Z₁} {f : ℕ → D}
      (hwf : ∀ n, (f n : Bifold E.atlas → V) = r (w n))
      (hwv : ∀ n i z,
        d (w n) i z = Real.exp (η * time left right (E.atlas.chart i z)) • d (v n) i z)
      (h : ∀ i z, Tendsto (fun n => d (v n) i z) atTop (𝓝 (d u i z))) :
      ∀ᵐ x ∂m.frame.volume, Tendsto (fun n => L (j (f n)) x) atTop (𝓝 (g u x)) := by
    filter_upwards [ae_all_iff.2 fun n => hLj (f n)] with x hx
    simp only [hx, hwf, read_eq_smul hL (hwv _), map_smul]
    exact ((T.continuous.tendsto _).comp (tendsto_read hL h x)).const_smul _
  have hν' (f : ℕ × ℕ → D) : Tendsto (fun n => ν (f n)) atTop (𝓝 0) ↔
      Tendsto (fun n => ∫⁻ x, F.orderSize k (f n) x ^ 2 ∂m.frame.volume) atTop (𝓝 0) := by
    rw [← tendsto_eLpNorm_iff]
    simp only [hν]
    refine ⟨fun h => by simpa using ENNReal.tendsto_ofReal h, fun h => ?_⟩
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have h0 {f : ℕ → D} (h : Tendsto (fun n => j (f n)) atTop (𝓝 0)) :
      Tendsto (fun n => ∫⁻ x, F.orderSize 0 (f n) x ^ 2 ∂m.frame.volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_iff.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.enorm) (fun _ => zero_le) fun n => hj (f n))
  have key {u : Z} (hu : u ∈ Z₀) : ∃ (v : ℕ → Z) (w : ℕ → Z₁) (f : ℕ → D), (∀ n, v n ∈ Z₁) ∧
      TendsToIn E.leftEnd E.rightEnd η k (fun n => d (v n)) (d u) ∧
      (∀ n i z, d (w n) i z = Real.exp (η * time left right (E.atlas.chart i z)) • d (v n) i z) ∧
      (∀ n, (f n : Bifold E.atlas → V) = r (w n)) ∧
      Tendsto (fun n : ℕ × ℕ => ν (f n.1 - f n.2)) atTop (𝓝 0) ∧
      (Tendsto (fun n => j (f n)) atTop (𝓝 0) → u = 0) := by
    obtain ⟨v, hv, h⟩ := (hZ₀ u).1 hu
    obtain ⟨w, hwv, hw, hw0⟩ := exists_sequence hd hs hΦ hF hδ hτ hk (fun n => (hv n).1) h
    have hc (n : ℕ) : HasCompactSupport (r (w n)) := by
      obtain ⟨C, hC, hvC⟩ := (hv n).2
      refine HasCompactSupport.intro hC fun x hx => ?_
      obtain ⟨i, z, rfl, K, hK⟩ := hL x
      rw [hK, hwv]
      by_cases hz : z ∈ E.atlas.domain i
      · rw [hvC i z hz hx, smul_zero, map_zero]
      · rw [(hd _ (hv n).1 i).2 z hz, smul_zero, map_zero]
    let f (n : ℕ) : D := ⟨r (w n), (hD _ (hc n)).2 ⟨w n, (w n).2, rfl⟩⟩
    have h1 (n : ℕ × ℕ) : ((f n.1 - f n.2 : D) : Bifold E.atlas → V) = r (w n.1 - w n.2 : Z₁) :=
      (map_sub r (w n.1 : Z) (w n.2)).symm
    refine ⟨v, w, f, fun n => (hv n).1, h, hwv, fun _ => rfl, (hν' _).2 ?_, fun h2 => ?_⟩
    · simpa only [h1] using hw
    · exact hd'.1 ((hw0 (h0 (f := f) h2)).trans (map_zero d).symm)
  have H : ∃ e : Z₀ →ₗ[ℝ] B, Function.Injective e ∧ (∀ u : Z₀, L (e u) =ᵐ[m.frame.volume] g u) ∧
      e.range = limitSpace j ν := by
    refine exists_limitMap (g := g) (p := fun v : D => HasCompactSupport (v : Bifold E.atlas → V))
      hL' hj' hp (fun u hu => ?_) fun w hw h => ?_
    · obtain ⟨v, w, f, -, h, hwv, hf, hf', hf0⟩ := key hu
      exact ⟨f, hf', hg hf hwv h.1, hf0⟩
    · choose b hb hbw using fun n => (hD _ (hw n)).1 (w n).2
      have h1 (n : ℕ × ℕ) : ((w n.1 - w n.2 : D) : Bifold E.atlas → V) =
          r ((⟨b n.1, hb n.1⟩ : Z₁) - ⟨b n.2, hb n.2⟩ : Z₁) :=
        (congrArg₂ (· - ·) (hbw n.1) (hbw n.2)).symm.trans (map_sub r (b n.1) (b n.2)).symm
      obtain ⟨v, u, hv, hwv, huv⟩ := exists_tendsToIn hd hs hΦ hF hδ hτ hk hd'.2
        (w := fun n => ⟨b n, hb n⟩) (by simpa only [h1] using (hν' _).1 h)
      refine ⟨u, (hZ₀ u).2 ⟨v, fun n => ⟨hv n, tsupport (w n : Bifold E.atlas → V),
        (hw n).isCompact, fun i z hz hx => ?_⟩, huv⟩, hg (fun n => (hbw n).symm) hwv huv.1⟩
      have h2 := eq_zero_of_read hF (hb n) hz <| by
        rw [hbw]
        exact image_eq_zero_of_notMem_tsupport hx
      exact (smul_eq_zero.1 ((hwv n i z).symm.trans h2)).resolve_left (Real.exp_ne_zero _)
  obtain ⟨e, he, heg, her⟩ := H
  refine ⟨e, he, heg, her, fun u v w hv hw h => ?_⟩
  -- the limit in the norm with the weight
  choose w₀ hw₀ hwv using fun n => hs η (v n) (hv n)
  have hwr (n : ℕ) : r (w₀ n) = (w n : Bifold E.atlas → V) :=
    funext fun x => (read_eq_smul hL (hwv n) x).trans (hw n x).symm
  have h1 (n : ℕ × ℕ) : ((w n.1 - w n.2 : D) : Bifold E.atlas → V) =
      r ((⟨w₀ n.1, hw₀ n.1⟩ : Z₁) - ⟨w₀ n.2, hw₀ n.2⟩ : Z₁) :=
    (congrArg₂ (· - ·) (hwr n.1) (hwr n.2)).symm.trans (map_sub r (w₀ n.1) (w₀ n.2)).symm
  obtain ⟨v', u', -, hwv', huv⟩ := exists_tendsToIn hd hs hΦ hF hδ hτ hk hd'.2
    (w := fun n => ⟨w₀ n, hw₀ n⟩) (by simpa only [h1] using (hν' _).1 h.tendsto_sub)
  obtain rfl : v = v' := funext fun n => hd'.1 <| funext₂ fun i z =>
    smul_right_injective _ (Real.exp_ne_zero _) ((hwv n i z).symm.trans (hwv' n i z))
  -- it is the given one
  obtain ⟨v₁, w₁, f, hv₁, hu₁, hwv₁, hfw, hf, -⟩ := key u.2
  obtain ⟨J, hJ, hJu⟩ := exists_tendsToBy_of_ae hj' hf (hg hfw hwv₁ hu₁.1)
  obtain rfl : J = e u := hL' (Lp.ext (hJu.trans (heg u).symm))
  have h2 : TendsToIn E.leftEnd E.rightEnd η k (fun n => d (v n - v₁ n)) (d (u' - u)) := by
    have h2 := TendsToIn.add (fun n i => (hd _ (hv n) i).1)
      (fun n i => (hd _ (hv₁ n) i).1.const_smul (-1 : ℝ)) huv
      (TendsToIn.smul (fun n i => (hd _ (hv₁ n) i).1) hu₁ (-1))
    simpa [sub_eq_add_neg, Pi.add_def, Pi.neg_def] using h2
  obtain ⟨w₂, hwv₂, -, h3⟩ := exists_sequence hd hs hΦ hF hδ hτ hk
    (fun n => sub_mem (hv n) (hv₁ n)) h2
  have h4 (n : ℕ) : r (w₂ n) = ((w n - f n : D) : Bifold E.atlas → V) := funext fun x => by
    refine (read_eq_smul hL (hwv₂ n) x).trans ?_
    rw [map_sub, Pi.sub_apply, smul_sub, ← hw, ← read_eq_smul hL (hwv₁ n), ← hfw]
    rfl
  have h5 := h3 (by
    simp only [h4]
    exact h0 (by simpa using h.tendsto.sub hJ.tendsto))
  rw [map_sub, sub_eq_zero] at h5
  exact h5 ▸ huv

end CobordismData

end FarTopology.Excision
