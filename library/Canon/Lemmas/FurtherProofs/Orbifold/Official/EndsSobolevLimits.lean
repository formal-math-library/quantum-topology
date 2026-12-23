/-
Sobolev spaces of one-forms over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSobolev

/-!
# One-forms of a Sobolev class over a bifold with ends

The space `L²_k` of one-forms over a bifold of dimension four with cylindrical ends consists of the
limits of smooth one-forms with compact support.  These limits are uniform for `k ≥ 3`.  Smooth
one-forms which decay exponentially are such limits for all `k`.

## Main definition

* `InstantonWeb.IsSobolevLimit`: limits in `L²_k`.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.tendstoUniformly_read`: they are uniform.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isSobolevLimit`: forms which decay.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter Set MeasureTheory InstantonWeb FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R}

/-- The smooth one-forms `ψ n` with compact support tend to the one-form `u` in the space `L²_k`:
their components in the charts tend to those of `u`, and over the sets of `𝒮` their derivatives up
to the order `k` form Cauchy sequences in square mean. -/
structure InstantonWeb.IsSobolevLimit (P : BifoldBundle A) (𝒮 : A.Index → Set (Coord 4) → Prop)
    (k : ℕ) (ψ : ℕ → FrameOneForm A) (u : FrameOneForm A) : Prop where
  mem (n : ℕ) : ψ n ∈ oneForms P ⊓ compactForms A _
  tendsto_apply (i : A.Index) (z : Coord 4) : Tendsto (fun n => ψ n i z) atTop (𝓝 (u i z))
  tendsto_sub {i : A.Index} {C : Set (Coord 4)} : 𝒮 i C → ∀ j ≤ k, Tendsto (fun n : ℕ × ℕ =>
    eLpNorm (iteratedFDeriv ℝ j (ψ n.1 i - ψ n.2 i)) 2 (volume.restrict C)) atTop (𝓝 0)

end Definition

namespace FurtherProofs.Orbifold

/-- Near a point the components of sections are bounded by the values of the sections. -/
private theorem MetricBundle.IsReadAt.exists_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {ι : Type*} {F : MetricBundle T V} {s : ι → X → V} {c : E → X}
    {a : ι → E → G} {z : E} (h : F.IsReadAt s c a z) (hs : ∀ u, F.IsSmooth (s u)) :
    ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 z, ∀ u, ‖a u y‖ ≤ C * ‖s u (c y)‖ := by
  refine (h.exists_enorm_iteratedFDeriv_le hs 0).imp fun C hC => hC.mono fun y hy u => ?_
  have h1 := hy u 0 le_rfl
  rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm, MetricBundle.orderSize_zero] at h1
  simpa using ENNReal.toReal_mono (by finiteness) h1

namespace Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ) (hδ : 0 ≤ δ) {k : ℕ}
  {ψ : ℕ → FrameOneForm A} {u : FrameOneForm A}
include hδ

/-- Forms with compact support over the orbifold. -/
theorem hasCompactSupport_read_iff (hu : P.IsOneForm u) :
    HasCompactSupport (m.read u) ↔ u ∈ compactForms A _ :=
  (m.isFamily_read hδ).hasCompactSupport_iff (u := ⟨u, hu⟩)

/-- The value of a one-form over the orbifold and its components in a chart. -/
private theorem exists_forall_eq {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    ∃ L : FormSpace →L[ℝ] Fin 4 → End3, ∀ u, P.IsOneForm u → u i z = L (m.read u (A.chart i z)) :=
  have ⟨L, _, h⟩ := ((m.isFamily_read hδ).isReadAt hz).exists_apply
  ⟨L, fun u hu => (h ⟨u, hu⟩).1⟩

variable [MeasurableSpace W] [BorelSpace W] [Finite κ] {r : ℝ} (hr : 0 < r)
  (h : IsSobolevLimit P (D.IsNormSet r) k ψ u)
include hr h

/-- Cauchy sequences over the orbifold. -/
theorem tendsto_orderSize {j : ℕ} (hj : j ≤ k) : Tendsto (fun n : ℕ × ℕ =>
    ∫⁻ x, m.bundle.forms.orderSize j (m.read (ψ n.1) - m.read (ψ n.2)) x ^ 2 ∂m.frame.volume) atTop
      (𝓝 0) := by
  simp only [← m.read_sub]
  exact ((m.isFamily_read hδ).tendsto_iff_isNormSet hδ j hr (l := atTop) (u := fun n : ℕ × ℕ =>
    ⟨ψ n.1 - ψ n.2, (oneForms P).sub_mem (h.mem n.1).1 (h.mem n.2).1⟩)).2 fun i C hC j' hj' =>
      h.tendsto_sub hC j' (hj'.trans hj)

/-- **Limits in `L²_k` are uniform** for `k ≥ 3`. -/
theorem tendstoUniformly_read (hk : 3 ≤ k) :
    TendstoUniformly (fun n => m.read (ψ n)) (m.read u) atTop := by
  obtain ⟨v, hv⟩ := m.ends.exists_tendstoUniformly hk
    (fun n => (m.isConnection_read (h.mem n).1).1) (m.tendsto_orderSize hδ hr h le_rfl)
  refine (funext fun x => tendsto_nhds_unique (hv.tendsto_at x) ?_ : v = m.read u) ▸ hv
  obtain ⟨i, z, -, hz⟩ := m.exists_read_eq_zero x
  let L : (Fin 4 → End3) →ₗ[ℝ] FormSpace := LinearMap.proj x ∘ₗ m.readMap ∘ₗ
    LinearMap.pi fun _ => LinearMap.pi fun _ => LinearMap.id
  have h1 (b : FrameOneForm A) : m.read b x = L (b i z) :=
    sub_eq_zero.1 ((congrFun (m.read_sub b fun _ _ => b i z) x).symm.trans (hz _ (sub_self _)))
  simp only [h1]
  exact (L.continuous_of_finiteDimensional.tendsto _).comp (h.tendsto_apply i z)

include m in
/-- Limits are uniform on compact sets in the charts. -/
theorem tendstoUniformlyOn (hk : 3 ≤ k) {i : A.Index} {K : Set (Coord 4)} (hK : IsCompact K)
    (hKi : K ⊆ A.domain i) : TendstoUniformlyOn (fun n => ψ n i) (u i) atTop K := by
  have hf := m.isFamily_read hδ
  have h1 := Metric.tendstoUniformly_iff.1 (m.tendstoUniformly_read hδ hr h hk)
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (Metric.tendstoLocallyUniformlyOn_iff.2 fun a ha z hz => ?_)
  obtain ⟨C, hC⟩ := (hf.isReadAt (hKi hz)).exists_norm_le hf.isSmooth
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hC, (h1 (a / (C + 1)) (by positivity)).mono
    fun n hn y hy => ?_⟩
  set x : Bifold A := A.chart i y
  have h2 (l : ℕ) : ‖ψ l i y - ψ n i y‖ ≤ C * ‖m.read (ψ l) x - m.read (ψ n) x‖ := by
    have h3 := hy ⟨ψ l - ψ n, (oneForms P).sub_mem (h.mem l).1 (h.mem n).1⟩
    simp only [m.read_sub, Pi.sub_apply] at h3
    exact h3
  have h3 := le_of_tendsto_of_tendsto' ((h.tendsto_apply i y).sub_const _).norm
    ((((m.tendstoUniformly_read hδ hr h hk).tendsto_at x).sub_const _).norm.const_mul _) h2
  rw [dist_eq_norm]
  refine h3.trans_lt ?_
  have h4 := hn x
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h4
  nlinarith [norm_nonneg (m.read u x - m.read (ψ n) x)]

omit h in
/-- **Smooth one-forms which decay** exponentially on the ends are limits of smooth one-forms with
compact support in `L²_k`, for all `k`. -/
theorem exists_isSobolevLimit (hu : P.IsOneForm u) (h : D.IsExpSmall u r) :
    ∃ ψ, (∀ k, IsSobolevLimit P (D.IsNormSet r) k ψ u) ∧ ∀ k, Tendsto (fun n =>
      eLpNorm (m.bundle.forms.orderSize k (m.read (ψ n) - m.read u)) 2 m.frame.volume) atTop
        (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, hd⟩ := (m.isExpSmall_iff hu hr).1 h
  let w : m.ends.decayingForms := ⟨m.read u, m.isConnection_read hu, δ₀, hδ₀, hd⟩
  obtain ⟨v, hv, -, hvs⟩ := QuaternionBundle.Ends.exists_tendsto_forms w
  choose ψ hψ hψv using fun n => m.exists_read_eq (v n).2.1
  have h1 (k : ℕ) (w : m.ends.decayingForms) : eLpNorm (m.bundle.forms.orderSize k w.1) 2
      m.frame.volume = ENNReal.ofReal (m.ends.formSize k w) :=
    (ENNReal.ofReal_toReal (eLpNorm_orderSize_ne_top m.ends k w.2.2)).symm
  have h2 (k : ℕ) : Tendsto (fun n =>
      eLpNorm (m.bundle.forms.orderSize k (m.read (ψ n) - m.read u)) 2 m.frame.volume) atTop
        (𝓝 0) := by
    refine ((ENNReal.tendsto_ofReal (hvs k)).congr fun n => ?_).trans_eq (by simp)
    rw [← h1, hψv]
    rfl
  refine ⟨ψ, fun k => ⟨fun n => ⟨hψ n, (m.hasCompactSupport_read_iff hδ (hψ n)).1
    (hψv n ▸ hv n)⟩, fun i z => ?_, fun {i C} hC j hj => ?_⟩, h2⟩
  · by_cases hz : z ∈ A.domain i
    · obtain ⟨L, hL⟩ := m.exists_forall_eq hδ hz
      simp only [hL _ (hψ _), hL u hu]
      refine (L.continuous.tendsto _).comp (tendsto_iff_edist_tendsto_0.2 ?_)
      obtain ⟨C, hC⟩ := m.ends.exists_orderSize_le_eLpNorm le_rfl 0
      have h3 := ENNReal.Tendsto.const_mul (a := C) (h2 (0 + 3)) (.inr ENNReal.coe_ne_top)
      rw [mul_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
        fun n => ?_
      rw [edist_eq_enorm_sub]
      exact hC _ ((m.isConnection_read (hψ n)).1.sub (m.isConnection_read hu).1) _
    · simp only [(hψ _).2.1 i z hz, hu.2.1 i z hz, tendsto_const_nhds]
  · refine ((m.isFamily_read hδ).tendsto_iff_isNormSet hδ k hr (l := atTop)
      (u := fun n : ℕ × ℕ => ⟨ψ n.1 - ψ n.2, (oneForms P).sub_mem (hψ n.1) (hψ n.2)⟩)).1 ?_ i C hC
        j hj
    have h3 (n : ℕ × ℕ) : ∫⁻ x, m.bundle.forms.orderSize k (m.read (ψ n.1 - ψ n.2)) x ^ 2
        ∂m.frame.volume = ENNReal.ofReal (m.ends.formSize k (v n.1 - v n.2)) ^ 2 := by
      rw [← h1, m.read_sub, hψv, hψv]
      exact (eLpNorm_sq _ _).symm
    have h4 : Tendsto (fun n : ℕ × ℕ => m.ends.formSize k (v n.1 - v n.2)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      refine squeeze_zero (fun _ => apply_nonneg _ _) (fun n => ?_)
        (by simpa using ((hvs k).comp tendsto_fst).add ((hvs k).comp tendsto_snd))
      rw [← sub_sub_sub_cancel_right (v n.1) (v n.2) w]
      exact map_sub_le_add _ _ _
    simp only [h3]
    simpa using ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_ofReal h4)

end Official.BifoldEnds.Model

end FurtherProofs.Orbifold
