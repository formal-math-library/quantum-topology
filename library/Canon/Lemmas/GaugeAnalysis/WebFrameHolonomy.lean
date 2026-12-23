/-
Endpoints of transport over systems of frames: existence, uniqueness, change of frame and gauge.
-/
import Canon.Lemmas.GaugeAnalysis.WebFrameFamily

/-!
# Endpoints of transport

Transport from a frame over the start of a smooth curve exists and is unique; its value at the
end, in the same frame for a closed curve, changes by conjugation with the frame and under maps
between systems of frames that carry one potential to the other.

## Main definitions

* `GaugeAnalysis.FrameSystem.IsEndpoint`: the transport from `1` ends at a value.

## Main results

* `GaugeAnalysis.FrameSystem.exists_endpoint`, `GaugeAnalysis.FrameSystem.IsEndpoint.unique`.
* `GaugeAnalysis.FrameSystem.IsEndpoint.change`: another frame at the start.
* `GaugeAnalysis.FrameSystem.IsEndpoint.map`: gauge covariance.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.FrameSystem

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]

/-- Transport from `1` in the frame at `x` over the start arrives at `v` in the same frame. -/
def IsEndpoint (F : FrameSystem n I M ι 𝔸) (α : ι → Coord n → Coord n →L[ℝ] 𝔸) (c : ℝ → M)
    (a b : ℝ) (i : ι) (x : Coord n) (v : 𝔸) : Prop :=
  ∃ u, F.IsTransport α c a b u ∧ u a i x = 1 ∧ u b i x = v

variable {F : FrameSystem n I M ι 𝔸} {α : ι → Coord n → Coord n →L[ℝ] 𝔸} {c : ℝ → M} {a b : ℝ}
  [ContinuousStar 𝔸] [StarModule ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- Transport from any frame over the start of a smooth curve exists. -/
theorem exists_transport (hα : F.IsPotential α) (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hab : a ≤ b)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t) {i : ι} {x : Coord n}
    (hx : x ∈ F.dom i) (hcx : F.chart i x = c a) :
    ∃ u, F.IsTransport α c a b u ∧ u a i x = 1 := by
  obtain ⟨a', ha', b', hb', W, u, -, h0, -, hu, hu1⟩ :=
    exists_transportFamily (X := ℝ) (α := fun _ => α) (q := fun p => c p.1) (fun _ => hα)
      (fun j => (hα.1 j).comp contDiffOn_snd fun p hp => hp.2)
      (hc.comp contDiff_fst.contMDiff) hab (x₀ := 0) hcov (y₀ := fun _ => x) (W₀ := univ)
      isOpen_univ (mem_univ _) contDiffOn_const fun _ _ => ⟨hx, hcx⟩
  exact ⟨u 0, (hu.1 0 h0).1.mono ha'.le hb'.le, hu1 0 h0⟩

/-- Transport to the end exists. -/
theorem exists_endpoint (hα : F.IsPotential α) (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hab : a ≤ b)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t) {i : ι} {x : Coord n}
    (hx : x ∈ F.dom i) (hcx : F.chart i x = c a) : ∃ v, F.IsEndpoint α c a b i x v :=
  have ⟨u, hu, hu1⟩ := exists_transport hα hc hab hcov hx hcx
  ⟨_, u, hu, hu1, rfl⟩

namespace IsEndpoint

variable {i : ι} {x : Coord n} {v : 𝔸}

omit [ContinuousStar 𝔸] [StarModule ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- **Another frame at the start** of a closed curve conjugates the value. -/
theorem change (h : F.IsEndpoint α c a b i x v) (hab : a ≤ b) (hper : c b = c a) (hx : x ∈ F.dom i)
    (hcx : F.chart i x = c a) {j : ι} {y : Coord n} (hy : y ∈ F.dom j)
    (hcy : F.chart j y = c a) :
    F.IsEndpoint α c a b j y (F.trans i j x y * v * star (F.trans i j x y)) := by
  obtain ⟨u, hu, hu1, rfl⟩ := h
  have : IsArtinianRing 𝔸 := IsArtinianRing.of_finite ℝ 𝔸
  refine ⟨_, hu.mul_const (star (F.trans i j x y)), ?_, ?_⟩
  · rw [hu.1 a ⟨le_rfl, hab⟩ i j x hx y hy hcx hcy, hu1, mul_one]
    exact mul_eq_one_comm.1 (F.star_mul_trans i j x hx y hy (hcx.trans hcy.symm))
  · rw [hu.1 b ⟨hab, le_rfl⟩ i j x hx y hy (hcx.trans hper.symm) (hcy.trans hper.symm)]

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- **The value is unique.** -/
theorem unique (h : F.IsEndpoint α c a b i x v) {v' : 𝔸} (h' : F.IsEndpoint α c a b i x v')
    (hα : F.IsPotential α) (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hab : a ≤ b) (hper : c b = c a)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t) (hx : x ∈ F.dom i)
    (hcx : F.chart i x = c a) : v = v' := by
  obtain ⟨u, hu, hu1, rfl⟩ := h
  obtain ⟨u', hu', hu1', rfl⟩ := h'
  rw [hu.eq_mul hu' hα hc hcov (t₀ := a) (t := b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hx hx hcx
    (hcx.trans hper.symm) (by rw [hu1, star_one, one_mul]), hu1, hu1', star_one, one_mul, mul_one]

variable {ι' : Type*} {F' : FrameSystem n I M ι' 𝔸} {α' : ι' → Coord n → Coord n →L[ℝ] 𝔸}
  {g : ι → ι' → Coord n → Coord n → 𝔸}

omit [ContinuousStar 𝔸] [StarModule ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- **Gauge covariance.**  Changes `g` from the frames of one system to those of another over the
curve, compatible with the changes inside them and carrying one potential to the other,
conjugate the value. -/
theorem map (h : F.IsEndpoint α c a b i x v) (hab : a ≤ b) (hper : c b = c a)
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t)
    (hx : x ∈ F.dom i) (hcx : F.chart i x = c a)
    (hcomp : ∀ t ∈ Icc a b, ∀ i i' j j', ∀ x ∈ F.dom i, ∀ x' ∈ F.dom i', ∀ y ∈ F'.dom j,
      ∀ y' ∈ F'.dom j', F.chart i x = c t → F.chart i' x' = c t → F'.chart j y = c t →
        F'.chart j' y' = c t →
          g i' j' x' y' * F.trans i i' x x' = F'.trans j j' y y' * g i j x y)
    (hcont : ∀ (i : ι) (j : ι') (γ δ : ℝ → Coord n) (s : Set ℝ) (t : ℝ), t ∈ s → s ⊆ Icc a b →
      ContinuousWithinAt γ s t → ContinuousWithinAt δ s t →
      (∀ r ∈ s, γ r ∈ F.dom i ∧ δ r ∈ F'.dom j ∧ F.chart i (γ r) = c r ∧
        F'.chart j (δ r) = c r) →
        ContinuousWithinAt (fun r => g i j (γ r) (δ r)) s t)
    (hder : ∀ (i : ι) (j : ι') (γ δ : ℝ → Coord n) (t : ℝ), t ∈ Ioo a b →
      ContDiffAt ℝ 1 γ t → ContDiffAt ℝ 1 δ t →
      (∀ᶠ r in 𝓝 t, γ r ∈ F.dom i ∧ δ r ∈ F'.dom j ∧ F.chart i (γ r) = c r ∧
        F'.chart j (δ r) = c r) →
        HasDerivAt (fun r => g i j (γ r) (δ r))
          (g i j (γ t) (δ t) * α i (γ t) (deriv γ t) -
            α' j (δ t) (deriv δ t) * g i j (γ t) (δ t)) t)
    {j : ι'} {y : Coord n} (hy : y ∈ F'.dom j) (hcy : F'.chart j y = c a)
    (hunit : star (g i j x y) * g i j x y = 1) :
    F'.IsEndpoint α' c a b j y (g i j x y * v * star (g i j x y)) := by
  classical
  obtain ⟨u, hu, hu1, rfl⟩ := h
  set k := star (g i j x y)
  set u' : ℝ → ι' → Coord n → 𝔸 := fun t l z =>
    if h : ∃ i', ∃ x' ∈ F.dom i', F.chart i' x' = c t then
      g h.choose l h.choose_spec.choose z * u t h.choose h.choose_spec.choose * k else 0
  have hu'' : ∀ t ∈ Icc a b, ∀ l, ∀ z ∈ F'.dom l, F'.chart l z = c t → ∀ i', ∀ x' ∈ F.dom i',
      F.chart i' x' = c t → u' t l z = g i' l x' z * u t i' x' * k := by
    intro t ht l z hz hlz i' x' hx' hix'
    have h : ∃ i', ∃ x' ∈ F.dom i', F.chart i' x' = c t := ⟨i', x', hx', hix'⟩
    obtain ⟨hy', hjy'⟩ := h.choose_spec.choose_spec
    simp only [u', dif_pos h]
    rw [hu.1 t ht i' h.choose x' hx' _ hy' hix' hjy', ← mul_assoc,
      hcomp t ht i' h.choose l l x' hx' _ hy' z hz z hz hix' hjy' hlz hlz, trans_self hz, one_mul]
  refine ⟨u', ⟨fun t ht l l' z hz z' hz' hlz hlz' => ?_,
    fun a' b' l γ ha hb hγ hl => ⟨fun t ht => ?_, fun t ht => ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨i', x', hx', hix'⟩ := hcov t ht
    rw [hu'' t ht l' z' hz' hlz' i' x' hx' hix', hu'' t ht l z hz hlz i' x' hx' hix']
    simp only [← mul_assoc, ← hcomp t ht i' i' l l' x' hx' x' hx' z hz z' hz' hix' hix' hlz hlz',
      trans_self hx', mul_one]
  rotate_left
  · obtain ⟨i', x', hx', hix'⟩ := hcov t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    obtain ⟨V, τ, -, hxV, hVd, himo, hτ, hτs⟩ := F.exists_inverse i' x' hx'
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem ((himo.preimage hc.continuous).mem_nhds ⟨x', hxV, hix'⟩)
        (Ioo_mem_nhds ht.1 ht.2))
    have hs : ∀ r ∈ Icc (t - ε) (t + ε), c r ∈ F.chart i' '' V ∧ r ∈ Ioo a' b' := fun r hr =>
      hball (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [hr.1, hr.2])
    set δ := fun r => τ (c r)
    have hδd : ∀ r ∈ Icc (t - ε) (t + ε), δ r ∈ F.dom i' ∧ F.chart i' (δ r) = c r := fun r hr => by
      obtain ⟨z, hz, hzr⟩ := (hs r hr).1
      simp only [δ, ← hzr, hτ z hz]
      exact ⟨hVd hz, trivial⟩
    have hδ : ∀ r ∈ Icc (t - ε) (t + ε), ContDiffAt ℝ 1 δ r := fun r hr =>
      (contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds (hs r hr).1)).comp r
        (hc r))).of_le (by simp)
    have hev : (fun r => u' r l (γ r)) =ᶠ[𝓝 t]
        fun r => g i' l (δ r) (γ r) * u r i' (δ r) * k := by
      filter_upwards [Icc_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)] with r hr
      have hr' := Ioo_subset_Icc_self (hs r hr).2
      exact hu'' r (Icc_subset_Icc ha hb hr') l _ (hl r hr').1 (hl r hr').2 i' _ (hδd r hr).1
        (hδd r hr).2
    obtain ⟨-, hd⟩ := hu.2 (t - ε) (t + ε) i' δ
      (ha.trans (hs _ ⟨le_rfl, by linarith⟩).2.1.le) ((hs _ ⟨by linarith, le_rfl⟩).2.2.le.trans hb)
      (fun r hr => (hδ r hr).contDiffWithinAt) hδd
    have hg := hder i' l δ γ t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
      (hδ t ⟨by linarith, by linarith⟩) (hγ.contDiffAt (Icc_mem_nhds ht.1 ht.2)) (by
        filter_upwards [Icc_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)] with r hr
        exact ⟨(hδd r hr).1, (hl r (Ioo_subset_Icc_self (hs r hr).2)).1, (hδd r hr).2,
          (hl r (Ioo_subset_Icc_self (hs r hr).2)).2⟩)
    refine (((hg.mul (hd t ⟨by linarith, by linarith⟩)).mul_const k).congr_deriv
      ?_).congr_of_eventuallyEq hev
    have e0 : u' t l (γ t) = g i' l (δ t) (γ t) * u t i' (δ t) * k := hev.self_of_nhds
    rw [e0]
    noncomm_ring
  · have ha' : a ∈ Icc a b := ⟨le_rfl, hab⟩
    rw [hu'' a ha' j y hy hcy i x hx hcx, hu1, mul_one]
    have : IsArtinianRing 𝔸 := IsArtinianRing.of_finite ℝ 𝔸
    exact mul_eq_one_comm.1 hunit
  · rw [hu'' b ⟨hab, le_rfl⟩ j y hy (hcy.trans hper.symm) i x hx (hcx.trans hper.symm)]
  · obtain ⟨i', x', hx', hix'⟩ := hcov t ⟨ha.trans ht.1, ht.2.trans hb⟩
    obtain ⟨V, τ, -, hxV, hVd, himo, hτ, hτs⟩ := F.exists_inverse i' x' hx'
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((himo.preimage hc.continuous).mem_nhds ⟨x', hxV, hix'⟩)
    set a₁ := max a' (t - ε)
    set b₁ := min b' (t + ε)
    have hs : ∀ r ∈ Icc a₁ b₁, c r ∈ F.chart i' '' V ∧ r ∈ Icc a' b' := fun r hr =>
      ⟨hball (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [le_max_right a' (t - ε), min_le_right b' (t + ε), hr.1, hr.2]),
        (le_max_left _ _).trans hr.1, hr.2.trans (min_le_left _ _)⟩
    set δ := fun r => τ (c r)
    have hδd : ∀ r ∈ Icc a₁ b₁, δ r ∈ F.dom i' ∧ F.chart i' (δ r) = c r := fun r hr => by
      obtain ⟨z, hz, hzr⟩ := (hs r hr).1
      simp only [δ, ← hzr, hτ z hz]
      exact ⟨hVd hz, trivial⟩
    have hδ : ∀ r ∈ Icc a₁ b₁, ContDiffAt ℝ 1 δ r := fun r hr =>
      (contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds (hs r hr).1)).comp r
        (hc r))).of_le (by simp)
    have hev : EqOn (fun r => u' r l (γ r))
        (fun r => g i' l (δ r) (γ r) * u r i' (δ r) * k) (Icc a₁ b₁) := fun r hr =>
      hu'' r (Icc_subset_Icc ha hb (hs r hr).2) l _ (hl r (hs r hr).2).1 (hl r (hs r hr).2).2 i' _
        (hδd r hr).1 (hδd r hr).2
    have ht₁ : t ∈ Icc a₁ b₁ := ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
    obtain ⟨hd, -⟩ := hu.2 a₁ b₁ i' δ (ha.trans (le_max_left _ _)) ((min_le_left _ _).trans hb)
      (fun r hr => (hδ r hr).contDiffWithinAt) hδd
    have hg := hcont i' l δ γ (Icc a₁ b₁) t ht₁
      (fun r hr => Icc_subset_Icc ha hb (hs r hr).2) (hδ t ht₁).continuousAt.continuousWithinAt
      ((hγ.continuousOn t ht).mono fun r hr => (hs r hr).2)
      fun r hr => ⟨(hδd r hr).1, (hl r (hs r hr).2).1, (hδd r hr).2, (hl r (hs r hr).2).2⟩
    refine (((hg.mul (hd t ht₁)).mul continuousWithinAt_const).congr hev
      (hev ht₁)).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t hε)) ?_)
    rintro r ⟨hr, hr'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr'
    exact ⟨max_le hr.1 (by linarith), le_min hr.2 (by linarith)⟩

end IsEndpoint

end GaugeAnalysis.FrameSystem

end
