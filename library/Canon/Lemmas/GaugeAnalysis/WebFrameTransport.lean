/-
Parallel transport over systems of frames with values in a normed star algebra.
-/
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.NoncommRing
import Canon.InstantonFloer.Webs.Bifold

/-!
# Parallel transport over a system of frames

A system of frames over `M` consists of open pieces of Euclidean space mapped to `M` by local
diffeomorphisms and of unitary changes of frames between their points over one point, smooth along
the changes of pieces.  A potential gives each piece skew coefficients that the changes of frames
carry into each other as for a connection.  This serves both the rotations of a bifold bundle and
the quaternions of a lift of it.

## Main definitions

* `GaugeAnalysis.FrameSystem`, `GaugeAnalysis.FrameSystem.IsPotential`,
  `GaugeAnalysis.FrameSystem.IsTransport`.

## Main results

* `GaugeAnalysis.FrameSystem.isTransport_piece`: the transport in one piece.
* `GaugeAnalysis.FrameSystem.IsTransport.union`: overlapping transports join.
* `GaugeAnalysis.FrameSystem.IsTransport.eq_mul`: transports differ by a constant factor.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

/-- Pieces of Euclidean space over `M` and changes of frames between their points over one
point. -/
structure FrameSystem (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (ι : Type*) (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
    where
  /-- The pieces. -/
  dom : ι → Set (Coord n)
  /-- The maps of the pieces to `M`. -/
  chart : ι → Coord n → M
  /-- The changes of frames. -/
  trans : ι → ι → Coord n → Coord n → 𝔸
  /-- The maps have smooth local inverses. -/
  exists_inverse : ∀ i, ∀ x ∈ dom i, ∃ (V : Set (Coord n)) (τ : M → Coord n), IsOpen V ∧ x ∈ V ∧
    V ⊆ dom i ∧ IsOpen (chart i '' V) ∧ (∀ r ∈ V, τ (chart i r) = r) ∧
    ContMDiffOn I 𝓘(ℝ, Coord n) ∞ τ (chart i '' V)
  /-- The changes of frames are unitary. -/
  star_mul_trans : ∀ i j, ∀ x ∈ dom i, ∀ y ∈ dom j, chart i x = chart j y →
    star (trans i j x y) * trans i j x y = 1
  /-- The cocycle law. -/
  trans_comp : ∀ i j k, ∀ x ∈ dom i, ∀ y ∈ dom j, ∀ z ∈ dom k, chart i x = chart j y →
    chart j y = chart k z → trans j k y z * trans i j x y = trans i k x z
  /-- Near two points over one point the pieces and frames change smoothly. -/
  exists_change : ∀ i j, ∀ x ∈ dom i, ∀ y ∈ dom j, chart i x = chart j y →
    ∃ (ψ : Coord n → Coord n) (h : Coord n → 𝔸), ContDiffAt ℝ ∞ ψ x ∧ ContDiffAt ℝ ∞ h x ∧
      ψ x = y ∧ (∀ᶠ r in 𝓝 x, ψ r ∈ dom j ∧ chart j (ψ r) = chart i r) ∧
      ∀ᶠ p in 𝓝 (x, y), p.1 ∈ dom i → p.2 ∈ dom j → chart i p.1 = chart j p.2 →
        p.2 = ψ p.1 ∧ trans i j p.1 p.2 = h p.1

namespace FrameSystem

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
  (F : FrameSystem n I M ι 𝔸)

/-- The coefficients `α` are skew, smooth on each piece and follow the law of a connection. -/
def IsPotential (α : ι → Coord n → Coord n →L[ℝ] 𝔸) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (α i) (F.dom i)) ∧ (∀ i, ∀ x ∈ F.dom i, ∀ v, star (α i x v) = -α i x v) ∧
    ∀ i j, ∀ x ∈ F.dom i, ∀ y ∈ F.dom j, ∀ (ψ : Coord n → Coord n) (h : Coord n → 𝔸),
      ContDiffAt ℝ ∞ ψ x → ContDiffAt ℝ ∞ h x → ψ x = y →
      (∀ᶠ r in 𝓝 x, ψ r ∈ F.dom j ∧ F.chart j (ψ r) = F.chart i r) →
      (∀ᶠ r in 𝓝 x, r ∈ F.dom i → F.trans i j r (ψ r) = h r) → ∀ v,
        fderiv ℝ h x v = h x * α i x v - α j y (fderiv ℝ ψ x v) * h x

/-- `u` is parallel transport for `α` over the times in `[a, b]` along the curve `c`. -/
def IsTransport (α : ι → Coord n → Coord n →L[ℝ] 𝔸) (c : ℝ → M) (a b : ℝ)
    (u : ℝ → ι → Coord n → 𝔸) : Prop :=
  (∀ t ∈ Icc a b, ∀ j k, ∀ y ∈ F.dom j, ∀ z ∈ F.dom k, F.chart j y = c t → F.chart k z = c t →
      u t k z = F.trans j k y z * u t j y) ∧
    ∀ (a' b' : ℝ) (j : ι) (γ : ℝ → Coord n), a ≤ a' → b' ≤ b → ContDiffOn ℝ 1 γ (Icc a' b') →
      (∀ t ∈ Icc a' b', γ t ∈ F.dom j ∧ F.chart j (γ t) = c t) →
        ContinuousOn (fun s => u s j (γ s)) (Icc a' b') ∧ ∀ t ∈ Ioo a' b',
          HasDerivAt (fun s => u s j (γ s)) (-α j (γ t) (deriv γ t) * u t j (γ t)) t

variable {F} {α : ι → Coord n → Coord n →L[ℝ] 𝔸} {c : ℝ → M} {a b : ℝ}

/-- The change from a frame to itself is one. -/
theorem trans_self {i : ι} {x : Coord n} (hx : x ∈ F.dom i) : F.trans i i x x = 1 := by
  have h := F.trans_comp i i i x hx x hx x hx rfl rfl
  have hs := F.star_mul_trans i i x hx x hx rfl
  calc F.trans i i x x = star (F.trans i i x x) * (F.trans i i x x * F.trans i i x x) := by
        rw [← mul_assoc, hs, one_mul]
    _ = 1 := by rw [h, hs]

/-- The change of frames along two lifts of one map is smooth. -/
theorem contDiffAt_trans {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {γ δ : Z → Coord n}
    {i j : ι} {z : Z} (hγ : ContDiffAt ℝ ∞ γ z) (hδ : ContDiffAt ℝ ∞ δ z)
    (h : ∀ᶠ r in 𝓝 z, γ r ∈ F.dom i ∧ δ r ∈ F.dom j ∧ F.chart i (γ r) = F.chart j (δ r)) :
    ContDiffAt ℝ ∞ (fun r => F.trans i j (γ r) (δ r)) z := by
  obtain ⟨hi, hj, he⟩ := h.self_of_nhds
  obtain ⟨ψ, f, -, hf, -, -, hev⟩ := F.exists_change i j _ hi _ hj he
  refine (hf.comp z hγ).congr_of_eventuallyEq ?_
  filter_upwards [h, (hγ.continuousAt.prodMk hδ.continuousAt).eventually hev] with r hr hr'
  exact (hr' hr.1 hr.2.1 hr.2.2).2

/-- The change of frames along two lifts of one curve is continuous. -/
theorem continuousWithinAt_trans {γ δ : ℝ → Coord n} {i j : ι} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hγ : ContinuousWithinAt γ s t) (hδ : ContinuousWithinAt δ s t)
    (h : ∀ r ∈ s, γ r ∈ F.dom i ∧ δ r ∈ F.dom j ∧ F.chart i (γ r) = F.chart j (δ r)) :
    ContinuousWithinAt (fun r => F.trans i j (γ r) (δ r)) s t := by
  obtain ⟨hi, hj, he⟩ := h t ht
  obtain ⟨ψ, f, -, hf, -, -, hev⟩ := F.exists_change i j _ hi _ hj he
  refine (hf.continuousAt.comp_continuousWithinAt hγ).congr_of_eventuallyEq ?_
    (hev.self_of_nhds hi hj he).2
  filter_upwards [self_mem_nhdsWithin,
    (hγ.tendsto.prodMk_nhds hδ.tendsto).eventually hev] with r hr hr'
  exact (hr' (h r hr).1 (h r hr).2.1 (h r hr).2.2).2

/-- **The derivative of the change of frames along a curve.** -/
theorem hasDerivAt_trans (hα : F.IsPotential α) {γ δ : ℝ → Coord n} {i j : ι} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hδ : ContinuousAt δ t)
    (h : ∀ᶠ r in 𝓝 t, γ r ∈ F.dom i ∧ δ r ∈ F.dom j ∧ F.chart i (γ r) = F.chart j (δ r)) :
    HasDerivAt (fun r => F.trans i j (γ r) (δ r))
      (F.trans i j (γ t) (δ t) * α i (γ t) (deriv γ t) -
        α j (δ t) (deriv δ t) * F.trans i j (γ t) (δ t)) t := by
  obtain ⟨hi, hj, he⟩ := h.self_of_nhds
  obtain ⟨ψ, f, hψ, hf, hψx, hlift, hev⟩ := F.exists_change i j _ hi _ hj he
  have heq : ∀ᶠ r in 𝓝 t, δ r = ψ (γ r) ∧ F.trans i j (γ r) (δ r) = f (γ r) := by
    filter_upwards [h, (hγ.continuousAt.prodMk hδ).eventually hev] with r hr hr'
    exact hr' hr.1 hr.2.1 hr.2.2
  have hh : ∀ᶠ r in 𝓝 (γ t), r ∈ F.dom i → F.trans i j r (ψ r) = f r := by
    have hc : Tendsto (fun r => (r, ψ r)) (𝓝 (γ t)) (𝓝 (γ t, δ t)) := by
      rw [← hψx]
      exact continuousAt_id.prodMk hψ.continuousAt
    filter_upwards [hc.eventually hev, hlift] with r hr hr' hri
    exact (hr hri hr'.1 hr'.2.symm).2
  have hd : HasDerivAt (fun r => f (γ r)) (fderiv ℝ f (γ t) (deriv γ t)) t :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hδd : deriv δ t = fderiv ℝ ψ (γ t) (deriv γ t) := by
    have he' : δ =ᶠ[𝓝 t] fun r => ψ (γ r) := heq.mono fun r hr => hr.1
    rw [he'.deriv_eq]
    exact ((hψ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv
  rw [hα.2.2 i j _ hi _ hj ψ f hψ hf hψx hlift hh, ← hδd, ← heq.self_of_nhds.2] at hd
  exact hd.congr_of_eventuallyEq (heq.mono fun r hr => hr.2)

/-- **The transport in one piece.**  A solution of `v' = -α v` along a lift of the curve gives a
transport in all frames over it. -/
theorem isTransport_piece (hα : F.IsPotential α) {i : ι} {δ : ℝ → Coord n} {v : ℝ → 𝔸}
    (hab : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 δ t ∧ (∀ᶠ r in 𝓝 t, δ r ∈ F.dom i ∧
      F.chart i (δ r) = c r) ∧ HasDerivAt v (-α i (δ t) (deriv δ t) * v t) t) :
    F.IsTransport α c a b fun t k z => F.trans i k (δ t) z * v t := by
  refine ⟨fun t ht j k y hy z hz hjy hkz => ?_, fun a' b' j γ ha hb hγ hl => ?_⟩
  · obtain ⟨hi, hic⟩ := (hab t ht).2.1.self_of_nhds
    simp only
    rw [← mul_assoc, F.trans_comp i j k _ hi y hy z hz (hic.trans hjy.symm)
      (hjy.trans hkz.symm)]
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  have hmem : ∀ r ∈ Icc a' b', δ r ∈ F.dom i ∧ γ r ∈ F.dom j ∧
      F.chart i (δ r) = F.chart j (γ r) := fun r hr =>
    ⟨(hab r (hsub hr)).2.1.self_of_nhds.1, (hl r hr).1,
      (hab r (hsub hr)).2.1.self_of_nhds.2.trans (hl r hr).2.symm⟩
  refine ⟨fun t ht => (F.continuousWithinAt_trans ht
    (hab t (hsub ht)).1.continuousAt.continuousWithinAt (hγ.continuousOn t ht) hmem).mul
      (hab t (hsub ht)).2.2.continuousAt.continuousWithinAt, fun t ht => ?_⟩
  have hγt : ContDiffAt ℝ 1 γ t := hγ.contDiffAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨hδ, hev, hv⟩ := hab t (hsub (Ioo_subset_Icc_self ht))
  refine ((hasDerivAt_trans hα (hδ.differentiableAt (by simp)) hγt.continuousAt ?_).mul
    hv).congr_deriv ?_
  · filter_upwards [hev, Icc_mem_nhds ht.1 ht.2] with r hr hr'
    exact hmem r hr'
  · noncomm_ring

/-- **Constancy along a curve.**  A function of the time whose derivative vanishes along all
short lifts of a smooth curve through the system is constant. -/
theorem eq_of_hasDerivAt_zero_on_lifts {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t)
    {f : ℝ → G}
    (h : ∀ (i : ι) (δ : ℝ → Coord n) (a' b' : ℝ), a ≤ a' → b' ≤ b →
      ContDiffOn ℝ 1 δ (Icc a' b') → (∀ r ∈ Icc a' b', δ r ∈ F.dom i ∧ F.chart i (δ r) = c r) →
        ContinuousOn f (Icc a' b') ∧ ∀ r ∈ Ioo a' b', HasDerivAt f 0 r)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) : f t₁ = f t₂ := by
  have key : ∀ t ∈ Icc a b, ContinuousWithinAt f (Icc a b) t ∧
      (t ∈ Ioo a b → HasDerivAt f 0 t) := fun t ht => by
    obtain ⟨i, x, hx, hix⟩ := hcov t ht
    obtain ⟨V, τ, -, hxV, hVd, himo, hτ, hτs⟩ := F.exists_inverse i x hx
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((himo.preimage hc.continuous).mem_nhds ⟨x, hxV, hix⟩)
    set a' := max a (t - ε)
    set b' := min b (t + ε)
    have hs : ∀ r ∈ Icc a' b', c r ∈ F.chart i '' V := fun r hr => hball (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [le_max_right a (t - ε), min_le_right b (t + ε), hr.1, hr.2])
    obtain ⟨h₁, h₂⟩ := h i (fun r => τ (c r)) a' b' (le_max_left _ _) (min_le_left _ _)
      (fun r hr => ((contMDiffAt_iff_contDiffAt.1
        ((hτs.contMDiffAt (himo.mem_nhds (hs r hr))).comp r (hc r))).of_le
          (by simp)).contDiffWithinAt)
      fun r hr => by
        obtain ⟨z, hz, hzr⟩ := hs r hr
        rw [← hzr, hτ z hz]
        exact ⟨hVd hz, rfl⟩
    refine ⟨(h₁ t ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t hε)) ?_),
      fun ht' => h₂ t ⟨max_lt ht'.1 (by linarith), lt_min ht'.2 (by linarith)⟩⟩
    rintro r ⟨hr, hr'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr'
    exact ⟨max_le hr.1 (by linarith), le_min hr.2 (by linarith)⟩
  rcases (ht₁.1.trans ht₁.2).eq_or_lt with e | e
  · rw [show t₁ = t₂ by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]]
  have hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t := fun t ht => (key t (Ioo_subset_Icc_self ht)).2 ht
  obtain ⟨k, hk⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (isPreconnected_Ioo (a := a) (b := b))
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) fun r hr => (hd r hr).deriv
  have := (show EqOn f (fun _ => k) (Ioo a b) from hk).of_subset_closure
    (fun t ht => (key t ht).1) continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo e.ne])
  rw [this ht₁, this ht₂]

namespace IsTransport

variable {u u' : ℝ → ι → Coord n → 𝔸}

/-- A transport times a constant on the right is a transport. -/
theorem mul_const (hu : F.IsTransport α c a b u) (g : 𝔸) :
    F.IsTransport α c a b fun t k z => u t k z * g :=
  ⟨fun t ht j k y hy z hz h h' => by simp [hu.1 t ht j k y hy z hz h h', mul_assoc],
    fun a' b' j γ ha hb hγ hl =>
      ⟨(hu.2 a' b' j γ ha hb hγ hl).1.mul continuousOn_const, fun t ht =>
        (((hu.2 a' b' j γ ha hb hγ hl).2 t ht).mul_const g).congr_deriv (mul_assoc _ _ _)⟩⟩

/-- A transport restricts to shorter intervals. -/
theorem mono {a' b' : ℝ} (hu : F.IsTransport α c a b u) (ha : a ≤ a') (hb : b' ≤ b) :
    F.IsTransport α c a' b' u :=
  ⟨fun t ht => hu.1 t (Icc_subset_Icc ha hb ht), fun a'' b'' j γ h h' =>
    hu.2 a'' b'' j γ (ha.trans h) (h'.trans hb)⟩

/-- A transport changed off the frames over the curve is a transport. -/
theorem congr (hu : F.IsTransport α c a b u)
    (h : ∀ t ∈ Icc a b, ∀ i, ∀ x ∈ F.dom i, F.chart i x = c t → u' t i x = u t i x) :
    F.IsTransport α c a b u' := by
  refine ⟨fun t ht j k y hy z hz hj hk => ?_, fun a' b' j γ ha hb hγ hl => ?_⟩
  · rw [h t ht k z hz hk, h t ht j y hy hj]
    exact hu.1 t ht j k y hy z hz hj hk
  · have he : EqOn (fun s => u' s j (γ s)) (fun s => u s j (γ s)) (Icc a' b') := fun s hs =>
      h s (Icc_subset_Icc ha hb hs) j _ (hl s hs).1 (hl s hs).2
    refine ⟨(hu.2 a' b' j γ ha hb hγ hl).1.congr he, fun t ht => ?_⟩
    have het : u' t j (γ t) = u t j (γ t) := he (Ioo_subset_Icc_self ht)
    rw [het]
    exact ((hu.2 a' b' j γ ha hb hγ hl).2 t ht).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) he)

/-- **Overlapping transports join.** -/
theorem union {a₂ b₁ : ℝ} (h₁ : F.IsTransport α c a b₁ u) (h₂ : F.IsTransport α c a₂ b u)
    (hab : a₂ < b₁) : F.IsTransport α c a b u := by
  refine ⟨fun t ht => ?_, fun a' b' j γ ha' hb' hγ hl => ?_⟩
  · rcases le_or_gt t b₁ with h | h
    · exact h₁.1 t ⟨ht.1, h⟩
    · exact h₂.1 t ⟨hab.le.trans h.le, ht.2⟩
  have r₁ := h₁.2 a' (min b' b₁) j γ ha' (min_le_right _ _)
    (hγ.mono (Icc_subset_Icc le_rfl (min_le_left _ _))) fun t ht =>
      hl t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have r₂ := h₂.2 (max a' a₂) b' j γ (le_max_right _ _) hb'
    (hγ.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)) fun t ht =>
      hl t ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  refine ⟨(r₁.1.union_of_isClosed r₂.1 isClosed_Icc isClosed_Icc).mono fun t ht => ?_,
    fun t ht => ?_⟩
  · rcases le_or_gt t b₁ with h | h
    · exact Or.inl ⟨ht.1, le_min ht.2 h⟩
    · exact Or.inr ⟨max_le ht.1 (hab.le.trans h.le), ht.2⟩
  · rcases lt_or_ge t b₁ with h | h
    · exact r₁.2 t ⟨ht.1, lt_min ht.2 h⟩
    · exact r₂.2 t ⟨max_lt ht.1 (hab.trans_le h), ht.2⟩

variable [ContinuousStar 𝔸] [StarModule ℝ 𝔸]

/-- **The pairing of two transports is constant.** -/
theorem star_mul_eq (hu : F.IsTransport α c a b u) (hu' : F.IsTransport α c a b u')
    (hα : F.IsPotential α) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) {i₁ i₂ : ι} {x₁ x₂ : Coord n}
    (hx₁ : x₁ ∈ F.dom i₁) (hx₂ : x₂ ∈ F.dom i₂) (h₁ : F.chart i₁ x₁ = c t₁)
    (h₂ : F.chart i₂ x₂ = c t₂) :
    star (u t₁ i₁ x₁) * u' t₁ i₁ x₁ = star (u t₂ i₂ x₂) * u' t₂ i₂ x₂ := by
  classical
  set f : ℝ → 𝔸 := fun t => if h : ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t then
    star (u t h.choose h.choose_spec.choose) * u' t h.choose h.choose_spec.choose else 0
  have hf : ∀ t ∈ Icc a b, ∀ i, ∀ x ∈ F.dom i, F.chart i x = c t →
      f t = star (u t i x) * u' t i x := fun t ht i x hx hix => by
    have h : ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t := ⟨i, x, hx, hix⟩
    obtain ⟨hy, hjy⟩ := h.choose_spec.choose_spec
    simp only [f, dif_pos h]
    rw [hu.1 t ht i h.choose x hx _ hy hix hjy, hu'.1 t ht i h.choose x hx _ hy hix hjy,
      star_mul, mul_assoc, ← mul_assoc (star (F.trans i h.choose x _)),
      F.star_mul_trans i h.choose x hx _ hy (hix.trans hjy.symm), one_mul]
  rw [← hf t₁ ht₁ i₁ x₁ hx₁ h₁, ← hf t₂ ht₂ i₂ x₂ hx₂ h₂]
  refine eq_of_hasDerivAt_zero_on_lifts hc hcov (fun i δ a' b' ha hb hδ hl => ?_) ht₁ ht₂
  obtain ⟨c₁, d₁⟩ := hu.2 a' b' i δ ha hb hδ hl
  obtain ⟨c₂, d₂⟩ := hu'.2 a' b' i δ ha hb hδ hl
  have he : EqOn f (fun r => star (u r i (δ r)) * u' r i (δ r)) (Icc a' b') := fun r hr =>
    hf r (Icc_subset_Icc ha hb hr) i _ (hl r hr).1 (hl r hr).2
  refine ⟨(c₁.star.mul c₂).congr he, fun r hr => ?_⟩
  refine (((d₁ r hr).star.mul (d₂ r hr)).congr_deriv ?_).congr_of_eventuallyEq
    (eventually_of_mem (Icc_mem_nhds hr.1 hr.2) he)
  rw [star_mul, star_neg, hα.2.1 i _ (hl r (Ioo_subset_Icc_self hr)).1, neg_neg, mul_assoc,
    neg_mul, mul_neg, add_neg_cancel]

variable [FiniteDimensional ℝ 𝔸]

/-- **Two transports differ by a constant factor**, if the first is unitary at one time. -/
theorem eq_mul (hu : F.IsTransport α c a b u) (hu' : F.IsTransport α c a b u')
    (hα : F.IsPotential α) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) {i₀ i : ι} {x₀ x : Coord n} (hx₀ : x₀ ∈ F.dom i₀)
    (hx : x ∈ F.dom i) (h₀ : F.chart i₀ x₀ = c t₀) (h : F.chart i x = c t)
    (hone : star (u t₀ i₀ x₀) * u t₀ i₀ x₀ = 1) :
    u' t i x = u t i x * (star (u t₀ i₀ x₀) * u' t₀ i₀ x₀) := by
  have h1 : star (u t i x) * u t i x = 1 :=
    (hu.star_mul_eq hu hα hc hcov ht ht₀ hx hx₀ h h₀).trans hone
  rw [← hu.star_mul_eq hu' hα hc hcov ht ht₀ hx hx₀ h h₀, ← mul_assoc]
  have : IsArtinianRing 𝔸 := IsArtinianRing.of_finite ℝ 𝔸
  rw [mul_eq_one_comm.1 h1, one_mul]

end IsTransport

end FrameSystem

end GaugeAnalysis

end
