/-
Changes of frames of a bifold bundle, also at the singular points.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Stabiliser
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance

/-!
# Changes of frames at singular points

Along a change of charts the changes of frames of a bifold bundle extend smoothly to the singular
points.  As the free points are dense, the extension is unique, it consists of rotations, and the
laws of sections, one-forms and connections hold for it at all points.

## Main definitions

* `FurtherProofs.Orbifold.Official.IsFrameChange`: the extension along a change of charts.

## Main results

* `FurtherProofs.Orbifold.Official.IsFrameChange.trans`: composites.
* `FurtherProofs.Orbifold.Official.IsFrameChange.mul_zeroForm`,
  `FurtherProofs.Orbifold.Official.IsFrameChange.mul_oneForm`,
  `FurtherProofs.Orbifold.Official.IsFrameChange.mul_connection`: the laws.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The map `h` is the change of frames along the change of charts `ψ`, also at singular points. -/
structure IsFrameChange (P : BifoldBundle A) (i j : A.Index) (U : Set (Coord n))
    (ψ : Coord n → Coord n) (h : Coord n → End3) : Prop where
  isLift : A.IsLift i j U ψ
  contDiffOn : ContDiffOn ℝ ∞ h U
  apply_eq {r : Coord n} : r ∈ U → IsFree (A.axes i) r → h r = P.transition i j r (ψ r)

theorem exists_isFrameChange (P : BifoldBundle A) {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hl : A.IsLift i j U ψ) : ∃ h, IsFrameChange P i j U ψ h :=
  (P.exists_extension i j U ψ hl).imp fun _ h => ⟨hl, h.1, h.2 _⟩

/-- A change of frames to each point of another chart over the same point. -/
theorem exists_isFrameChange_point (P : BifoldBundle A) {i j : A.Index} {x y : Coord n}
    (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (e : A.chart i x = A.chart j y) :
    ∃ U ψ t, IsFrameChange P i j U ψ t ∧ x ∈ U ∧ ψ x = y := by
  obtain ⟨U, ψ, hU, hxU, hUd, hψ, hm, hs, hp⟩ := A.exists_lift i j x hx y hy e
  obtain ⟨t, ht⟩ := exists_isFrameChange P ⟨hU, hUd, hm, hs, hp⟩
  exact ⟨U, ψ, t, ht, hxU, hψ⟩

/-- Continuous functions on an open set which agree at the free points are equal. -/
theorem eqOn_of_isFree {F : Type*} [TopologicalSpace F] [T2Space F] {T : Finset (Fin n)}
    {U : Set (Coord n)} (hU : IsOpen U) {f g : Coord n → F} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (h : ∀ r ∈ U, IsFree T r → f r = g r) : EqOn f g U :=
  EqOn.of_subset_closure (s := U ∩ {r | IsFree T r}) (fun r hr => h r hr.1 hr.2) hf hg
    inter_subset_left ((dense_setOf_isFree T).open_subset_closure_inter hU)

theorem neBot_isFree (T : Finset (Fin n)) (r : Coord n) : (𝓝[{x | IsFree T x}] r).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (dense_setOf_isFree T r)

/-- A change of charts carries free points to free points. -/
theorem isFree_iff_of_isLift {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hl : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) :
    IsFree (A.axes j) (ψ r) ↔ IsFree (A.axes i) r := by
  rw [← not_iff_not, ← A.chart_mem_iff j _ (hl.2.2.1 hr), ← A.chart_mem_iff i _ (hl.2.1 hr),
    hl.2.2.2.2 r hr]

/-- Changes of charts which agree at a free point agree near it. -/
theorem eventuallyEq_of_isFree {i j : A.Index} {U V : Set (Coord n)} {ψ φ : Coord n → Coord n}
    (hψ : A.IsLift i j U ψ) (hφ : A.IsLift i j V φ) {r : Coord n} (hr : r ∈ U) (hr' : r ∈ V)
    (hf : IsFree (A.axes i) r) (e : ψ r = φ r) : ψ =ᶠ[𝓝 r] φ := by
  have h1 := hψ.2.2.2.1.continuousOn.continuousAt (hψ.1.mem_nhds hr)
  have h2 := hφ.2.2.2.1.continuousOn.continuousAt (hφ.1.mem_nhds hr')
  have h3 : ∀ᶠ q in 𝓝 r, ∀ s, s ∈ signGroup (A.axes j) → φ q = signAct s (ψ q) → s = 1 := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : s ∈ signGroup (A.axes j) ∧ s ≠ 1
    · have h4 : φ r ≠ signAct s (ψ r) := fun h =>
        hs.2 ((isFree_iff_of_isLift hψ hr).2 hf s hs.1 (h.symm.trans e.symm))
      filter_upwards [(h2.ne_iff_eventually_ne ((contDiff_signAct s).continuous.continuousAt.comp
        h1)).1 h4] with q hq _ h using absurd h hq
    · exact .of_forall fun q hs' _ => by_contra fun h => hs ⟨hs', h⟩
  filter_upwards [h3, hψ.1.mem_nhds hr, hφ.1.mem_nhds hr'] with q hq hqU hqV
  obtain ⟨s, hs, he⟩ := (A.chart_eq_iff j _ (hψ.2.2.1 hqU) _ (hφ.2.2.1 hqV)).1
    ((hψ.2.2.2.2 q hqU).trans (hφ.2.2.2.2 q hqV).symm)
  rw [he, hq s hs he]
  ext k
  simp [signAct]

namespace IsFrameChange

variable {P : BifoldBundle A} {i j l : A.Index} {U V : Set (Coord n)} {ψ φ : Coord n → Coord n}
  {h k : Coord n → End3} {r : Coord n}

theorem contDiffAt (H : IsFrameChange P i j U ψ h) (hr : r ∈ U) : ContDiffAt ℝ ∞ ψ r :=
  H.isLift.2.2.2.1.contDiffAt (H.isLift.1.mem_nhds hr)

theorem isRotation (H : IsFrameChange P i j U ψ h) (hr : r ∈ U) : IsRotation (h r) := by
  have h1 (r) (hr : r ∈ U) (hf : IsFree (A.axes i) r) : IsRotation (h r) :=
    H.apply_eq hr hf ▸ isRotation_lift P H.isLift hr hf
  have h2 := H.contDiffOn.continuousOn
  exact ⟨eqOn_of_isFree H.isLift.1 ((contDiff_star.continuous.comp_continuousOn h2).mul h2)
    continuousOn_const (fun r hr hf => (h1 r hr hf).1) hr,
      eqOn_of_isFree H.isLift.1 (ContinuousLinearMap.continuous_det.comp_continuousOn h2)
        continuousOn_const (fun r hr hf => (h1 r hr hf).2) hr⟩

theorem mono (H : IsFrameChange P i j U ψ h) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsFrameChange P i j V ψ h where
  isLift := ⟨hV, hVU.trans H.isLift.2.1, H.isLift.2.2.1.mono hVU Subset.rfl,
    H.isLift.2.2.2.1.mono hVU, fun r hr => H.isLift.2.2.2.2 r (hVU hr)⟩
  contDiffOn := H.contDiffOn.mono hVU
  apply_eq hr := H.apply_eq (hVU hr)

/-- **Composites.** -/
theorem trans (H : IsFrameChange P i j U ψ h) (K : IsFrameChange P j l V φ k) :
    IsFrameChange P i l (U ∩ ψ ⁻¹' V) (φ ∘ ψ) fun r => k (ψ r) * h r where
  isLift := ⟨H.isLift.2.2.2.1.continuousOn.isOpen_inter_preimage H.isLift.1 K.isLift.1,
    inter_subset_left.trans H.isLift.2.1, fun _ hr => K.isLift.2.2.1 hr.2,
    K.isLift.2.2.2.1.comp (H.isLift.2.2.2.1.mono inter_subset_left) fun _ hr => hr.2,
    fun r hr => (K.isLift.2.2.2.2 _ hr.2).trans (H.isLift.2.2.2.2 r hr.1)⟩
  contDiffOn := (K.contDiffOn.comp (H.isLift.2.2.2.1.mono inter_subset_left)
    fun _ hr => hr.2).clm_comp (H.contDiffOn.mono inter_subset_left)
  apply_eq {r} hr hf := by
    have h1 := (isFree_iff_of_isLift H.isLift hr.1).2 hf
    rw [H.apply_eq hr.1 hf, K.apply_eq hr.2 h1]
    exact P.transition_comp _ _ _ _ _ _ ⟨H.isLift.2.1 hr.1, hf⟩ ⟨H.isLift.2.2.1 hr.1, h1⟩
      ⟨K.isLift.2.2.1 hr.2, (isFree_iff_of_isLift K.isLift hr.2).2 h1⟩
      (H.isLift.2.2.2.2 r hr.1).symm (K.isLift.2.2.2.2 _ hr.2).symm

/-- The change of frames is the limit of the changes at free points. -/
theorem tendsto (H : IsFrameChange P i j U ψ h) (hr : r ∈ U) :
    Tendsto (fun x => P.transition i j x (ψ x)) (𝓝[{x | IsFree (A.axes i) x}] r) (𝓝 (h r)) := by
  have h1 := H.isLift.1.mem_nhds hr
  refine ((H.contDiffOn.continuousOn.continuousAt h1).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx hf using H.apply_eq hx hf

/-- Changes of frames along changes of charts which agree near a point agree there. -/
theorem eq_of_eventuallyEq (H : IsFrameChange P i j U ψ h) (K : IsFrameChange P i j V φ k)
    (hr : r ∈ U) (hr' : r ∈ V) (e : ψ =ᶠ[𝓝 r] φ) : h r = k r := by
  have := neBot_isFree (A.axes i) r
  refine tendsto_nhds_unique ((H.tendsto hr).congr' ?_) (K.tendsto hr')
  filter_upwards [nhdsWithin_le_nhds e] with x hx
  rw [hx]

/-- **The law of a section.** -/
theorem mul_zeroForm (H : IsFrameChange P i j U ψ h) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (hr : r ∈ U) : γ j (ψ r) * h r = h r * γ i r := by
  have h1 := H.contDiffOn.continuousOn
  refine eqOn_of_isFree (T := A.axes i) H.isLift.1 (((hγ.1 j).continuousOn.comp
    H.isLift.2.2.2.1.continuousOn H.isLift.2.2.1).mul h1) (h1.mul ((hγ.1 i).continuousOn.mono
      H.isLift.2.1)) (fun x hx hf => ?_) hr
  show γ j (ψ x) * h x = h x * γ i x
  rw [H.apply_eq hx hf]
  exact hγ.2.2.2 i j U ψ H.isLift x hx hf

/-- A one-form in a chart, carried along a change of charts. -/
private theorem continuousOn_sum (H : IsFrameChange P i j U ψ h) {b : FrameOneForm A}
    (hb : ∀ i μ, ContDiffOn ℝ ∞ (fun x => b i x μ) (A.domain i)) (μ : Fin n) :
    ContinuousOn (fun x => (∑ ν, jacobian ψ x ν μ • b j (ψ x) ν) * h x) U :=
  (continuousOn_finsetSum _ fun ν _ => ContinuousOn.smul
    (fun _ hx => (contDiffAt_jacobian (H.contDiffAt hx) ν μ).continuousAt.continuousWithinAt)
      ((hb j ν).continuousOn.comp H.isLift.2.2.2.1.continuousOn H.isLift.2.2.1)).mul
        H.contDiffOn.continuousOn

/-- **The law of a one-form.** -/
theorem mul_oneForm (H : IsFrameChange P i j U ψ h) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hr : r ∈ U) (μ : Fin n) : (∑ ν, jacobian ψ r ν μ • b j (ψ r) ν) * h r = h r * b i r μ := by
  refine eqOn_of_isFree (T := A.axes i) H.isLift.1 (H.continuousOn_sum hb.1 μ)
    (H.contDiffOn.continuousOn.mul ((hb.1 i μ).continuousOn.mono H.isLift.2.1))
      (fun x hx hf => ?_) hr
  show _ = h x * b i x μ
  rw [H.apply_eq hx hf]
  exact hb.2.2.2 i j U ψ H.isLift x hx hf μ

/-- **The law of a connection.** -/
theorem mul_connection (H : IsFrameChange P i j U ψ h) {B : FrameOneForm A}
    (hB : P.IsConnection B) (hr : r ∈ U) (μ : Fin n) :
    (∑ ν, jacobian ψ r ν μ • B j (ψ r) ν) * h r = h r * B i r μ - pderiv μ h r := by
  refine eqOn_of_isFree (T := A.axes i) H.isLift.1 (H.continuousOn_sum hB.1 μ)
    ((H.contDiffOn.continuousOn.mul ((hB.1 i μ).continuousOn.mono H.isLift.2.1)).sub
      ((H.contDiffOn.continuousOn_fderiv_of_isOpen H.isLift.1 (by simp)).clm_apply
        continuousOn_const)) (fun x hx hf => ?_) hr
  have h1 := (isOpen_setOf_isFree (A.axes i)).mem_nhds hf
  refine connection_law hB H.isLift ?_ μ
  filter_upwards [H.isLift.1.mem_nhds hx, h1] with y hy hf using ⟨hy, hf, H.apply_eq hy hf⟩

end IsFrameChange

end FurtherProofs.Orbifold.Official
