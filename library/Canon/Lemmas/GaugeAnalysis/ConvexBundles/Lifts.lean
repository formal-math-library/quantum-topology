/-
Changes of charts of a bifold near a point.
-/
import Canon.Lemmas.FurtherTheorems.DottedFoams.RegularPart
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange

/-!
# Changes of charts of a bifold

Two changes of charts differ near a point by a sign change, so every change of charts has an inverse
near each point.

## Main results

* `InstantonWeb.BifoldAtlas.IsLift.exists_eventuallyEq_signAct`: two changes of charts.
* `InstantonWeb.BifoldAtlas.IsLift.exists_inverse`: the inverse.
* `InstantonWeb.exists_contDiffOn_of_isFree`: functions that extend smoothly from the free points.
-/

open scoped Manifold ContDiff Topology
open Set Filter GaugeAnalysis FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

variable {n : ℕ}

/-- A function that extends smoothly from the free points near each point of an open set does so on
the set. -/
theorem exists_contDiffOn_of_isFree {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Finset (Fin n)} {U : Set (Coord n)} {f : Coord n → F}
    (hf : ∀ r ∈ U, ∃ h, ContDiffAt ℝ ∞ h r ∧ ∀ᶠ q in 𝓝 r, IsFree T q → h q = f q) :
    ∃ h, ContDiffOn ℝ ∞ h U ∧ ∀ r ∈ U, IsFree T r → h r = f r := by
  have key : ∀ r ∈ U, ∀ h, ContDiffAt ℝ ∞ h r → (∀ᶠ q in 𝓝 r, IsFree T q → h q = f q) →
      ∀ᶠ q in 𝓝 r, extendFrom {q | IsFree T q} f q = h q := fun r _ h hh he => by
    filter_upwards [(hh.of_le (m := 1) (by simp)).eventually (by simp), he.eventually_nhds]
      with q hq hq'
    refine extendFrom_eq (BifoldConnection.dense_setOf_isFree T q)
      ((hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [nhdsWithin_le_nhds hq', self_mem_nhdsWithin] with z hz hzf using hz hzf
  refine ⟨extendFrom {q | IsFree T q} f, fun r hr => ?_, fun r hr hrf => ?_⟩
  · obtain ⟨h, hh, he⟩ := hf r hr
    exact (hh.congr_of_eventuallyEq (key r hr h hh he)).contDiffWithinAt
  · obtain ⟨h, hh, he⟩ := hf r hr
    exact (key r hr h hh he).self_of_nhds.trans (he.self_of_nhds hrf)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {i j l : A.Index}
  {U V : Set (Coord n)} {ψ φ : Coord n → Coord n} {r : Coord n}

namespace BifoldAtlas.IsLift

/-- Changes of charts one after the other. -/
theorem comp (hφ : A.IsLift j l V φ) (hψ : A.IsLift i j U ψ) :
    A.IsLift i l (U ∩ ψ ⁻¹' V) (φ ∘ ψ) :=
  ⟨hψ.2.2.2.1.continuousOn.isOpen_inter_preimage hψ.1 hφ.1, inter_subset_left.trans hψ.2.1,
    fun _ hr => hφ.2.2.1 hr.2, hφ.2.2.2.1.comp (hψ.2.2.2.1.mono inter_subset_left) fun _ hr => hr.2,
    fun r hr => (hφ.2.2.2.2 _ hr.2).trans (hψ.2.2.2.2 r hr.1)⟩

/-- A change of charts on a smaller open set. -/
theorem mono (hψ : A.IsLift i j U ψ) (hV : IsOpen V) (hVU : V ⊆ U) : A.IsLift i j V ψ :=
  ⟨hV, hVU.trans hψ.2.1, hψ.2.2.1.mono hVU Subset.rfl, hψ.2.2.2.1.mono hVU,
    fun r hr => hψ.2.2.2.2 r (hVU hr)⟩

theorem continuousAt (hψ : A.IsLift i j U ψ) (hr : r ∈ U) : ContinuousAt ψ r :=
  hψ.2.2.2.1.continuousOn.continuousAt (hψ.1.mem_nhds hr)

/-- **Two changes of charts differ by a sign change** near each point. -/
theorem exists_eventuallyEq_signAct (hψ : A.IsLift i j U ψ) (hφ : A.IsLift i j V φ) (hr : r ∈ U)
    (hr' : r ∈ V) : ∃ s ∈ signGroup (A.axes j), φ =ᶠ[𝓝 r] fun q => signAct s (ψ q) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hψ.1.inter hφ.1) r ⟨hr, hr'⟩
  set B := Metric.ball r ε with hB
  have hBo : IsOpen B := Metric.isOpen_ball
  obtain ⟨q₀, hq₀, hf₀⟩ := (BifoldConnection.dense_setOf_isFree (A.axes i)).inter_open_nonempty B
    hBo ⟨r, Metric.mem_ball_self hε⟩
  obtain ⟨s, hs, he⟩ := (A.chart_eq_iff j _ (hψ.2.2.1 (hεU hq₀).1) _ (hφ.2.2.1 (hεU hq₀).2)).1
    ((hψ.2.2.2.2 q₀ (hεU hq₀).1).trans (hφ.2.2.2.2 q₀ (hεU hq₀).2).symm)
  have hsψ : A.IsLift i j U fun q => signAct s (ψ q) :=
    ((isLift_signAct j hs).comp hψ).mono hψ.1 fun q hq => ⟨hq, hψ.2.2.1 hq⟩
  have hcs := hsψ.2.2.2.1.continuousOn.mono fun q (hq : q ∈ B) => (hεU hq).1
  have hcφ := hφ.2.2.2.1.continuousOn.mono fun q (hq : q ∈ B) => (hεU hq).2
  let K : Set (Coord n) := {q | φ q = signAct s (ψ q)}
  have hK : ∀ q ∈ B, IsFree (A.axes i) q → q ∈ K → q ∈ interior K := fun q hq hf h =>
    mem_interior_iff_mem_nhds.2 (eventuallyEq_of_isFree hφ hsψ (hεU hq).2 (hεU hq).1 hf h)
  have hv : IsOpen (B ∩ Kᶜ) := isOpen_iff_mem_nhds.2 fun q hq => inter_mem (hBo.mem_nhds hq.1) <|
    ((hcφ.continuousAt (hBo.mem_nhds hq.1)).ne_iff_eventually_ne
      (hcs.continuousAt (hBo.mem_nhds hq.1))).1 hq.2
  have hpre : IsPreconnected (B ∩ {q | IsFree (A.axes i) q}) :=
    FurtherTheorems.DottedFoams.isPreconnected_inter_isFree hBo (convex_ball r ε)
  have hsub : B ∩ {q | IsFree (A.axes i) q} ⊆ interior K :=
    hpre.subset_left_of_subset_union isOpen_interior hv
      (disjoint_left.2 fun q hq hq' => hq'.2 (interior_subset hq))
      (fun q hq => (em (q ∈ K)).imp (hK q hq.1 hq.2) fun h => ⟨hq.1, h⟩)
      ⟨q₀, ⟨hq₀, hf₀⟩, hK q₀ hq₀ hf₀ he⟩
  refine ⟨s, hs, ?_⟩
  filter_upwards [hBo.mem_nhds (Metric.mem_ball_self hε)] with q hq
  exact eqOn_of_isFree hBo hcφ hcs (fun q hq hf => (interior_subset (hsub ⟨hq, hf⟩) : q ∈ K)) hq

/-- The identity is a change of charts. -/
theorem refl (i : A.Index) : A.IsLift i i (A.domain i) id :=
  ⟨A.isOpen_domain i, Subset.rfl, mapsTo_id _, contDiffOn_id, fun _ _ => rfl⟩

/-- **A change of charts has an inverse** near each point. -/
theorem exists_inverse (hψ : A.IsLift i j U ψ) (hr : r ∈ U) : ∃ (V : Set (Coord n))
    (φ : Coord n → Coord n), A.IsLift j i V φ ∧ ψ r ∈ V ∧ φ (ψ r) = r ∧
      (∀ y ∈ V, φ y ∈ U ∧ ψ (φ y) = y) ∧ ∀ᶠ q in 𝓝 r, φ (ψ q) = q := by
  obtain ⟨V₀, φ₀, hV₀, hrV, hVd, hφr, hφm, hφs, hφc⟩ := A.exists_lift j i (ψ r) (hψ.2.2.1 hr) r
    (hψ.2.1 hr) (hψ.2.2.2.2 r hr)
  have hφ₀ : A.IsLift j i V₀ φ₀ := ⟨hV₀, hVd, hφm, hφs, hφc⟩
  obtain ⟨s, hs, he⟩ := (hφ₀.comp hψ).exists_eventuallyEq_signAct (IsLift.refl i) ⟨hr, hrV⟩
    (hψ.2.1 hr)
  have hφ : A.IsLift j i V₀ fun y => signAct s (φ₀ y) :=
    ((isLift_signAct i hs).comp hφ₀).mono hV₀ fun y hy => ⟨hy, hφm hy⟩
  have hφψ : ∀ᶠ q in 𝓝 r, signAct s (φ₀ (ψ q)) = q := he.mono fun q hq => hq.symm
  have hφr' : signAct s (φ₀ (ψ r)) = r := hφψ.self_of_nhds
  have hrU : signAct s (φ₀ (ψ r)) ∈ U := by rwa [hφr']
  obtain ⟨t, ht, he'⟩ := (IsLift.refl j).exists_eventuallyEq_signAct (hψ.comp hφ) (hψ.2.2.1 hr)
    ⟨hrV, hrU⟩
  have ht1 : t = 1 := by
    have h1 : ∀ᶠ q in 𝓝 r, ψ q = signAct t (ψ q) := by
      filter_upwards [hφψ, (hψ.continuousAt hr).eventually he'] with q hq hq'
      simpa [hq] using hq'
    obtain ⟨q, hqf, hq, hqU⟩ := (BifoldConnection.dense_setOf_isFree (A.axes i)).inter_nhds_nonempty
      (inter_mem h1 (hψ.1.mem_nhds hr))
    exact (isFree_iff_of_isLift hψ hqU).2 hqf t ht hq.symm
  obtain ⟨W, hW, hWo, hrW⟩ := mem_nhds_iff.1 (he'.and ((hψ.comp hφ).1.mem_nhds ⟨hrV, hrU⟩))
  refine ⟨W, _, hφ.mono hWo fun y hy => (hW hy).2.1, hrW, hφr', fun y hy => ⟨(hW hy).2.2, ?_⟩, hφψ⟩
  refine (hW hy).1.trans ?_
  rw [ht1]
  exact FlatModel.signAct_one y

/-- Sign changes which agree after a change of charts are equal. -/
theorem eq_of_eventuallyEq (hψ : A.IsLift i j U ψ) (hr : r ∈ U) {s t : Fin n → ℤˣ}
    (hs : s ∈ signGroup (A.axes j)) (ht : t ∈ signGroup (A.axes j))
    (h : ∀ᶠ q in 𝓝 r, signAct s (ψ q) = signAct t (ψ q)) : s = t := by
  obtain ⟨q, hqf, hq, hqU⟩ := (BifoldConnection.dense_setOf_isFree (A.axes i)).inter_nhds_nonempty
    (inter_mem h (hψ.1.mem_nhds hr))
  exact eq_of_signAct_eq ht hs ((isFree_iff_of_isLift hψ hqU).2 hqf) hq

/-- A change of charts carries the stabiliser of a point into that of its image. -/
theorem exists_signAct_comp (hψ : A.IsLift i j U ψ) (hr : r ∈ U) {s : Fin n → ℤˣ}
    (hs : s ∈ signGroup (A.axes i)) (hsr : signAct s r = r) : ∃ t ∈ signGroup (A.axes j),
      signAct t (ψ r) = ψ r ∧ ∀ᶠ q in 𝓝 r, ψ (signAct s q) = signAct t (ψ q) := by
  have hrU : r ∈ A.domain i ∩ signAct s ⁻¹' U := ⟨hψ.2.1 hr, by rwa [mem_preimage, hsr]⟩
  obtain ⟨t, ht, he⟩ := hψ.exists_eventuallyEq_signAct (hψ.comp (isLift_signAct i hs)) hr hrU
  exact ⟨t, ht, (he.self_of_nhds.symm.trans (congrArg ψ hsr)), he⟩

/-- Every sign change in the stabiliser of the image of a point comes from one of the point. -/
theorem exists_signAct_of_comp (hψ : A.IsLift i j U ψ) (hr : r ∈ U) {t : Fin n → ℤˣ}
    (ht : t ∈ signGroup (A.axes j)) (htr : signAct t (ψ r) = ψ r) : ∃ s ∈ signGroup (A.axes i),
      signAct s r = r ∧ ∀ᶠ q in 𝓝 r, ψ (signAct s q) = signAct t (ψ q) := by
  obtain ⟨V, χ, hχ, hrV, hχr, hV, hχψ⟩ := hψ.exists_inverse hr
  obtain ⟨s, hs, hsr, he⟩ := hχ.exists_signAct_comp hrV ht htr
  rw [hχr] at hsr
  refine ⟨s, hs, hsr, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 r, signAct t (ψ q) ∈ V := by
    have hc : ContinuousAt (fun q => signAct t (ψ q)) r :=
      (continuous_signAct t).continuousAt.comp (hψ.continuousAt hr)
    exact hc.eventually (hχ.1.mem_nhds (show signAct t (ψ r) ∈ V by rwa [htr]))
  filter_upwards [h1, hχψ, (hψ.continuousAt hr).eventually he] with q hq hq1 hq2
  rw [hq1] at hq2
  rw [← hq2, (hV _ hq).2]

/-- Sign changes which fix a point and agree before a change of charts are equal. -/
theorem eq_of_comp_eventuallyEq (hψ : A.IsLift i j U ψ) (hr : r ∈ U) {s t : Fin n → ℤˣ}
    (hs : s ∈ signGroup (A.axes i)) (ht : t ∈ signGroup (A.axes i)) (hsr : signAct s r = r)
    (htr : signAct t r = r) (h : ∀ᶠ q in 𝓝 r, ψ (signAct s q) = ψ (signAct t q)) : s = t := by
  obtain ⟨V, χ, hχ, hrV, hχr, hV, hχψ⟩ := hψ.exists_inverse hr
  have hc : ∀ u, signAct u r = r → ∀ᶠ q in 𝓝 r, χ (ψ (signAct u q)) = signAct u q := fun u hu =>
    (continuous_signAct u).continuousAt.eventually (hu.symm ▸ hχψ)
  refine (IsLift.refl i).eq_of_eventuallyEq (hψ.2.1 hr) hs ht ?_
  filter_upwards [h, hc s hsr, hc t htr] with q hq hq1 hq2
  rw [id, ← hq1, ← hq2, hq]

end BifoldAtlas.IsLift

end InstantonWeb
