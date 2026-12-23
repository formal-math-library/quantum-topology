/-
Pushing closed transversals of continuously differentiable foliations along the leaves.
-/
import Canon.Lemmas.FurtherNotions.Taut.Crossing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pushing a transversal along the leaves

* `FurtherNotions.push φ m γ`: the curve `γ` with its coordinate along the leaves in the chart `φ`
  changed by `m`.
* `FurtherNotions.IsPushable.crossesAt` and `FurtherNotions.IsPushable.push_mem_leaf`: the new curve still
  crosses the leaves everywhere with a speed other than zero, and each of its points is on the leaf
  of the old one.
* `FurtherNotions.exists_through`: a closed transversal can be moved along the leaves to pass through
  any point of a leaf that it meets.
-/

namespace FurtherNotions

open Set Filter Topology.Pseudogroup
open scoped _root_.Manifold _root_.Topology ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {V H : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H M]
  {F : CodimensionFoliation n 1 M}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
  {m : ℝ → EuclideanSpace ℝ (Fin (n - 1))} {γ : ℝ → M} {t : ℝ}

open Classical in
/-- The curve `γ`, with its coordinate along the leaves in the chart `φ` changed by `m`. -/
noncomputable def push
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)))
    (m : ℝ → EuclideanSpace ℝ (Fin (n - 1))) (γ : ℝ → M) (t : ℝ) : M :=
  if m t = 0 then γ t else φ.symm ((φ (γ t)).1 + m t, (φ (γ t)).2)

/-- A push by zero does not move a point. -/
theorem push_of_eq_zero (h : m t = 0) : push φ m γ t = γ t := if_pos h

/-- In the domain of the chart a push changes the coordinate along the leaves and keeps the
transverse one. -/
theorem push_of_mem (ht : γ t ∈ φ.source) :
    push φ m γ t = φ.symm ((φ (γ t)).1 + m t, (φ (γ t)).2) := by
  unfold push
  split_ifs with h
  · rw [h, add_zero, Prod.mk.eta, φ.left_inv ht]
  · rfl

/-- The push of a closed curve by a periodic amount is a closed curve. -/
theorem periodic_push (hγ : Function.Periodic γ 1) (hm : Function.Periodic m 1) :
    Function.Periodic (push φ m γ) 1 := fun t => by
  simp only [push, hγ t, hm t]

/-- Two points of a chart whose segment runs in a slice of the chart are on one leaf. -/
theorem mem_leaf_of_segment_subset (hφ : φ ∈ F.charts) {v w : M} (hv : v ∈ φ.source)
    (hw : w ∈ φ.source) (hseg : segment ℝ (φ v) (φ w) ⊆ φ.target) (he : (φ w).2 = (φ v).2) :
    w ∈ leaf F v := by
  refine Relation.EqvGen.rel _ _ ⟨φ, hφ, hv, ?_⟩
  have hpre : IsPreconnected (φ.symm '' segment ℝ (φ v) (φ w)) :=
    (convex_segment _ _).isPreconnected.image _ (φ.continuousOn_symm.mono hseg)
  refine hpre.subset_connectedComponentIn ⟨φ v, left_mem_segment ℝ _ _, φ.left_inv hv⟩ ?_
    ⟨φ w, right_mem_segment ℝ _ _, φ.left_inv hw⟩
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨φ.map_target (hseg hq), ?_⟩
  show (φ (φ.symm q)).2 = (φ v).2
  rw [φ.right_inv (hseg hq)]
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, he, ← add_smul, hab, one_smul]

/-- A push along the leaves is possible when the pushed points stay in the domain of the chart
throughout. -/
structure IsPushable
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)))
    (m : ℝ → EuclideanSpace ℝ (Fin (n - 1))) (γ : ℝ → M) : Prop where
  /-- The amount is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 m
  /-- The curve is in the domain of the chart where it is pushed, and a little further. -/
  mem_source : ∀ t ∈ closure {t | m t ≠ 0}, γ t ∈ φ.source
  /-- The points stay in the chart while they are pushed. -/
  mem_target : ∀ t, γ t ∈ φ.source → ∀ a ∈ Icc (0 : ℝ) 1,
    ((φ (γ t)).1 + a • m t, (φ (γ t)).2) ∈ φ.target

/-- When a push is possible, the coordinates of the pushed point are the old ones with the push
added along the leaves. -/
theorem IsPushable.map_push (h : IsPushable φ m γ) (ht : γ t ∈ φ.source) :
    φ (push φ m γ t) = ((φ (γ t)).1 + m t, (φ (γ t)).2) := by
  rw [push_of_mem ht, φ.right_inv]
  simpa using h.mem_target t ht 1 ⟨zero_le_one, le_rfl⟩

/-- When a push is possible, the pushed points stay in the domain of the chart. -/
theorem IsPushable.push_mem_source (h : IsPushable φ m γ) (ht : γ t ∈ φ.source) :
    push φ m γ t ∈ φ.source := by
  rw [push_of_mem ht]
  exact φ.map_target (by simpa using h.mem_target t ht 1 ⟨zero_le_one, le_rfl⟩)

/-- A pushed point stays on its leaf. -/
theorem IsPushable.push_mem_leaf (h : IsPushable φ m γ) (hφ : φ ∈ F.charts) (t : ℝ) :
    push φ m γ t ∈ leaf F (γ t) := by
  by_cases h0 : m t = 0
  · rw [push_of_eq_zero h0]
    exact mem_leaf_self F _
  have ht := h.mem_source t (subset_closure h0)
  refine mem_leaf_of_segment_subset hφ ht (h.push_mem_source ht) ?_ (by rw [h.map_push ht])
  rw [h.map_push ht]
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h1 := h.mem_target t ht b ⟨hb, by linarith⟩
  convert h1 using 1
  ext1
  · simp only [Prod.fst_add, Prod.smul_fst, smul_add]
    rw [← add_assoc, ← add_smul, hab, one_smul]
  · simp only [Prod.snd_add, Prod.smul_snd]
    rw [← add_smul, hab, one_smul]

/-- A pushed transversal crosses the leaves with a speed other than zero. -/
theorem IsPushable.crossesAt (h : IsPushable φ m γ) (hφ : IsC1Chart I F φ)
    (hγ : ∀ t, CrossesAt I F γ t) (t : ℝ) : CrossesAt I F (push φ m γ) t := by
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).1
  by_cases ht : γ t ∈ φ.source
  · have hev : ∀ᶠ s in 𝓝 t, γ s ∈ φ.source :=
      hcont.continuousAt.eventually (φ.open_source.mem_nhds ht)
    obtain ⟨hd, h0⟩ := (hγ t).deriv_ne_zero hφ ht
    have hq : ContDiffAt ℝ 1 (fun s => ((φ (γ s)).1 + m s, (φ (γ s)).2)) t :=
      (hd.fst.add h.contDiff.contDiffAt).prodMk hd.snd
    have he : (fun s => φ (push φ m γ s)) =ᶠ[𝓝 t] fun s => ((φ (γ s)).1 + m s, (φ (γ s)).2) :=
      hev.mono fun s hs => h.map_push hs
    refine ⟨?_, φ, hφ, h.push_mem_source ht, hq.congr_of_eventuallyEq he, ?_⟩
    · refine ContinuousAt.congr (f := fun s => φ.symm ((φ (γ s)).1 + m s, (φ (γ s)).2)) ?_
        (hev.mono fun s hs => (push_of_mem hs).symm)
      exact ContinuousAt.comp (φ.continuousAt_symm
        (by simpa using h.mem_target t ht 1 ⟨zero_le_one, le_rfl⟩)) hq.continuousAt
    · have he' : (fun s => (φ (push φ m γ s)).2 0) =ᶠ[𝓝 t] fun s => (φ (γ s)).2 0 :=
        hev.mono fun s hs => by simp only [h.map_push hs]
      rwa [he'.deriv_eq]
  · have hev : push φ m γ =ᶠ[𝓝 t] γ := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h' => ht (h.mem_source t h')]
        with s hs
      exact push_of_eq_zero (by_contra fun h0 => hs (subset_closure h0))
    exact (hγ t).congr hev.symm

/-- A smooth function of period one with values between zero and one that is equal to one on an
interval and vanishes outside the translates, by integers, of a larger one. -/
theorem exists_periodic_plateau (t₀ : ℝ) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h : r₁ < r₂)
    (h₂ : r₂ < 1 / 2) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 1 w ∧ Function.Periodic w 1 ∧ (∀ s, 0 ≤ w s ∧ w s ≤ 1) ∧
      (∀ s, |s - t₀| ≤ r₁ → w s = 1) ∧
      ∀ s ∈ closure {s | w s ≠ 0}, ∃ k : ℤ, |s - t₀ - k| ≤ r₂ := by
  have hpi := Real.pi_pos
  have hcos : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 / 2 →
      Real.cos (2 * Real.pi * b) < Real.cos (2 * Real.pi * a) := fun a b ha hab hb =>
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  set c := Real.cos (2 * Real.pi * r₂) with hc
  set d := Real.cos (2 * Real.pi * r₁) with hd
  have hcd : 0 < d - c := sub_pos.2 (hcos r₁ r₂ h₁ h h₂.le)
  have habs : ∀ x : ℝ, Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |x|) := fun x => by
    rw [← Real.cos_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  refine ⟨fun s => Real.smoothTransition ((Real.cos (2 * Real.pi * (s - t₀)) - c) / (d - c)),
    Real.smoothTransition.contDiff.comp (((Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub contDiff_const).div_const _),
    fun s => ?_,
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun s hs => ?_,
    fun s hs => ?_⟩
  · simp only
    rw [show 2 * Real.pi * (s + 1 - t₀) = 2 * Real.pi * (s - t₀) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div hcd]
    refine sub_le_sub_right ?_ c
    rw [habs]
    rcases hs.eq_or_lt with he | hlt
    · rw [he]
    · exact (hcos _ _ (abs_nonneg _) hlt (by linarith)).le
  · have hclosed : IsClosed {s : ℝ | c ≤ Real.cos (2 * Real.pi * (s - t₀))} :=
      isClosed_le continuous_const (by fun_prop)
    have hsc : c ≤ Real.cos (2 * Real.pi * (s - t₀)) := by
      refine closure_minimal ?_ hclosed hs
      intro a ha
      by_contra hlt
      refine ha (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ?_ hcd.le))
      simp only [mem_ofPred_eq, not_le] at hlt
      linarith
    refine ⟨round (s - t₀), ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have h3 := hcos r₂ _ (h₁.trans h.le) hlt (abs_sub_round (s - t₀))
    rw [← habs, show 2 * Real.pi * (s - t₀ - round (s - t₀)) =
      2 * Real.pi * (s - t₀) - round (s - t₀) * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi] at h3
    linarith

/-- A closed transversal can be moved along the leaves so that near one parameter its coordinate
along the leaves in a given chart is constant, with a prescribed value. -/
theorem exists_vertical (hper : Function.Periodic γ 1) (hγ : ∀ t, CrossesAt I F γ t)
    (hφ : IsC1Chart I F φ)
    {p : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hball : Metric.ball p r ⊆ φ.target) {t₀ : ℝ} {x₁ : EuclideanSpace ℝ (Fin (n - 1))}
    (ht : γ t₀ ∈ φ.source) (htb : φ (γ t₀) ∈ Metric.ball p r)
    (hxb : (x₁, (φ (γ t₀)).2) ∈ Metric.ball p r) :
    ∃ γ' : ℝ → M, Function.Periodic γ' 1 ∧ (∀ t, CrossesAt I F γ' t) ∧
      (∀ t, γ' t ∈ leaf F (γ t)) ∧
      ∀ᶠ t in 𝓝 t₀, γ' t ∈ φ.source ∧ φ (γ' t) = (x₁, (φ (γ t)).2) := by
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).1
  set W : Set ℝ := γ ⁻¹' (φ.source ∩ φ ⁻¹' Metric.ball p r) with hWdef
  have hW : IsOpen W := (φ.isOpen_inter_preimage Metric.isOpen_ball).preimage hcont
  obtain ⟨ε₀, hε₀, hεW⟩ := Metric.isOpen_iff.1 hW t₀ ⟨ht, htb⟩
  set r₂ := min (ε₀ / 2) (1 / 4) with hr₂
  have hr₂0 : 0 < r₂ := lt_min (half_pos hε₀) (by norm_num)
  obtain ⟨w, hwc, hwp, hw01, hw1, hwsupp⟩ := exists_periodic_plateau t₀ (half_pos hr₂0).le
    (half_lt_self hr₂0) ((min_le_right _ _).trans_lt (by norm_num))
  have hsupp : closure {s | w s ≠ 0} ⊆ W := by
    intro s hs
    obtain ⟨k, hk⟩ := hwsupp s hs
    have hmem : s - k ∈ W := hεW (by
      rw [Metric.mem_ball, Real.dist_eq, sub_right_comm]
      exact hk.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₀)))
    have h2 : γ (s - k) = γ s := by simpa using hper.sub_int_mul_eq k (x := s)
    simpa [hWdef, h2] using hmem
  set m : ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun s => w s • (x₁ - (φ (γ s)).1) with hm
  have hmw : {s | m s ≠ 0} ⊆ {s | w s ≠ 0} := fun s hs h0 => hs (by
    show w s • _ = _
    rw [h0, zero_smul])
  have hpush : IsPushable φ m γ := by
    refine ⟨contDiff_iff_contDiffAt.2 fun s => ?_, fun s hs => (hsupp (closure_mono hmw hs)).1,
      fun s hs a ha => ?_⟩
    · by_cases hs : s ∈ W
      · exact hwc.contDiffAt.smul (contDiffAt_const.sub ((hγ s).deriv_ne_zero hφ hs.1).1.fst)
      · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h' => hs (hsupp h')] with u hu
        exact by_contra fun h0 => hu (subset_closure (hmw h0))
    · by_cases h0 : w s = 0
      · simpa [hm, h0] using φ.map_source hs
      · refine hball ?_
        have hsW := (hsupp (subset_closure h0)).2
        rw [← ball_prod_same] at hxb ⊢
        rw [mem_preimage, ← ball_prod_same] at hsW
        refine ⟨?_, hsW.2⟩
        have h1 := (convex_ball p.1 r) hsW.1 hxb.1 (a := 1 - a * w s) (b := a * w s)
          (by nlinarith [ha.1, ha.2, (hw01 s).1, (hw01 s).2]) (mul_nonneg ha.1 (hw01 s).1) (by ring)
        convert h1 using 1
        simp only [hm]
        module
  refine ⟨push φ m γ, periodic_push hper fun s => ?_, hpush.crossesAt hφ hγ,
    hpush.push_mem_leaf hφ.mem_charts, ?_⟩
  · simp only [hm, hwp s, hper s]
  · filter_upwards [hW.mem_nhds ⟨ht, htb⟩, Metric.closedBall_mem_nhds t₀ (half_pos hr₂0)]
      with s hs hs'
    refine ⟨hpush.push_mem_source hs.1, ?_⟩
    rw [hpush.map_push hs.1]
    simp only [hm, hw1 s (by simpa [Real.dist_eq] using hs'), one_smul, add_sub_cancel]

/-- A closed transversal can be moved, each point within its leaf, to pass through any point of a
leaf that it meets. -/
theorem exists_through (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source)
    (hper : Function.Periodic γ 1) (hγ : ∀ t, CrossesAt I F γ t) {t₀ : ℝ} {x : M}
    (hx : γ t₀ ∈ leaf F x) :
    ∃ γ' : ℝ → M, Function.Periodic γ' 1 ∧ (∀ t, CrossesAt I F γ' t) ∧
      (∀ t, γ' t ∈ leaf F (γ t)) ∧ ∃ t, γ' t = x := by
  let D : M → Prop := fun z => ∃ γ' : ℝ → M, Function.Periodic γ' 1 ∧ (∀ t, CrossesAt I F γ' t) ∧
    (∀ t, γ' t ∈ leaf F (γ t)) ∧ ∃ t, γ' t = z
  have hstep : ∀ ψ ∈ F.charts, ∀ z ∈ ψ.source,
      ∀ᶠ w in 𝓝 z, (ψ w).2 = (ψ z).2 → D w = D z := by
    intro ψ hψ z hz
    obtain ⟨φ, hφ, hzφ⟩ := hF z
    obtain ⟨g, -, he⟩ := eventually_snd_transition hψ hφ.mem_charts hz hzφ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ z) (φ.map_source hzφ)
    filter_upwards [he, φ.open_source.mem_nhds hzφ,
      (φ.continuousAt hzφ).eventually (Metric.ball_mem_nhds _ hr)] with w hw hws hwb heq
    have heq' : (φ w).2 = (φ z).2 := by rw [hw, he.self_of_nhds, heq]
    have move : ∀ a b : M, a ∈ φ.source → b ∈ φ.source → φ a ∈ Metric.ball (φ z) r →
        φ b ∈ Metric.ball (φ z) r → (φ b).2 = (φ a).2 → D a → D b := by
      rintro _ b ha hb hab hbb he ⟨γ', hp', hγ', hl, t, rfl⟩
      obtain ⟨γ'', hp'', hγ'', hl', hv⟩ := exists_vertical hp' hγ' hφ hball ha hab
        (x₁ := (φ b).1) (by rw [← he]; exact hbb)
      refine ⟨γ'', hp'', hγ'', fun u => leaf_eq_of_mem (hl u) ▸ hl' u, t, ?_⟩
      obtain ⟨h1, h2⟩ := hv.self_of_nhds
      exact φ.injOn h1 hb (h2.trans (Prod.ext rfl he.symm))
    exact propext ⟨move w z hws hzφ hwb (Metric.mem_ball_self hr) heq'.symm,
      move z w hzφ hws (Metric.mem_ball_self hr) hwb heq'⟩
  have h0 : D (γ t₀) := ⟨γ, hper, hγ, fun t => mem_leaf_self F _, t₀, rfl⟩
  rwa [eq_of_mem_leaf hstep hx] at h0

end FurtherNotions
