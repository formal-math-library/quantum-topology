/-
The frontier of the thickened body of a ribbon graph, piece by piece.
-/
import Canon.Lemmas.FurtherProofs.Exterior.GraphBody

/-!
# The frontier of the body of a ribbon graph

The frontier of the body of a ribbon graph consists of the sides of the coupons, less the open
ports at their two ends, and of the long sides of the arcs.  An open port is interior as the
coupon goes on into an arc there; at every other point of a side some direction leaves all the
pieces through the point.

## Main results

* `HQFTExterior.frontier_graphBody`: the frontier.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace HQFTExterior

open FieldTheoryResults.SurgeryHQFT

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The points of a coupon box on its sides and in no open port. -/
def couponOuter (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {y | y ∈ box ∧ (y.1 = 0 ∨ y.1 = 1 ∨ y.2.2 = -1 ∨ y.2.2 = 1 ∨
    (y.2.1 = 0 ∨ y.2.1 = 1) ∧ ∀ i : Fin n, y.1 ∉ Ioo (portPlace n i 0) (portPlace n i 1))}

/-- The points of an arc box on its long sides. -/
def arcOuter : Set (ℝ × ℝ × ℝ) :=
  {y | y ∈ box ∧ (y.1 = 0 ∨ y.1 = 1 ∨ y.2.2 = -1 ∨ y.2.2 = 1)}

/-- The places across a port increase. -/
theorem portPlace_strictMono {n : ℕ} (i : Fin n) : StrictMono fun s : ℝ => portPlace n i s := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  intro s t hst
  simp only [portPlace]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- A closed set of points eventually avoids a path to a point outside it. -/
theorem eventually_notMem_of_notMem {e : ℝ × ℝ × ℝ → W.W} (C : BoxChart e) {s : Set W.W}
    (hs : IsClosed s) {y : ℝ × ℝ × ℝ} (hy : y ∈ C.dom) (h : e y ∉ s) (w : ℝ × ℝ × ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), e (y + t • w) ∉ s := by
  have hc : ContinuousAt (fun t : ℝ => e (y + t • w)) 0 :=
    ((C.contMDiffOn.continuousOn.continuousAt (C.isOpen_dom.mem_nhds hy)).comp_of_eq
      (by fun_prop) (by simp))
  exact nhdsWithin_le_nhds (hc.eventually_mem (hs.isOpen_compl.mem_nhds (by simpa using h)))

/-- Near a point the body is covered by the pieces through it: a direction that leaves all of
them leaves the body. -/
theorem mem_frontier_of_exit {e : ℝ × ℝ × ℝ → W.W} (C : BoxChart e) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ C.dom) (hyA : e y ∈ graphBody Γ) (w : ℝ × ℝ × ℝ)
    (hc : ∀ c, e y ∈ Γ.coupon c '' box →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), e (y + t • w) ∉ Γ.coupon c '' box)
    (ha : ∀ a, e y ∈ Γ.arc a '' box →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), e (y + t • w) ∉ Γ.arc a '' box) :
    e y ∈ frontier (graphBody Γ) := by
  have hbox : IsClosed box := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  have h1 : ∀ c, ∀ᶠ t in 𝓝[>] (0 : ℝ), e (y + t • w) ∉ Γ.coupon c '' box := fun c => by
    by_cases h : e y ∈ Γ.coupon c '' box
    · exact hc c h
    · obtain ⟨D⟩ := exists_boxChart (Γ.isBoxEmbedding_coupon c)
      exact eventually_notMem_of_notMem C (D.isClosed_image hbox subset_rfl) hy h w
  have h2 : ∀ a, ∀ᶠ t in 𝓝[>] (0 : ℝ), e (y + t • w) ∉ Γ.arc a '' box := fun a => by
    by_cases h : e y ∈ Γ.arc a '' box
    · exact ha a h
    · obtain ⟨D⟩ := exists_boxChart (Γ.isBoxEmbedding_arc a)
      exact eventually_notMem_of_notMem C (D.isClosed_image hbox subset_rfl) hy h w
  refine ⟨subset_closure hyA, fun hi => ?_⟩
  have hcont : Tendsto (fun t : ℝ => e (y + t • w)) (𝓝[>] 0) (𝓝 (e y)) := by
    have := ((C.contMDiffOn.continuousOn.continuousAt (C.isOpen_dom.mem_nhds hy)).comp_of_eq
      (f := fun t : ℝ => y + t • w) (x := 0) (by fun_prop) (by simp)).tendsto
    simp only [Function.comp_def, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := (((eventually_all.2 h1).and (eventually_all.2 h2)).and
    (hcont.eventually (isOpen_interior.mem_nhds hi))).exists
  rcases interior_subset ht3 with h | h <;> simp only [mem_iUnion] at h
  · obtain ⟨c, h⟩ := h; exact ht1 c h
  · obtain ⟨a, h⟩ := h; exact ht2 a h

/-- A direction from a point of a box leaves it when a side of the point increases along it. -/
theorem eventually_notMem_box_image {e : ℝ × ℝ × ℝ → W.W} (C : BoxChart e) {y w : ℝ × ℝ × ℝ}
    (hy : y ∈ C.dom) (hw : ∀ t : ℝ, 0 < t → y + t • w ∉ box) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), e (y + t • w) ∉ e '' box := by
  have hc : Continuous fun t : ℝ => y + t • w := by fun_prop
  filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
    (C.isOpen_dom.mem_nhds (by simpa using hy))), self_mem_nhdsWithin] with t ht ht0
  rintro ⟨z, hz, h⟩
  have e : z = y + t • w := C.injOn (C.box_subset hz) ht h
  exact hw t ht0 (e ▸ hz)

/-- Where a point of an arc is on a coupon, it is in a port on the first or the last face of the
coupon. -/
theorem exists_portEnd_of_eq {a : Γ.Arc} {c : Fin Γ.coupons} {p y : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hy : y ∈ box) (h : Γ.arc a p = Γ.coupon c y) :
    ∃ i k m, IsArcEnd Γ a c i k m ∧ (k = 0 ∨ k = 1) ∧ p.2.1 = m ∧
      y = endMap (Γ.size c) i k m p := by
  obtain ⟨i, k, m, hend, hk, hm⟩ : ∃ i k m, IsArcEnd Γ a c i k m ∧ (k = 0 ∨ k = 1) ∧
      p.2.1 = m := by
    rcases Γ.arc_coupon a c p hp y hy h with ⟨h1, rfl⟩ | ⟨h0, rfl⟩
    · exact ⟨a.2, 0, 1, isArcEnd_start Γ a, Or.inl rfl, h1⟩
    · exact ⟨(Γ.perm a).2, 1, 0, isArcEnd_end Γ a, Or.inr rfl, h0⟩
  refine ⟨i, k, m, hend, hk, hm, ?_⟩
  obtain ⟨hk', δ, hδ, H⟩ := hend
  obtain ⟨C⟩ := exists_boxChart (Γ.isBoxEmbedding_coupon c)
  have e := H _ hp.1 _ hp.2.2 0 (by simpa using hδ)
  rw [add_zero, mul_zero, add_zero, ← hm] at e
  refine C.injOn (C.box_subset hy) (C.box_subset
    ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo i hp.1), by simpa [endMap, hm] using hk', hp.2.2⟩)
    (h.symm.trans ?_)
  rw [e]
  simp [endMap, hm]

/-- A direction from a point of a coupon leaves an arc through it when it leaves the sheet of the
port. -/
theorem eventually_notMem_arc_image {c : Fin Γ.coupons} (C : BoxChart (Γ.coupon c))
    {y w : ℝ × ℝ × ℝ} (hy : y ∈ box) {a : Γ.Arc} (ha : Γ.coupon c y ∈ Γ.arc a '' box)
    (hw : ∀ (i : Fin (Γ.size c)) (p : ℝ × ℝ × ℝ), p ∈ box → y.1 = portPlace (Γ.size c) i p.1 →
      y.2.2 = p.2.2 → (y.2.1 = 0 ∨ y.2.1 = 1) → ∀ t : ℝ, 0 < t → ∀ q ∈ box,
        ¬(y.1 + t * w.1 = portPlace (Γ.size c) i q.1 ∧ y.2.2 + t * w.2.2 = q.2.2)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Γ.coupon c (y + t • w) ∉ Γ.arc a '' box := by
  obtain ⟨p, hp, e⟩ := ha
  obtain ⟨i, k, m, hend, hk, hpm, hyp⟩ := exists_portEnd_of_eq hp hy e
  have hk2 : y.2.1 = 0 ∨ y.2.1 = 1 := by
    have hy2 : y.2.1 = k := by rw [hyp]; simp [endMap, hpm]
    rwa [hy2]
  obtain ⟨-, δ, hδ, H⟩ := hend
  obtain ⟨D⟩ := exists_boxChart (Γ.isBoxEmbedding_arc a)
  have hq : Γ.coupon c y ∈ Γ.arc a '' D.dom := e ▸ mem_image_of_mem _ (D.box_subset hp)
  have hline : ContinuousAt (fun t : ℝ => Γ.coupon c (y + t • w)) 0 :=
    (C.contMDiffOn.continuousOn.continuousAt
      (C.isOpen_dom.mem_nhds (C.box_subset hy))).comp_of_eq (by fun_prop) (by simp)
  have h0 : D.inv (Γ.coupon c (y + (0 : ℝ) • w)) = p := by
    rw [zero_smul, add_zero, ← e, D.inv_apply p (D.box_subset hp)]
  have hinv : ContinuousAt (fun t : ℝ => D.inv (Γ.coupon c (y + t • w))) 0 :=
    (D.contMDiffOn_inv.continuousOn.continuousAt (D.isOpen_image.mem_nhds hq)).comp_of_eq
      hline (by simp)
  have hend' : ContinuousAt
      (fun t : ℝ => endMap (Γ.size c) i k m (D.inv (Γ.coupon c (y + t • w)))) 0 :=
    (show Continuous (endMap (Γ.size c) i k m) by
      unfold endMap portPlace; fun_prop).continuousAt.comp hinv
  have hc : Continuous fun t : ℝ => y + t • w := by fun_prop
  filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
      (C.isOpen_dom.mem_nhds (by simpa using C.box_subset hy))),
    nhdsWithin_le_nhds (hend'.preimage_mem_nhds
      (C.isOpen_dom.mem_nhds (by rw [h0, ← hyp]; exact C.box_subset hy))),
    nhdsWithin_le_nhds (((continuous_fst.comp continuous_snd).continuousAt.comp hinv
      ).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)), self_mem_nhdsWithin] with t htdom htend
      htm ht0
  rintro ⟨q, hqb, hqe⟩
  simp only [mem_preimage, Function.comp_def, h0, hpm, Metric.mem_ball, Real.dist_eq, ← hqe,
    D.inv_apply q (D.box_subset hqb)] at htm htend
  have h := H q.1 hqb.1 q.2.2 hqb.2.2 (q.2.1 - m) htm
  rw [add_sub_cancel] at h
  have heq := C.injOn htdom htend (hqe.symm.trans h)
  exact hw i p hp (by rw [hyp]; rfl) (by rw [hyp]; rfl) hk2 t ht0 q hqb
    ⟨congrArg Prod.fst heq, congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) heq⟩

/-- **The frontier of the body.**  It consists of the sides of the coupons off the open ports and
of the long sides of the arcs. -/
theorem frontier_graphBody (Γ : RibbonGraph W) :
    frontier (graphBody Γ) =
      (⋃ c, Γ.coupon c '' couponOuter (Γ.size c)) ∪ ⋃ a, Γ.arc a '' arcOuter := by
  have C := fun c => Classical.choice (exists_boxChart (Γ.isBoxEmbedding_coupon c))
  have D := fun a => Classical.choice (exists_boxChart (Γ.isBoxEmbedding_arc a))
  have hclosed := (isCompact_graphBody Γ).isClosed
  have hcoupon : ∀ c, ∀ y ∈ couponOuter (Γ.size c),
      Γ.coupon c y ∈ frontier (graphBody Γ) := by
    rintro c y ⟨hy, hout⟩
    have hA : Γ.coupon c y ∈ graphBody Γ := Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hy⟩)
    -- a direction that leaves
    obtain ⟨w, hw, hw'⟩ : ∃ w : ℝ × ℝ × ℝ, (∀ t : ℝ, 0 < t → y + t • w ∉ box) ∧
        ∀ (i : Fin (Γ.size c)) (p : ℝ × ℝ × ℝ), p ∈ box →
          y.1 = portPlace (Γ.size c) i p.1 → y.2.2 = p.2.2 → (y.2.1 = 0 ∨ y.2.1 = 1) →
          ∀ t : ℝ, 0 < t → ∀ q ∈ box,
            ¬(y.1 + t * w.1 = portPlace (Γ.size c) i q.1 ∧ y.2.2 + t * w.2.2 = q.2.2) := by
      have hno : (y.1 = 0 ∨ y.1 = 1) → ∀ (i : Fin (Γ.size c)) (p : ℝ × ℝ × ℝ), p ∈ box →
          y.1 ≠ portPlace (Γ.size c) i p.1 := by
        intro h i p hp e
        have := portPlace_mem_Ioo i hp.1
        rcases h with h | h <;> linarith [this.1, this.2]
      rcases hout with h | h | h | h | ⟨h, hport⟩
      · exact ⟨(-1, 0, 0), fun t ht hb => by
          have := hb.1.1; simp [h] at this; linarith,
          fun i p hp e _ _ => absurd e (hno (Or.inl h) i p hp)⟩
      · exact ⟨(1, 0, 0), fun t ht hb => by
          have := hb.1.2; simp [h] at this; linarith,
          fun i p hp e _ _ => absurd e (hno (Or.inr h) i p hp)⟩
      · refine ⟨(0, 0, -1), fun t ht hb => by
          have := hb.2.2.1; simp [h] at this; linarith, fun i p hp _ _ _ t ht q hq hqe => ?_⟩
        have := hqe.2; have := hq.2.2.1; simp [h] at *; linarith
      · refine ⟨(0, 0, 1), fun t ht hb => by
          have := hb.2.2.2; simp [h] at this; linarith, fun i p hp _ _ _ t ht q hq hqe => ?_⟩
        have := hqe.2; have := hq.2.2.2; simp [h] at *; linarith
      · -- outwards across the end, and away from the port at its edge
        obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧
            ∀ t : ℝ, 0 < t → y.2.1 + t * σ ∉ Icc (0 : ℝ) 1 := by
          rcases h with h | h
          · exact ⟨-1, Or.inl rfl, fun t ht hb => by linarith [hb.1]⟩
          · exact ⟨1, Or.inr rfl, fun t ht hb => by linarith [hb.2]⟩
        by_cases hin : ∃ (i : Fin (Γ.size c)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧
            y.1 = portPlace (Γ.size c) i s
        · obtain ⟨i₀, s₀, hs₀, hx⟩ := hin
          have huniq : ∀ (i : Fin (Γ.size c)) (p : ℝ × ℝ × ℝ), p ∈ box →
              y.1 = portPlace (Γ.size c) i p.1 → i = i₀ ∧ p.1 = s₀ := fun i p hp e =>
            portPlace_inj hp.1 hs₀ (e.symm.trans hx)
          have hedge : s₀ = 0 ∨ s₀ = 1 := by
            by_contra hne
            push Not at hne
            exact hport i₀ (hx ▸ ⟨portPlace_strictMono i₀ (lt_of_le_of_ne hs₀.1 hne.1.symm),
              portPlace_strictMono i₀ (lt_of_le_of_ne hs₀.2 hne.2)⟩)
          rcases hedge with rfl | rfl
          · refine ⟨(-1, σ, 0), fun t ht hb => hσ.2 t ht (by simpa using hb.2.1),
              fun i p hp e _ _ t ht q hq hqe => ?_⟩
            obtain ⟨rfl, -⟩ := huniq i p hp e
            have h1 := (portPlace_strictMono i).monotone hq.1.1
            have h2 := hqe.1
            simp only at h1 h2
            linarith
          · refine ⟨(1, σ, 0), fun t ht hb => hσ.2 t ht (by simpa using hb.2.1),
              fun i p hp e _ _ t ht q hq hqe => ?_⟩
            obtain ⟨rfl, -⟩ := huniq i p hp e
            have h1 := (portPlace_strictMono i).monotone hq.1.2
            have h2 := hqe.1
            simp only at h1 h2
            linarith
        · exact ⟨(0, σ, 0), fun t ht hb => hσ.2 t ht (by simpa using hb.2.1),
            fun i p hp e => absurd ⟨i, p.1, hp.1, e⟩ hin⟩
    refine mem_frontier_of_exit (C c) ((C c).box_subset hy) hA w (fun c' hc' => ?_)
      fun a ha => eventually_notMem_arc_image (C c) hy ha hw'
    obtain rfl : c' = c := by_contra fun hne =>
      (Γ.coupon_disjoint c' c hne).ne_of_mem hc' (mem_image_of_mem _ hy) rfl
    exact eventually_notMem_box_image (C c') ((C c').box_subset hy) hw
  refine Subset.antisymm (fun q hq => ?_) ?_
  · -- points off these sides are interior
    by_contra hout
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hout
    refine hq.2 (mem_interior_iff_mem_nhds.2 ?_)
    have hport : ∀ c, ∀ y ∈ box, Γ.coupon c y = q → graphBody Γ ∈ 𝓝 q := by
      rintro c y hy rfl
      have hnot : ¬ (y.1 = 0 ∨ y.1 = 1 ∨ y.2.2 = -1 ∨ y.2.2 = 1 ∨
          (y.2.1 = 0 ∨ y.2.1 = 1) ∧
            ∀ i : Fin (Γ.size c),
              y.1 ∉ Ioo (portPlace (Γ.size c) i 0) (portPlace (Γ.size c) i 1)) :=
        fun h => hout.1 c ⟨y, ⟨hy, h⟩, rfl⟩
      simp only [not_or, not_and, not_forall, not_not] at hnot
      obtain ⟨hx0, hx1, hz0, hz1, hu⟩ := hnot
      have hx : y.1 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy.1.1 (Ne.symm hx0),
        lt_of_le_of_ne hy.1.2 hx1⟩
      have hz : y.2.2 ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hy.2.2.1 (Ne.symm hz0),
        lt_of_le_of_ne hy.2.2.2 hz1⟩
      rcases em (y.2.1 = 0 ∨ y.2.1 = 1) with hk | hk
      · obtain ⟨i, hi⟩ := hu (by tauto)
        obtain ⟨a, k, m, hend, hky, hm, hside⟩ : ∃ a k m, IsArcEnd Γ a c i k m ∧ y.2.1 = k ∧
            m ∈ Icc (0 : ℝ) 1 ∧ ∀ r : ℝ, |r - k| < 1 / 2 → r ∈ Icc (0 : ℝ) 1 ∨
              (r - k) / 3 + m ∈ Icc (0 : ℝ) 1 := by
          rcases hk with hk | hk
          · refine ⟨⟨c, i⟩, 0, 1, isArcEnd_start Γ ⟨c, i⟩, hk, by norm_num, fun r hr => ?_⟩
            rw [sub_zero, abs_lt] at hr
            rcases le_or_gt 0 r with h | h
            · exact Or.inl ⟨h, by linarith⟩
            · exact Or.inr ⟨by linarith, by linarith⟩
          · obtain ⟨a, ha⟩ := Γ.perm.surjective ⟨c, i⟩
            have h := isArcEnd_end Γ a
            rw [ha] at h
            refine ⟨a, 1, 0, h, hk, by norm_num, fun r hr => ?_⟩
            rw [abs_lt] at hr
            rcases le_or_gt r 1 with h | h
            · exact Or.inl ⟨by linarith, h⟩
            · exact Or.inr ⟨by linarith, by linarith⟩
        obtain ⟨-, δ, hδ, H⟩ := hend
        set V := (C c).dom ∩ Ioo (portPlace (Γ.size c) i 0) (portPlace (Γ.size c) i 1) ×ˢ
          Metric.ball k (min (1 / 2) δ) ×ˢ Ioo (-1 : ℝ) 1
        have hV : IsOpen V :=
          (C c).isOpen_dom.inter (isOpen_Ioo.prod (Metric.isOpen_ball.prod isOpen_Ioo))
        refine mem_of_superset (((C c).isOpen_image_of_subset hV inter_subset_left).mem_nhds
          (mem_image_of_mem _ ⟨(C c).box_subset hy, hi,
            by rw [hky]; exact Metric.mem_ball_self (by positivity), hz⟩)) ?_
        rintro _ ⟨z, ⟨-, hzx, hzu, hzz⟩, rfl⟩
        rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hzu
        obtain ⟨s, hs, hs'⟩ := (mem_port_iff i).1 (Ioo_subset_Icc_self hzx)
        rcases hside _ hzu.1 with h | h
        · exact Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _
            ⟨hs' ▸ Ioo_subset_Icc_self (portPlace_mem_Ioo i hs), h, Ioo_subset_Icc_self hzz⟩⟩)
        · refine Or.inr (mem_iUnion.2 ⟨a, (s, m + (z.2.1 - k) / 3, z.2.2),
            ⟨hs, by rwa [add_comm], Ioo_subset_Icc_self hzz⟩, ?_⟩)
          rw [H s hs _ (Ioo_subset_Icc_self hzz) _ (by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith),
            hs', mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), add_sub_cancel]
      · push Not at hk
        have hb : box ∈ 𝓝 y := prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) (prod_mem_nhds
          (Icc_mem_nhds (lt_of_le_of_ne hy.2.1.1 hk.1.symm) (lt_of_le_of_ne hy.2.1.2 hk.2))
          (Icc_mem_nhds hz.1 hz.2))
        obtain ⟨V, hV, hVo, hyV⟩ := mem_nhds_iff.1
          (Filter.inter_mem hb ((C c).isOpen_dom.mem_nhds ((C c).box_subset hy)))
        refine mem_of_superset (((C c).isOpen_image_of_subset hVo fun z hz => (hV hz).2).mem_nhds
          (mem_image_of_mem _ hyV)) ?_
        exact (image_mono fun z hz => (hV hz).1).trans fun z hz => Or.inl (mem_iUnion.2 ⟨c, hz⟩)
    rcases hclosed.frontier_subset hq with h | h <;> simp only [mem_iUnion] at h
    · obtain ⟨c, y, hy, e⟩ := h
      exact hport c y hy e
    · obtain ⟨a, p, hp, rfl⟩ := h
      have hnot : ¬ (p.1 = 0 ∨ p.1 = 1 ∨ p.2.2 = -1 ∨ p.2.2 = 1) :=
        fun h => hout.2 a ⟨p, ⟨hp, h⟩, rfl⟩
      push Not at hnot
      by_cases hm : p.2.1 = 0 ∨ p.2.1 = 1
      · have hends : ∀ c i k m, IsArcEnd Γ a c i k m → p.2.1 = m → ∃ y ∈ box,
            Γ.coupon c y = Γ.arc a p := by
          rintro c i k m ⟨hk, δ, hδ, H⟩ hm
          refine ⟨(portPlace (Γ.size c) i p.1, k, p.2.2),
            ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo i hp.1), hk, hp.2.2⟩, ?_⟩
          have h := H _ hp.1 _ hp.2.2 0 (by simpa using hδ)
          rw [add_zero, mul_zero, add_zero, ← hm] at h
          exact h.symm
        rcases hm with hm | hm
        · obtain ⟨y, hy, e⟩ := hends _ _ _ _ (isArcEnd_end Γ a) hm
          exact hport _ y hy e
        · obtain ⟨y, hy, e⟩ := hends _ _ _ _ (isArcEnd_start Γ a) hm
          exact hport _ y hy e
      · push Not at hm
        have hb : box ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds
            (lt_of_le_of_ne hp.1.1 hnot.1.symm) (lt_of_le_of_ne hp.1.2 hnot.2.1))
          (prod_mem_nhds (Icc_mem_nhds
            (lt_of_le_of_ne hp.2.1.1 hm.1.symm) (lt_of_le_of_ne hp.2.1.2 hm.2))
          (Icc_mem_nhds (lt_of_le_of_ne hp.2.2.1 hnot.2.2.1.symm)
            (lt_of_le_of_ne hp.2.2.2 hnot.2.2.2)))
        obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1
          (Filter.inter_mem hb ((D a).isOpen_dom.mem_nhds ((D a).box_subset hp)))
        refine mem_of_superset (((D a).isOpen_image_of_subset hVo fun z hz => (hV hz).2).mem_nhds
          (mem_image_of_mem _ hpV)) ?_
        exact (image_mono fun z hz => (hV hz).1).trans fun z hz => Or.inr (mem_iUnion.2 ⟨a, hz⟩)
  · refine union_subset (iUnion_subset fun c => ?_) (iUnion_subset fun a => ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact hcoupon c y hy
    · rintro _ ⟨p, ⟨hp, hout⟩, rfl⟩
      by_cases hc : ∃ c, Γ.arc a p ∈ Γ.coupon c '' box
      · obtain ⟨c, y, hy, e⟩ := hc
        obtain ⟨i, k, m, -, hk, hpm, hyp⟩ := exists_portEnd_of_eq hp hy e.symm
        refine e ▸ hcoupon c y ⟨hy, ?_⟩
        have hy1 : y.1 = portPlace (Γ.size c) i p.1 := by rw [hyp]; rfl
        have hy2 : y.2.1 = k := by rw [hyp]; simp [endMap, hpm]
        have hy3 : y.2.2 = p.2.2 := by rw [hyp]; rfl
        have hedge : ∀ s, (s = 0 ∨ s = 1) → p.1 = s → ∀ i' : Fin (Γ.size c),
            y.1 ∉ Ioo (portPlace (Γ.size c) i' 0) (portPlace (Γ.size c) i' 1) := by
          intro s hs hps i' hi'
          obtain ⟨s', hs', e'⟩ := (mem_port_iff i').1 (Ioo_subset_Icc_self hi')
          obtain ⟨rfl, rfl⟩ := portPlace_inj hs' hp.1 (e'.trans hy1)
          rcases hs with rfl | rfl <;> rw [hy1, hps] at hi'
          · exact lt_irrefl _ hi'.1
          · exact lt_irrefl _ hi'.2
        rcases hout with h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hy2 ▸ hk, hedge 0 (Or.inl rfl) h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hy2 ▸ hk, hedge 1 (Or.inr rfl) h⟩)))
        · exact Or.inr (Or.inr (Or.inl (hy3.trans h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hy3.trans h))))
      · push Not at hc
        obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ × ℝ, ∀ t : ℝ, 0 < t → p + t • w ∉ box := by
          rcases hout with h | h | h | h
          · exact ⟨(-1, 0, 0), fun t ht hb => by have := hb.1.1; simp [h] at this; linarith⟩
          · exact ⟨(1, 0, 0), fun t ht hb => by have := hb.1.2; simp [h] at this; linarith⟩
          · exact ⟨(0, 0, -1), fun t ht hb => by have := hb.2.2.1; simp [h] at this; linarith⟩
          · exact ⟨(0, 0, 1), fun t ht hb => by have := hb.2.2.2; simp [h] at this; linarith⟩
        refine mem_frontier_of_exit (D a) ((D a).box_subset hp)
          (Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ hp⟩)) w (fun c h => absurd h (hc c))
          fun a' ha' => ?_
        obtain rfl : a' = a := by_contra fun hne =>
          (Γ.arc_disjoint a' a hne).ne_of_mem ha' (mem_image_of_mem _ hp) rfl
        exact eventually_notMem_box_image (D a') ((D a').box_subset hp) hw

end HQFTExterior

end
