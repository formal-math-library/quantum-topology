/-
A saddle between two minima in a connected sublevel.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseSaddles

/-!
# Saddles between minima below a level

If the critical points below a level are minima and saddles of index one and the open sublevel is
connected, two minima there force a saddle there with branches from different minima: near a point
running back to a saddle the orbits run back to the saddle or to the sources of its branches.
Nothing is asked of the critical points above the level.

## Main results

* `HandleCalculus.Trisect.eventually_tendsto_atBot_of_saddle`
* `HandleCalculus.Trisect.exists_saddle_between_minima_below`
-/

noncomputable section

open Set Filter Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
  {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M}

/-- If both branches of a saddle of index one come from the source `p`, every orbit near one that
runs back to the saddle runs back to the saddle or to `p`. -/
theorem eventually_tendsto_atBot_of_saddle
    (hX : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 (n + 1)) M))
    (hφ : IsFlowOf φ X) {q p x : M} (hq : IsLinearZero X q 1) (hp : IsLinearZero X p 0)
    (hbr : ∀ b, b ≠ q → Tendsto (fun t => φ t b) atTop (𝓝 q) →
      Tendsto (fun t => φ t b) atBot (𝓝 p))
    (hx : Tendsto (fun t => φ t x) atBot (𝓝 q)) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun t => φ t y) atBot (𝓝 q) ∨
      Tendsto (fun t => φ t y) atBot (𝓝 p) := by
  obtain ⟨e, he⟩ := hq.exists_chart
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset
    (e.open_target.mem_nhds (he.map_center ▸ e.map_source he.mem_source))
  have h0 : ∀ l : Fin (n + 1), (l : ℕ) < 1 ↔ l = 0 := fun l =>
    ⟨fun h => Fin.ext (Nat.lt_one_iff.1 h), fun h => h ▸ zero_lt_one⟩
  obtain ⟨t, hts, htb, htz⟩ := (he.tendsto_atBot_iff hφ hX (half_pos hr)
    fun u hu => hsub fun l => (hu l).trans (by linarith)).1 hx
  have htz0 : e (φ t x) 0 = 0 := htz 0 (by simp [morseSign])
  -- the two points of the axis at distance `r / 2`
  set b : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s => EuclideanSpace.single 0 (s * (r / 2))
  have hbmem : ∀ s : ℝ, |s| = 1 → b s ∈ coordBox r := fun s hs l => by
    rcases eq_or_ne l 0 with rfl | hl
    · simp only [b, PiLp.single_apply, if_true, abs_mul, hs, one_mul, abs_of_pos (half_pos hr)]
      linarith
    · simp [b, hl, hr.le]
  have hbsrc : ∀ s : ℝ, |s| = 1 → Tendsto (fun u => φ u (e.symm (b s))) atBot (𝓝 p) := by
    intro s hs
    refine hbr _ (fun e' => ?_) ((he.tendsto_atTop_iff hφ hX hr hsub).2 ⟨0, ?_⟩)
    · have h1 := congrArg (fun m => e m 0) e'
      simp only [e.right_inv (hsub (hbmem s hs)), he.map_center] at h1
      simp [b, hr.ne'] at h1
      simp [h1] at hs
    · rw [hφ.map_zero, e.right_inv (hsub (hbmem s hs))]
      refine ⟨e.map_target (hsub (hbmem s hs)), hbmem s hs, fun l hl => ?_⟩
      have hl0 : l ≠ 0 := fun e => by
        subst e
        simp [morseSign] at hl
        norm_num at hl
      simp [b, hl0]
  -- the point on the face where a point near the saddle comes from
  set face : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun s u =>
    WithLp.toLp 2 fun l => if l = 0 then s * (r / 2) else |u 0| / (r / 2) * u l
  have hu : ContinuousAt (fun y => e (φ t y)) x :=
    (e.continuousAt hts).comp (hφ.contMDiff_time t).continuous.continuousAt
  have hcl : ∀ l, Tendsto (fun y => e (φ t y) l) (𝓝 x) (𝓝 (e (φ t x) l)) := fun l =>
    ((EuclideanSpace.proj l :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous.tendsto _).comp hu
  have hside : ∀ s : ℝ, |s| = 1 → ∀ᶠ y in 𝓝 x, face s (e (φ t y)) ∈ coordBox r ∧
      Tendsto (fun u => φ u (e.symm (face s (e (φ t y))))) atBot (𝓝 p) := by
    intro s hs
    have hlim : Tendsto (fun y => face s (e (φ t y))) (𝓝 x) (𝓝 (b s)) := by
      refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun l => ?_)
      rcases eq_or_ne l 0 with rfl | hl
      · simp
      · simp only [hl, if_false]
        simpa [b, hl, htz0] using (((hcl 0).abs).div_const (r / 2)).mul (hcl l)
    have hbox : coordBox r ∈ 𝓝 (b s) := by
      filter_upwards [Metric.ball_mem_nhds _ (half_pos hr)] with v hv l
      have h1 := (PiLp.norm_apply_le (v - b s) l).trans (mem_ball_iff_norm.1 hv).le
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      have h2 : |b s l| ≤ r / 2 := by
        rcases eq_or_ne l 0 with rfl | hl
        · simp [b, abs_mul, hs, abs_of_pos (half_pos hr)]
        · simp [b, hl, (half_pos hr).le]
      linarith [abs_sub_abs_le_abs_sub (v l) (b s l)]
    filter_upwards [hlim.eventually hbox, ((e.continuousAt_symm (hsub (hbmem s hs))).tendsto.comp
      hlim).eventually ((hp.isOpen_setOf_tendsto_atBot hφ hX).eventually_mem (hbsrc s hs))]
      with y hy hy'
    exact ⟨hy, hy'⟩
  have hev : ∀ᶠ y in 𝓝 x, φ t y ∈ e.source ∧ e (φ t y) ∈ coordBox r := by
    refine ((hφ.contMDiff_time t).continuous.tendsto x).eventually
      ((e.open_source.eventually_mem hts).and ((e.continuousAt hts).eventually ?_))
    filter_upwards [Metric.ball_mem_nhds _ (half_pos hr)] with v hv l
    have h1 := (PiLp.norm_apply_le (v - e (φ t x)) l).trans (mem_ball_iff_norm.1 hv).le
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
    linarith [htb l, abs_sub_abs_le_abs_sub (v l) (e (φ t x) l)]
  filter_upwards [hev, hside 1 abs_one, hside (-1) (by simp)] with y hy hyp hym
  set u := e (φ t y) with hue
  by_cases hu0 : u 0 = 0
  · refine Or.inl ((he.tendsto_atBot_iff hφ hX hr hsub).2 ⟨t, hy.1, hy.2, fun l hl => ?_⟩)
    have : l = 0 := (h0 l).1 (not_le.1 fun hle => by
      simp [morseSign, not_lt.2 hle] at hl; norm_num at hl)
    rw [this]
    exact hu0
  refine Or.inr ((hφ.tendsto_atBot_iff_flow t).1 ?_)
  have habs : 0 < |u 0| := abs_pos.2 hu0
  obtain ⟨s, hsu, hs⟩ : ∃ s : ℝ, u 0 = s * |u 0| ∧ (face s u ∈ coordBox r ∧
      Tendsto (fun w => φ w (e.symm (face s u))) atBot (𝓝 p)) := by
    rcases lt_or_gt_of_ne hu0 with h' | h'
    exacts [⟨-1, by rw [abs_of_neg h']; ring, hym⟩, ⟨1, by rw [abs_of_pos h']; ring, hyp⟩]
  have hlin : linFlow 1 (-Real.log (r / 2 / |u 0|)) u = face s u := by
    ext l
    rcases eq_or_ne l 0 with rfl | hl
    · simp only [linFlow_apply, morseSign, face, if_true, neg_mul, one_mul, neg_neg, Fin.val_zero,
        zero_lt_one, Real.exp_log (div_pos (half_pos hr) habs)]
      calc r / 2 / |u 0| * u 0 = r / 2 / |u 0| * (s * |u 0|) := by rw [← hsu]
        _ = s * (r / 2) := by field_simp
    · simp [morseSign, face, hl, mt (h0 l).1 hl, Real.exp_neg,
        Real.exp_log (div_pos (half_pos hr) habs)]
  have hflow := he.flow_eq hφ hX hsub hy.1 hy.2 (t := -Real.log (r / 2 / |u 0|))
    (hlin ▸ hs.1)
  rw [hlin] at hflow
  have hlim := hs.2
  rw [← hflow] at hlim
  exact (hφ.tendsto_atBot_iff_flow _).1 hlim

/-- In a connected open sublevel whose critical points are minima and saddles of index one, with
branches into these saddles from minima, two minima force such a saddle with branches from
different minima. -/
theorem exists_saddle_between_minima_below [CompactSpace M] (h : IsGradientLike f X)
    (hf : IsMorseFunction (𝓡 (n + 1)) f) (hφ : IsFlowOf φ X) {c : ℝ}
    (hlow : ∀ p i, IsLinearZero X p i → f p < c → i ≤ 1) (hconn : IsPreconnected {x | f x < c})
    (hbr : ∀ x q, IsLinearZero X q 1 → x ≠ q → Tendsto (fun t => φ t x) atTop (𝓝 q) →
      ∃ p, IsLinearZero X p 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p))
    {p₁ p₂ : M} (hp₁ : IsLinearZero X p₁ 0) (hp₂ : IsLinearZero X p₂ 0) (h₁ : f p₁ < c)
    (h₂ : f p₂ < c) (h12 : p₁ ≠ p₂) :
    ∃ p p' q x x', IsLinearZero X p 0 ∧ IsLinearZero X p' 0 ∧ IsLinearZero X q 1 ∧ f q < c ∧
      p ≠ p' ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) ∧ Tendsto (fun t => φ t x) atTop (𝓝 q) ∧
      Tendsto (fun t => φ t x') atBot (𝓝 p') ∧ Tendsto (fun t => φ t x') atTop (𝓝 q) := by
  classical
  by_contra hno
  choose a ha hlim using h.exists_tendsto_atBot hφ hf
  -- the minimum behind a zero below the level
  let σ : M → M := fun z =>
    if hz : f z < c ∧ ∃ p x, IsLinearZero X z 1 ∧ IsLinearZero X p 0 ∧ x ≠ z ∧
        Tendsto (fun t => φ t x) atBot (𝓝 p) ∧ Tendsto (fun t => φ t x) atTop (𝓝 z)
    then hz.2.choose else z
  have hσ0 : ∀ {z}, IsLinearZero X z 0 → σ z = z := fun {z} hz =>
    dif_neg fun ⟨_, p, x, h1, _⟩ => zero_ne_one (hz.unique h1)
  have hσ1 : ∀ {z p x}, f z < c → IsLinearZero X z 1 → IsLinearZero X p 0 → x ≠ z →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 z) → σ z = p := by
    intro z p x hzc h1 h0 hne hb ht
    have hz : f z < c ∧ ∃ p x, IsLinearZero X z 1 ∧ IsLinearZero X p 0 ∧ x ≠ z ∧
        Tendsto (fun t => φ t x) atBot (𝓝 p) ∧ Tendsto (fun t => φ t x) atTop (𝓝 z) :=
      ⟨hzc, p, x, h1, h0, hne, hb, ht⟩
    simp only [σ, dif_pos hz]
    obtain ⟨y, -, hp', -, hyb, hyt⟩ := hz.2.choose_spec
    exact by_contra fun e => hno ⟨_, _, _, _, _, hp', h0, h1, hzc, e, hyb, hyt, hb, ht⟩
  have hloc : ∀ x, f x < c → ∀ᶠ y in 𝓝 x, σ (a x) = σ (a y) := fun x hx => by
    obtain ⟨i, hi⟩ := h.exists_isLinearZero (ha x)
    have hax : f (a x) < c := by
      have := (h.monotone_height hφ hf.1 x).le_of_tendsto
        ((hf.1.continuous.tendsto _).comp (hlim x)) 0
      rw [hφ.map_zero] at this
      exact this.trans_lt hx
    have hi1 := hlow _ i hi hax
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · filter_upwards [(hi.isOpen_setOf_tendsto_atBot hφ h.1).mem_nhds (hlim x)] with y hy
      rw [tendsto_nhds_unique (hlim y) hy]
    have hsrc : ∀ b, b ≠ a x → Tendsto (fun t => φ t b) atTop (𝓝 (a x)) →
        IsLinearZero X (σ (a x)) 0 ∧ Tendsto (fun t => φ t b) atBot (𝓝 (σ (a x))) :=
      fun b hb hbt => by
        obtain ⟨p, hp, hpb⟩ := hbr b _ hi hb hbt
        rw [hσ1 hax hi hp hb hpb hbt]
        exact ⟨hp, hpb⟩
    obtain ⟨b, hb, hbt⟩ : ∃ b, b ≠ a x ∧ Tendsto (fun t => φ t b) atTop (𝓝 (a x)) := by
      obtain ⟨e, he⟩ := hi.exists_chart
      obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset
        (e.open_target.mem_nhds (he.map_center ▸ e.map_source he.mem_source))
      set w : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 r
      have hw : w ∈ coordBox r := fun l => by
        rcases eq_or_ne l 0 with rfl | hl <;> simp [w, abs_of_pos hr, hr.le, *]
      refine ⟨e.symm w, fun e' => ?_, (he.tendsto_atTop_iff hφ h.1 hr hsub).2 ⟨0, ?_⟩⟩
      · have h1 := congrArg (fun m => e m 0) e'
        simp only [e.right_inv (hsub hw), he.map_center] at h1
        simp [w, hr.ne'] at h1
      · rw [hφ.map_zero, e.right_inv (hsub hw)]
        refine ⟨e.map_target (hsub hw), hw, fun l hl => ?_⟩
        have hl0 : l ≠ 0 := fun e => by subst e; simp [morseSign] at hl; norm_num at hl
        simp [w, hl0]
    filter_upwards [eventually_tendsto_atBot_of_saddle h.1 hφ hi (hsrc b hb hbt).1
      (fun b' hb' hbt' => (hsrc b' hb' hbt').2) (hlim x)] with y hy
    rcases hy with hy | hy
    · rw [tendsto_nhds_unique (hlim y) hy]
    · rw [tendsto_nhds_unique (hlim y) hy, hσ0 (hsrc b hb hbt).1]
  have hfix : ∀ {p}, IsLinearZero X p 0 → a p = p := fun {p} hp =>
    tendsto_nhds_unique (hlim p) (tendsto_const_nhds.congr fun t => by
      rw [hφ.eq_self_of_field_eq_zero h.1 hp.field_eq_zero])
  refine h12 ?_
  rw [← hσ0 hp₁, ← hσ0 hp₂, ← hfix hp₁, ← hfix hp₂]
  exact hconn.induction₂ (fun u v => σ (a u) = σ (a v))
    (fun u hu => nhdsWithin_le_nhds (hloc u hu)) (fun u v w _ _ _ h1 h2 => h1.trans h2)
    (fun u v _ _ h1 => h1.symm) h₁ h₂

end HandleCalculus.Trisect

end
