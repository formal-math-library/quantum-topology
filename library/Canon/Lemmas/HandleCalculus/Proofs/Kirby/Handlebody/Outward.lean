/-
The body and its rounding are crossed outwards by one flow and absorbed into each other.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Crossed
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.OutwardFlow

/-!
# The body and a nearby rounded body

A flow that leaves the body through its faces carries it, in every negative time, into its
interior.  If the corners are rounded closely enough, the rounded body is a smooth domain crossed
outwards by the same flow, and the body and the rounded one are carried into each other by the
time `-1`.

## Main results

* `Handlebody.Thickening.IsOutwardFlow.isStrictDomain`: the body.
* `Handlebody.Thickening.IsOutwardFlow.isOutwardDomain`: the rounded body.
* `Handlebody.Thickening.exists_outward`: all of this together.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

open Kirby

namespace HandleCalculus.Handlebody

/-- Just before the time zero a function with positive derivative is less than its value there. -/
theorem eventually_lt_of_hasDerivAt_pos {g : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hg : HasDerivAt g d 0) : ∀ᶠ t in 𝓝[<] (0 : ℝ), g t < g 0 := by
  filter_upwards [(hg.tendsto_slope.eventually (eventually_gt_nhds hd)).filter_mono
    (nhdsLT_le_nhdsNE 0), self_mem_nhdsWithin] with t h1 (h2 : t < 0)
  rw [slope_def_field, sub_zero] at h1
  rcases div_pos_iff.1 h1 with h | h
  · linarith [h.2]
  · linarith [h.1]

/-- In coordinates a regular function gives a defining function of a domain crossed outwards. -/
theorem exists_defining_of_coords {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {e : V → M} {U : Set V}
    {q : V} {W : Set M} {φ : ℝ → M → M} {F : V → ℝ} (hU : IsOpen U) (hinj : InjOn e U)
    (hq : q ∈ U) (he : ∀ y ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 4) ∞ e y)
    (hF : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ F y) (h0 : F q = 0)
    (hW : ∀ᶠ y in 𝓝 q, e y ∈ W ↔ F y ≤ 0)
    (hd : ∃ d > 0, HasDerivAt (fun t => readIn e U F (φ t (e q))) d 0) :
    ∃ g : M → ℝ, ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ g (e q) ∧ g (e q) = 0 ∧
      (∀ᶠ y in 𝓝 (e q), ContinuousAt g y ∧ (y ∈ W ↔ g y ≤ 0)) ∧
        ∃ d > 0, HasDerivAt (fun t => g (φ t (e q))) d 0 := by
  refine ⟨readIn e U F, contMDiffAt_readIn hU hinj hq (he q hq) hF.self_of_nhds,
    (readIn_apply hinj hq F).trans h0, eventually_of_isLocalDiffeomorphAt (he q hq) ?_, hd⟩
  filter_upwards [hU.mem_nhds hq, hF, hW] with y hy hFy hWy
  exact ⟨(contMDiffAt_readIn hU hinj hy (he y hy) hFy).continuousAt,
    by rwa [readIn_apply hinj hy]⟩

/-- Pushing the radius twice multiplies the factors. -/
theorem radialStretch_radialStretch {δ s : ℝ} {a : ℂ} (ha : a ≠ 0)
    (h : 0 < 1 + s * (‖a‖ - 1)) :
    radialStretch δ (radialStretch s a) = radialStretch (δ * s) a := by
  rw [radialStretch, norm_radialStretch ha h.le, radialStretch, smul_smul, radialStretch,
    add_sub_cancel_left, ← mul_assoc δ]
  congr 1
  field_simp

/-- Pushing the radii scales the coordinates at a torus and keeps the box. -/
theorem cornerStretch_coords {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {q : ℂ × ℂ}
    (hq : q ∈ torusBox) :
    cornerStretch s q ∈ torusBox ∧
      HandleRounding.wCoord (cornerStretch s q) = s * HandleRounding.wCoord q ∧
      HandleRounding.uCoord (cornerStretch s q) = s * HandleRounding.uCoord q ∧
      |HandleRounding.uCoord q| ≤ 1 ∧
      (s ≤ 1 / 4 → cornerStretch s q ∈ torusCore) := by
  obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := mem_torusBox_iff.1 hq
  have e1 : ‖(cornerStretch s q).1‖ = 1 + s * (‖q.1‖ - 1) :=
    norm_radialStretch (HandleRounding.ne_zero_of_lt_norm h1) (by nlinarith)
  have e2 : ‖(cornerStretch s q).2‖ = 1 + s * (‖q.2‖ - 1) :=
    norm_radialStretch (HandleRounding.ne_zero_of_lt_norm h2) (by nlinarith)
  refine ⟨mem_torusBox_iff.2 ?_, ?_, ?_, ?_,
    fun h4 => mem_torusCore_iff.2 ?_⟩
  · rw [e1, e2]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · rw [HandleRounding.wCoord, e1, e2, HandleRounding.wCoord]
    ring
  · rw [HandleRounding.uCoord, e1, e2, HandleRounding.uCoord]
    ring
  · rw [HandleRounding.uCoord, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [e1, e2]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {f : Fin m ↪ Fin n} {S : Set ℂ} {ε δ : ℝ}

/-- A smaller radius is good. -/
theorem IsHollowRadius.of_le (hr : IsHollowRadius T f S ε δ) {δ' : ℝ} (h0 : 0 < δ') (h : δ' ≤ δ) :
    IsHollowRadius T f S ε δ' where
  pos := h0
  le := h.trans hr.le
  collar j q hq hq' a ha :=
    lt_of_le_of_lt (by linarith) (hr.collar j q (hq.trans_le h) hq' a ha)
  inside a ha := lt_of_le_of_lt (by linarith) (hr.inside a ha)
  separated a ha b hb hab := lt_of_le_of_lt (by linarith) (hr.separated a ha b hb hab)

namespace Thickening

variable {Θ : Thickening T f} {φ : ℝ → Θ.space.carrier → Θ.space.carrier}

/-- The coordinates with the smaller radius are those with the larger one after a push. -/
theorem cornerCoords_mul {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin m ⊕ S) {q : ℂ × ℂ}
    (hq : q ∈ torusBox) :
    Θ.cornerCoords S ε (δ * s) i q = Θ.cornerCoords S ε δ i (cornerStretch s q) := by
  obtain ⟨⟨h1, -⟩, h2, -⟩ := mem_torusBox_iff.1 hq
  have e : cornerStretch (δ * s) q = cornerStretch δ (cornerStretch s q) := Prod.ext
    (radialStretch_radialStretch (HandleRounding.ne_zero_of_lt_norm h1) (by nlinarith)).symm
    (radialStretch_radialStretch (HandleRounding.ne_zero_of_lt_norm h2) (by nlinarith)).symm
  rcases i with j | a <;> simp [cornerCoords, e]

variable (h : IsHollowData T f S ε) (hr : IsHollowRadius T f S ε δ)

include h hr

/-- The points of the body off its faces are those of its interior. -/
theorem mem_interior_body_iff {y : Θ.space.carrier} (hy : y ∈ Θ.body S ε) :
    y ∈ interior (Θ.body S ε) ↔
      y ∉ Θ.traceMap '' Trace.hollowBoundary (fun j => attachingMap T (f j)) S ε := by
  obtain ⟨ρ, hρ⟩ := exists_isRounding (Θ := Θ) h hr
  rw [← (exists_rounded_chart h hr hρ hy).2, ← ρ.image_interior, ρ.injective.mem_set_image]

/-- At the tori the body is not a neighbourhood. -/
theorem cornerCoords_notMem_interior (i : Fin m ⊕ S) {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1)
    (h2 : ‖q.2‖ = 1) : Θ.cornerCoords S ε δ i q ∉ interior (Θ.body S ε) := fun hi => by
  obtain ⟨he, -, hbody⟩ := Θ.cornerCoords_spec h hr
  have hq : q ∈ torusBox := mem_torusBox_iff.2
    ⟨by constructor <;> linarith, by constructor <;> linarith⟩
  set c : ℝ → ℂ × ℂ := fun t => ((1 - cornerSign i * t) • q.1, (1 + cornerSign i * t) • q.2)
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = q := by simp [c]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ torusBox ∧
      Θ.cornerCoords S ε δ i (c t) ∈ Θ.body S ε ∧ |t| < 1 := by
    filter_upwards [(hc.tendsto' 0 q hc0).eventually (isOpen_torusBox.mem_nhds hq),
      (hc.tendsto' 0 q hc0).eventually
        ((he i q hq).contMDiffAt.continuousAt.eventually (isOpen_interior.mem_nhds hi)),
      continuous_abs.continuousAt.eventually_lt_const (show |(0 : ℝ)| < 1 by norm_num)]
      with t h1 h2 h3 using ⟨h1, interior_subset h2, h3⟩
  obtain ⟨t, ⟨htb, htm, ht1⟩, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hmem := (hbody i _ htb).1 htm
  rw [abs_lt] at ht1
  have hσ : cornerSign i = 1 ∨ cornerSign i = -1 := by rcases i with i | i <;> simp [cornerSign]
  have e1 : ‖(c t).1‖ = 1 - cornerSign i * t := by
    rw [norm_smul, h1, mul_one, Real.norm_of_nonneg]
    rcases hσ with e | e <;> rw [e] <;> linarith
  have e2 : ‖(c t).2‖ = 1 + cornerSign i * t := by
    rw [norm_smul, h2, mul_one, Real.norm_of_nonneg]
    rcases hσ with e | e <;> rw [e] <;> linarith
  simp only [HandleRounding.wCoord, HandleRounding.uCoord, e1, e2] at hmem
  rw [show 1 - cornerSign i * t + (1 + cornerSign i * t) - 2 = (0 : ℝ) by ring, abs_zero] at hmem
  rcases hσ with e | e <;> rw [e] at hmem <;> linarith [show (0 : ℝ) < t from ht0]

variable (hφ : Θ.IsOutwardFlow S ε δ φ)

include hφ

/-- Just before it leaves, an orbit is inside the body. -/
theorem IsOutwardFlow.eventually_mem_interior {x : Θ.space.carrier} (hx : x ∈ Θ.body S ε) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), φ t x ∈ interior (Θ.body S ε) := by
  have horb : Tendsto (fun t => φ t x) (𝓝[<] 0) (𝓝 x) :=
    ((hφ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
      (hφ.map_zero x)).mono_left nhdsWithin_le_nhds
  by_cases hi : x ∈ interior (Θ.body S ε)
  · exact horb.eventually (isOpen_interior.mem_nhds hi)
  rw [mem_interior_body_iff h hr hx, not_not, Θ.mem_image_hollowBoundary_iff h] at hi
  by_cases hh : ∃ j, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      ‖q.2‖ = 1 ∧ Θ.handle j q = x
  · obtain ⟨j, q, hq, hq2, rfl⟩ := hh
    have hb := mem_handleBox_of_mem_bidisc hq
    have hinj : InjOn (Θ.handle j) handleBox := fun y hy y' hy' e =>
      (Θ.handle_eq j j y hy y' hy' e).2
    have hzone : ∀ᶠ z in 𝓝 q, z ∈ handleBox ∧
        (‖z.1‖ < 1 ∨ |‖z.1‖ - 1| < δ ∧ ‖z.2‖ ≤ 9 / 8) := by
      refine Filter.Eventually.and
        ((isOpen_ball.prod isOpen_ball).mem_nhds hb : ∀ᶠ z in 𝓝 q, z ∈ handleBox) ?_
      rcases (mem_closedBall_zero_iff.1 hq.1).lt_or_eq with h1 | h1
      · exact (continuous_fst.norm.continuousAt.eventually_lt_const h1).mono fun z hz => Or.inl hz
      · filter_upwards [((continuous_fst.norm.sub continuous_const).abs.continuousAt
          (x := q)).eventually_lt_const
            (show |‖q.1‖ - 1| < δ by simpa [h1] using hr.pos),
          continuous_snd.norm.continuousAt.eventually_lt_const
            (show ‖q.2‖ < 9 / 8 by linarith)] with z h1 h2
        exact Or.inr ⟨h1, h2.le⟩
    have key : ∀ᶠ z in 𝓝 (Θ.handle j q),
        readIn (Θ.handle j) handleBox (fun z => ‖z.2‖ ^ 2) z < 1 →
          z ∈ interior (Θ.body S ε) := by
      refine eventually_of_isLocalDiffeomorphAt (Θ.isLocalDiffeomorphAt_handle j q hb) ?_
      filter_upwards [hzone.eventually_nhds] with y hy h1
      have hyb := hy.self_of_nhds.1
      rw [readIn_apply hinj hyb, sq_lt_one_iff₀ (norm_nonneg _)] at h1
      refine mem_interior_iff_mem_nhds.2 (eventually_of_isLocalDiffeomorphAt
        (Θ.isLocalDiffeomorphAt_handle j y hyb) ?_)
      filter_upwards [hy, continuous_snd.norm.continuousAt.eventually_lt_const h1] with z hz hz2
      exact (Θ.handle_mem_body_iff hr hz.1 hz.2).2 (Or.inr hz2.le)
    obtain ⟨d, hd, hder⟩ := hφ.handle_pos j q hq hq2
    filter_upwards [horb.eventually key, eventually_lt_of_hasDerivAt_pos hd hder] with t h1 h2
    refine h1 (h2.trans_le ?_)
    rw [hφ.map_zero, readIn_apply hinj hb, hq2]
    norm_num
  push Not at hh
  rcases hi with ⟨j, q, hq, hq2, e⟩ | ⟨p, hp, rfl, hno⟩
  · exact absurd e (hh j q hq hq2)
  have hno' : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      Θ.handle j q ≠ Θ.ball p := fun j q hq =>
    (mem_closedBall_zero_iff.1 hq.2).lt_or_eq.elim (hno j q hq) (hh j q hq)
  have hpb := mem_ball_of_norm_le_one hp.1.1
  have key : ∀ᶠ z in 𝓝 (Θ.ball p),
      readIn Θ.ball (Metric.ball 0 (5 / 4)) (fun x => ‖x‖ ^ 2) z < 1 →
      (∀ a ∈ S, readIn Θ.ball (Metric.ball 0 (5 / 4))
        (fun x => -‖secondCoord x - a‖ ^ 2) z < -ε ^ 2) → z ∈ interior (Θ.body S ε) := by
    refine eventually_of_isLocalDiffeomorphAt (Θ.isLocalDiffeomorphAt_ball p hpb) ?_
    filter_upwards [isOpen_ball.mem_nhds hpb,
      (Θ.eventually_ball_mem_body_iff (S := S) (ε := ε) hpb hno').eventually_nhds]
      with y hy hiff h1 h2
    simp only [readIn_apply Θ.injOn_ball hy, neg_lt_neg_iff] at h1 h2
    rw [sq_lt_one_iff₀ (norm_nonneg _)] at h1
    refine mem_interior_iff_mem_nhds.2 (eventually_of_isLocalDiffeomorphAt
      (Θ.isLocalDiffeomorphAt_ball y hy) ?_)
    filter_upwards [hiff, continuous_norm.continuousAt.eventually_lt_const h1,
      h.isDotConfiguration.1.eventually_all.2 fun a ha => (continuous_secondCoord.sub
        continuous_const).norm.continuousAt.eventually_const_lt
          ((sq_lt_sq₀ h.isDotConfiguration.2.1.le (norm_nonneg _)).1 (h2 a ha))]
      with z hz hz1 hz2
    exact hz.2 ⟨hz1.le, fun a ha => (hz2 a ha).le⟩
  have hcont : ∀ F : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ F → ∀ c, F p < c →
      ∀ᶠ t in 𝓝[<] (0 : ℝ),
        readIn Θ.ball (Metric.ball 0 (5 / 4)) F (φ t (Θ.ball p)) < c := fun F hF c hc =>
    horb.eventually ((contMDiffAt_readIn isOpen_ball Θ.injOn_ball hpb
      (Θ.isLocalDiffeomorphAt_ball p hpb) hF.contDiffAt).continuousAt.eventually_lt_const
        (by rwa [readIn_apply Θ.injOn_ball hpb]))
  have hsph : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      readIn Θ.ball (Metric.ball 0 (5 / 4)) (fun x => ‖x‖ ^ 2) (φ t (Θ.ball p)) < 1 := by
    rcases hp.1.1.lt_or_eq with h1 | h1
    · exact hcont _ (contDiff_norm_sq ℝ) _ (by nlinarith [norm_nonneg p])
    · obtain ⟨d, hd, hder⟩ := hφ.sphere_pos p hp.1 h1
      filter_upwards [eventually_lt_of_hasDerivAt_pos hd hder] with t ht
      rwa [hφ.map_zero, readIn_apply Θ.injOn_ball hpb, h1, one_pow] at ht
  have hdots : ∀ a ∈ S, ∀ᶠ t in 𝓝[<] (0 : ℝ), readIn Θ.ball (Metric.ball 0 (5 / 4))
      (fun x => -‖secondCoord x - a‖ ^ 2) (φ t (Θ.ball p)) < -ε ^ 2 := fun a ha => by
    rcases (hp.1.2 a ha).lt_or_eq with h1 | h1
    · exact hcont _ (((Straightening.contDiff_secondCoord.sub contDiff_const).norm_sq ℝ).neg) _
        (neg_lt_neg ((sq_lt_sq₀ h.isDotConfiguration.2.1.le (norm_nonneg _)).2 h1))
    · obtain ⟨d, hd, hder⟩ := hφ.dot_pos a ha p hp.1 h1.symm
      filter_upwards [eventually_lt_of_hasDerivAt_pos hd hder] with t ht
      rwa [hφ.map_zero, readIn_apply Θ.injOn_ball hpb, ← h1] at ht
  filter_upwards [horb.eventually key, hsph, h.isDotConfiguration.1.eventually_all.2 hdots]
    with t h1 h2 h3 using h1 h2 h3

/-- Negative times carry the body into its interior. -/
theorem IsOutwardFlow.isStrictDomain : HandleCalculus.IsStrictDomain φ (Θ.body S ε) := by
  have hclosed : IsClosed (Θ.body S ε) := (Θ.exists_closedEmbedding h).2.2.isClosed
  refine ⟨hclosed, ?_⟩
  have hstay : ∀ t ≤ (0 : ℝ), ∀ x ∈ Θ.body S ε, φ t x ∈ Θ.body S ε := fun t ht x hx => by
    have hcont : Continuous fun s : ℝ => φ (-s) x :=
      hφ.contMDiff.continuous.comp (continuous_neg.prodMk continuous_const)
    have hall : Icc 0 (-t) ⊆ (fun s : ℝ => φ (-s) x) ⁻¹' Θ.body S ε := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
        ((hclosed.preimage hcont).inter isClosed_Icc) (by simpa [hφ.map_zero] using hx)
        fun s hs => ?_
      have hmap : Tendsto (fun u : ℝ => s - u) (𝓝[>] s) (𝓝[<] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_const.sub continuous_id).tendsto' s 0 (sub_self s)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
          exact sub_neg.2 hu
      filter_upwards [hmap.eventually (hφ.eventually_mem_interior h hr hs.1)] with u hu
      rw [← hφ.map_add, show s - u + -s = -u by ring] at hu
      exact (interior_subset hu : φ (-u) x ∈ Θ.body S ε)
    simpa using hall (show -t ∈ Icc 0 (-t) from ⟨neg_nonneg.2 ht, le_rfl⟩)
  intro t ht x hx
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := ((hφ.eventually_mem_interior h hr hx).and
    (Ioo_mem_nhdsLT ht)).exists
  refine interior_maximal (t := φ (τ - t) ⁻¹' interior (Θ.body S ε)) (fun z hz => ?_)
    (isOpen_interior.preimage
      (hφ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))) ?_
  · have := hstay (t - τ) (by linarith) _ (interior_subset hz)
    rwa [← hφ.map_add, show t - τ + (τ - t) = 0 by ring, hφ.map_zero] at this
  · show φ (τ - t) (φ t x) ∈ interior (Θ.body S ε)
    rwa [← hφ.map_add, sub_add_cancel]

/-- Rounded closely, the body is a smooth domain crossed outwards. -/
theorem IsOutwardFlow.isOutwardDomain {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4)
    {ρ : Θ.space.carrier ≃ₜ Θ.space.carrier} (hρ : Θ.IsRounding S ε (δ * s) ρ) :
    HandleCalculus.IsOutwardDomain (𝓡 4) φ (ρ '' Θ.body S ε) := by
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨hS, hε, hin, hsep⟩ := h.isDotConfiguration
  have := hS.to_subtype
  have hrs : IsHollowRadius T f S ε (δ * s) :=
    hr.of_le (mul_pos hr.pos hs) (mul_le_of_le_one_right hr.pos.le hs1)
  obtain ⟨he, hdisj, -⟩ := Θ.cornerCoords_spec h hr
  obtain ⟨hes, -, hbody⟩ := Θ.cornerCoords_spec h hrs
  have hclosed : IsClosed (ρ '' Θ.body S ε) :=
    ρ.isClosedMap _ (Θ.exists_closedEmbedding h).2.2.isClosed
  refine ⟨hclosed, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hclosed.frontier_subset hx
  have hxi : ρ y ∉ interior (ρ '' Θ.body S ε) := hx.2
  by_cases hc : y ∈ ⋃ i, Θ.cornerCoords S ε (δ * s) i '' torusCore
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hc
    have hqb := torusCore_subset_torusBox hq
    rw [hρ.apply_eq i q hqb] at hxi ⊢
    set r := HandleRounding.roundCorner q
    have hrb : r ∈ torusBox :=
      roundCorner_mem_torusBox_iff.2 hqb
    obtain ⟨hzb, hzw, hzu, hu1, hzc⟩ := cornerStretch_coords hs hs1 hrb
    have hW : ∀ z ∈ torusBox,
        Θ.cornerCoords S ε (δ * s) i z ∈ ρ '' Θ.body S ε ↔ 0 ≤ roundedFun i z := fun z hz => by
      obtain ⟨z', rfl⟩ := HandleRounding.surjective_roundCorner z
      have hz' := roundCorner_mem_torusBox_iff.1 hz
      rw [← hρ.apply_eq i z' hz', ρ.injective.mem_set_image, hbody i z' hz']
      exact (roundCorner_sign_iff i z').symm
    have hf0 : roundedFun i r = 0 := by
      refine le_antisymm (not_lt.1 fun hlt => hxi (mem_interior_iff_mem_nhds.2
        (eventually_of_isLocalDiffeomorphAt (hes i r hrb) ?_)))
        ((hW r hrb).1 (by rw [← hρ.apply_eq i q hqb]; exact mem_image_of_mem ρ hy))
      filter_upwards [isOpen_torusBox.mem_nhds hrb,
        (roundedFun_spec i hrb).1.continuousAt.eventually_const_lt hlt] with z hz hz0
      exact (hW z hz).2 hz0.le
    rw [cornerCoords_mul hs.le hs1 i hrb]
    set F : ℂ × ℂ → ℝ := fun z => -cornerSign i * (s⁻¹ * HandleRounding.wCoord z +
      CornerRounding.profile (s⁻¹ * HandleRounding.uCoord z))
    have hF : ∀ z ∈ torusBox, ContDiffAt ℝ ∞ F z := fun z hz => by
      obtain ⟨⟨h1, -⟩, h2, -⟩ := mem_torusBox_iff.1 hz
      have c1 := HandleRounding.contDiffAt_norm_fst (HandleRounding.ne_zero_of_lt_norm h1)
      have c2 := HandleRounding.contDiffAt_norm_snd (HandleRounding.ne_zero_of_lt_norm h2)
      exact contDiffAt_const.mul ((contDiffAt_const.mul (c1.sub c2)).add
        (CornerRounding.contDiff_profile.contDiffAt.comp z
          (contDiffAt_const.mul ((c1.add c2).sub contDiffAt_const))))
    have hFs : ∀ z ∈ torusBox, F (cornerStretch s z) = -roundedFun i z :=
      fun z hz => by
        obtain ⟨-, e1, e2, -⟩ := cornerStretch_coords hs hs1 hz
        simp only [F, roundedFun, e1, e2, inv_mul_cancel_left₀ hs.ne', neg_mul]
    have hinj : InjOn (Θ.cornerCoords S ε δ i) torusBox :=
      fun a ha b hb e => (hdisj i i a ha b hb e).2
    refine exists_defining_of_coords isOpen_torusBox hinj hzb (he i)
      (eventually_of_mem (isOpen_torusBox.mem_nhds hzb) hF)
      (by rw [hFs r hrb, hf0, neg_zero]) ?_ ?_
    · have hld := (cornerStretch_spec hs hs1).2 r hrb
      refine eventually_of_isLocalDiffeomorphAt hld ?_
      filter_upwards [isOpen_torusBox.mem_nhds hrb] with z hz
      rw [← cornerCoords_mul hs.le hs1 i hz, hW z hz, hFs z hz, neg_nonpos]
    · obtain ⟨a, b, ha, hb, hab⟩ := hφ.corner_neg i _ (hzc hs4) (HandleRounding.uCoord r)
        (abs_le.1 hu1)
      refine ⟨-cornerSign i * (s⁻¹ * a + deriv CornerRounding.profile (HandleRounding.uCoord r) *
        (s⁻¹ * b)), ?_, ?_⟩
      · rw [show -cornerSign i * (s⁻¹ * a + deriv CornerRounding.profile
          (HandleRounding.uCoord r) * (s⁻¹ * b)) = s⁻¹ * -(cornerSign i *
            (a + deriv CornerRounding.profile (HandleRounding.uCoord r) * b)) by ring]
        exact mul_pos (inv_pos.2 hs) (neg_pos.2 hab)
      have hp : HasDerivAt CornerRounding.profile
          (deriv CornerRounding.profile (HandleRounding.uCoord r)) (HandleRounding.uCoord r) :=
        (CornerRounding.contDiff_profile.differentiable (by simp) _).hasDerivAt
      refine ((ha.const_mul s⁻¹).add (hp.comp_of_eq (0 : ℝ) (hb.const_mul s⁻¹) ?_)).const_mul _
      simp only [hφ.map_zero, readIn_apply hinj hzb, hzu, inv_mul_cancel_left₀ hs.ne']
  have hcores : IsClosed (⋃ i, Θ.cornerCoords S ε (δ * s) i '' torusCore) :=
    (isCompact_iUnion fun i => isCompact_torusCore.image_of_continuousOn
      fun z hz => (hes i z (torusCore_subset_torusBox
        hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hey : ρ y = y := hρ.eq_self y hc
  have hiff : ∀ᶠ z in 𝓝 y, z ∈ ρ '' Θ.body S ε ↔ z ∈ Θ.body S ε := by
    filter_upwards [hcores.isOpen_compl.mem_nhds hc] with z hz
    conv_lhs => rw [← hρ.eq_self z hz]
    exact ρ.injective.mem_set_image
  rw [hey] at hxi ⊢
  have hyi : y ∉ interior (Θ.body S ε) := fun hi => hxi (mem_interior_iff_mem_nhds.2
    (hiff.mp (mem_of_superset (mem_interior_iff_mem_nhds.1 hi) fun z hz hz' => hz'.2 hz)))
  rw [mem_interior_body_iff h hr hy, not_not, Θ.mem_image_hollowBoundary_iff h] at hyi
  have hnc : ∀ i, ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ = 1 →
      Θ.cornerCoords S ε (δ * s) i q ≠ y := fun i q h1 h2 e =>
    hc (cornerSet_subset_cores (mem_iUnion.2 ⟨i, q, ⟨h1, h2⟩, e⟩))
  by_cases hh : ∃ j, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      ‖q.2‖ = 1 ∧ Θ.handle j q = y
  · obtain ⟨j, q, hq, hq2, rfl⟩ := hh
    have hb := mem_handleBox_of_mem_bidisc hq
    have hq1 : ‖q.1‖ < 1 := (mem_closedBall_zero_iff.1 hq.1).lt_of_ne fun h1 =>
      hnc (Sum.inl j) q h1 hq2 (by simp [cornerCoords, cornerStretch, radialStretch, h1, hq2])
    have hinj : InjOn (Θ.handle j) handleBox := fun a ha b hb e =>
      (Θ.handle_eq j j a ha b hb e).2
    refine exists_defining_of_coords (F := fun z : ℂ × ℂ => ‖z.2‖ ^ 2 - 1)
      (isOpen_ball.prod isOpen_ball) hinj hb (Θ.isLocalDiffeomorphAt_handle j)
      (Eventually.of_forall fun z => (contDiffAt_snd.norm_sq ℝ).sub contDiffAt_const)
      (by rw [hq2]; norm_num) ?_ ?_
    · filter_upwards [(Θ.isLocalDiffeomorphAt_handle j q hb).contMDiffAt.continuousAt.eventually
          hiff, (isOpen_ball.prod isOpen_ball).mem_nhds hb,
        continuous_fst.norm.continuousAt.eventually_lt_const hq1] with z hz hzb hz1
      rw [hz, Θ.handle_mem_body_iff hr hzb (Or.inl hz1), sub_nonpos,
        sq_le_one_iff₀ (norm_nonneg _)]
      exact or_iff_right (not_le.2 hz1)
    · obtain ⟨d, hd, hder⟩ := hφ.handle_pos j q hq hq2
      exact ⟨d, hd, hder.sub_const 1⟩
  push Not at hh
  rcases hyi with ⟨j, q, hq, hq2, e⟩ | ⟨p, hp, rfl, hno⟩
  · exact absurd e (hh j q hq hq2)
  have hno' : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      Θ.handle j q ≠ Θ.ball p := fun j q hq =>
    (mem_closedBall_zero_iff.1 hq.2).lt_or_eq.elim (hno j q hq) (hh j q hq)
  have hpb := mem_ball_of_norm_le_one hp.1.1
  have hball := (Θ.eventually_ball_mem_body_iff (S := S) (ε := ε) hpb hno').and
    ((Θ.isLocalDiffeomorphAt_ball p hpb).contMDiffAt.continuousAt.eventually hiff)
  by_cases hd : ∃ a ∈ S, ‖secondCoord p - a‖ = ε
  · obtain ⟨a, ha, hpa⟩ := hd
    have hp1 : ‖p‖ < 1 := hp.1.1.lt_of_ne fun h1 => by
      obtain ⟨q, hq1, hq2, hq⟩ := exists_dotCoords_eq h.isDotConfiguration ha h1 hpa
      exact hnc (Sum.inr ⟨a, ha⟩) q hq1 hq2
        (by simp [cornerCoords, cornerStretch, radialStretch, hq1, hq2, hq])
    have hothers : ∀ᶠ x in 𝓝 p, ∀ b ∈ S, b ≠ a → ε ≤ ‖secondCoord x - b‖ := by
      refine hS.eventually_all.2 fun b hb => ?_
      by_cases hba : b = a
      · exact Eventually.of_forall fun _ h => absurd hba h
      have hlt : ε < ‖secondCoord p - b‖ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub a (secondCoord p) b
        rw [norm_sub_rev a (secondCoord p), hpa] at htri
        linarith [hsep a ha b hb (Ne.symm hba)]
      exact ((continuous_secondCoord.sub continuous_const).norm.continuousAt.eventually_const_lt
        hlt).mono fun x hx _ => hx.le
    refine exists_defining_of_coords (F := fun x => -‖secondCoord x - a‖ ^ 2 + ε ^ 2)
      isOpen_ball Θ.injOn_ball hpb Θ.isLocalDiffeomorphAt_ball
      (Eventually.of_forall fun x => (((Straightening.contDiff_secondCoord.sub
        contDiff_const).norm_sq ℝ).neg).contDiffAt.add contDiffAt_const)
      (by rw [hpa]; ring) ?_ ?_
    · filter_upwards [hball, hothers, continuous_norm.continuousAt.eventually_lt_const hp1]
        with x hx hx' hx1
      rw [hx.2, hx.1, neg_add_nonpos_iff, sq_le_sq₀ hε.le (norm_nonneg _)]
      refine ⟨fun h' => h'.2 a ha, fun h' => ⟨hx1.le, fun b hb => ?_⟩⟩
      by_cases hba : b = a
      · rwa [hba]
      · exact hx' b hb hba
    · obtain ⟨d, hd, hder⟩ := hφ.dot_pos a ha p hp.1 hpa
      exact ⟨d, hd, hder.add_const (ε ^ 2)⟩
  push Not at hd
  have hp1 : ‖p‖ = 1 := hp.2.resolve_right fun ⟨a, ha, e⟩ => hd a ha e
  refine exists_defining_of_coords (F := fun x => ‖x‖ ^ 2 - 1) isOpen_ball Θ.injOn_ball hpb
    Θ.isLocalDiffeomorphAt_ball
    (Eventually.of_forall fun x => (contDiffAt_id.norm_sq ℝ).sub contDiffAt_const)
    (by rw [hp1]; norm_num) ?_ ?_
  · filter_upwards [hball, hS.eventually_all.2 fun b hb => (continuous_secondCoord.sub
      continuous_const).norm.continuousAt.eventually_const_lt
        ((hp.1.2 b hb).lt_of_ne (hd b hb).symm)] with x hx hx'
    rw [hx.2, hx.1, sub_nonpos, sq_le_one_iff₀ (norm_nonneg _)]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', fun b hb => (hx' b hb).le⟩⟩
  · obtain ⟨d, hd, hder⟩ := hφ.sphere_pos p hp.1 hp1
    exact ⟨d, hd, hder.sub_const 1⟩

omit hr hφ in
/-- A flow crosses the body and a rounding of it outwards and carries each into the other. -/
theorem exists_outward : ∃ (δ : ℝ) (ρ : Θ.space.carrier ≃ₜ Θ.space.carrier)
    (φ : ℝ → Θ.space.carrier → Θ.space.carrier),
    IsHollowRadius T f S ε δ ∧ Θ.IsRounding S ε δ ρ ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × Θ.space.carrier => φ p.1 p.2) ∧
    (∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
    HandleCalculus.IsStrictDomain φ (Θ.body S ε) ∧
    HandleCalculus.IsOutwardDomain (𝓡 4) φ (ρ '' Θ.body S ε) ∧
    MapsTo (φ (-1)) (Θ.body S ε) (ρ '' Θ.body S ε) ∧
    MapsTo (φ (-1)) (ρ '' Θ.body S ε) (Θ.body S ε) := by
  obtain ⟨δ, hr⟩ := h.exists_isHollowRadius
  obtain ⟨φ, hφ⟩ := exists_isOutwardFlow (Θ := Θ) h hr
  have hstrict := hφ.isStrictDomain h hr
  have := h.isDotConfiguration.1.to_subtype
  obtain ⟨he, -, hbody⟩ := Θ.cornerCoords_spec h hr
  have hp : ∀ t, Continuous (φ t) := fun t =>
    hφ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  set O : Set Θ.space.carrier :=
    φ (-1) ⁻¹' interior (Θ.body S ε) ∩ φ 1 ⁻¹' (Θ.body S ε)ᶜ
  have hO : IsOpen O := (isOpen_interior.preimage (hp _)).inter
    (hstrict.isClosed.isOpen_compl.preimage (hp _))
  -- pushed close enough, the coordinates at the corners stay near them
  have hev : ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ torusCore,
      Θ.cornerCoords S ε δ i (cornerStretch s q) ∈ O := fun i => by
    refine isCompact_torusCore.eventually_forall_of_forall_eventually
      fun q hq => ?_
    obtain ⟨⟨h1, -⟩, h2, -⟩ :=
      mem_torusBox_iff.1 (torusCore_subset_torusBox hq)
    have n1 := HandleRounding.ne_zero_of_lt_norm h1
    have n2 := HandleRounding.ne_zero_of_lt_norm h2
    have r1 : ‖(cornerStretch 0 q).1‖ = 1 :=
      (norm_radialStretch n1 (by norm_num)).trans (by ring)
    have r2 : ‖(cornerStretch 0 q).2‖ = 1 :=
      (norm_radialStretch n2 (by norm_num)).trans (by ring)
    have hb : cornerStretch 0 q ∈ torusBox :=
      mem_torusBox_iff.2 ⟨by rw [r1]; norm_num, by rw [r2]; norm_num⟩
    have hmem : Θ.cornerCoords S ε δ i (cornerStretch 0 q) ∈ O := by
      have hnot := cornerCoords_notMem_interior (Θ := Θ) h hr i r1 r2
      have hy : Θ.cornerCoords S ε δ i (cornerStretch 0 q) ∈ Θ.body S ε := by
        rw [hbody i _ hb, HandleRounding.wCoord, HandleRounding.uCoord, r1, r2]
        norm_num
      refine ⟨hstrict.mem_interior _ (by norm_num) _ hy, fun hmem => hnot ?_⟩
      have := hstrict.mem_interior (-1) (by norm_num) _ hmem
      rwa [← hφ.map_add, neg_add_cancel, hφ.map_zero] at this
    refine ContinuousAt.preimage_mem_nhds ?_ (hO.mem_nhds hmem)
    refine (he i _ hb).contMDiffAt.continuousAt.comp (f := fun z : ℝ × ℂ × ℂ =>
      cornerStretch z.1 z.2) (x := ((0 : ℝ), q)) ?_
    exact (((continuousAt_const.add (continuousAt_fst.mul
      (continuousAt_snd.fst.norm.sub continuousAt_const))).mul
        (continuousAt_snd.fst.norm.inv₀ (norm_ne_zero_iff.2 n1))).smul
          continuousAt_snd.fst).prodMk
      (((continuousAt_const.add (continuousAt_fst.mul
        (continuousAt_snd.snd.norm.sub continuousAt_const))).mul
          (continuousAt_snd.snd.norm.inv₀ (norm_ne_zero_iff.2 n2))).smul continuousAt_snd.snd)
  obtain ⟨s, ⟨hsO, hs4⟩, hs⟩ := ((((eventually_all.2 hev).and
    (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hrs : IsHollowRadius T f S ε (δ * s) :=
    hr.of_le (mul_pos hr.pos hs) (mul_le_of_le_one_right hr.pos.le (by linarith))
  obtain ⟨ρ, hρ⟩ := exists_isRounding (Θ := Θ) h hrs
  have hnear : ∀ {x}, x ∈ ⋃ i, Θ.cornerCoords S ε (δ * s) i '' torusCore →
      x ∈ O := fun hx => by
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
    rw [cornerCoords_mul hs.le (by linarith) i (torusCore_subset_torusBox hq)]
    exact hsO i q hq
  refine ⟨δ * s, ρ, φ, hrs, hρ, hφ.contMDiff, hφ.map_zero, hφ.map_add, hstrict,
    hφ.isOutwardDomain h hr hs hs4 hρ, fun y hy => ?_, ?_⟩
  · refine ⟨φ (-1) y, interior_subset (hstrict.mem_interior _ (by norm_num) _ hy),
      hρ.eq_self _ fun hc => (hnear hc).2 ?_⟩
    rwa [← hφ.map_add, add_neg_cancel, hφ.map_zero]
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hc : x ∈ ⋃ i, Θ.cornerCoords S ε (δ * s) i '' torusCore
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hc
      rw [hρ.apply_eq i q (torusCore_subset_torusBox hq)]
      exact interior_subset (hnear (mem_iUnion.2
        ⟨i, _, roundCorner_mem_torusCore hq, rfl⟩)).1
    · rw [hρ.eq_self x hc]
      exact interior_subset (hstrict.mem_interior _ (by norm_num) _ hx)

end Thickening

end HandleCalculus.Handlebody

end
