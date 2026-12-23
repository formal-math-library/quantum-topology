/-
Integer cocycles that count turns about a point of a surface.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.FundamentalGroup.TwicePuncturedCocycle

/-!
# Cocycles that count turns about points

A cocycle off a point of a surface may count the turns of closed curves about the point.  If a point
has such a cocycle that is trivial on closed curves near an end of the surface, then so has every
other point of the same component with a chart in the plane.  The difference of two such cocycles
extends over the point.

## Main definitions

* `FurtherNotions.TurnCocycle.CountsTurns`: the cocycle counts the turns about the centre of a chart.
* `FurtherNotions.TurnCocycle.HasTurns`: there is such a cocycle which is trivial near an end.

## Main results

* `FurtherNotions.TurnCocycle.HasTurns.of_isPreconnected`
* `FurtherNotions.TurnCocycle.HasTurns.exists_isCocycleOn_univ`
* `FurtherNotions.TurnCocycle.exists_countsTurns_of_ray`: a cut from a point to the boundary or to an
  end gives a cocycle that counts the turns about the point and is trivial off the cut.
-/

open Set Topology Filter unitInterval VanKampen Complex Multiplicative
open scoped Real

namespace FurtherNotions.TurnCocycle

variable {M : Type*} [TopologicalSpace M]

/-- Homomorphisms carry cocycles to cocycles. -/
theorem isCocycleOn_hom {G H : Type*} [Group G] [Group H] {s : Set M} {Φ : ∀ a b : M, Path a b → G}
    (hΦ : IsCocycleOn s Φ) (f : G →* H) : IsCocycleOn s fun a b p => f (Φ a b p) :=
  ⟨fun p q hp hq => (congrArg f (hΦ.1 p q hp hq)).trans (map_mul f _ _),
    fun p q hp hq hpq => congrArg f (hΦ.2 p q hp hq hpq)⟩

/-- Cocycles on two open sets that agree on the common loops glue, up to their values on paths that
are not closed. -/
theorem exists_isCocycleOn_union_of_loops {A : Type*} [CommGroup A] {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) {Φ Φ' : ∀ a b : M, Path a b → A} (hΦ : IsCocycleOn U Φ)
    (hΦ' : IsCocycleOn V Φ') (h : ∀ {a : M} (p : Path a a), (∀ t, p t ∈ U) → (∀ t, p t ∈ V) →
      Φ _ _ p = Φ' _ _ p) :
    ∃ Ψ : ∀ a b : M, Path a b → A, IsCocycleOn (U ∪ V) Ψ ∧
      (∀ {a : M} (p : Path a a), (∀ t, p t ∈ U) → Ψ _ _ p = Φ _ _ p) ∧
      ∀ {a : M} (p : Path a a), (∀ t, p t ∈ V) → Ψ _ _ p = Φ' _ _ p := by
  obtain ⟨u, hu⟩ := ((hΦ.mono (inter_subset_left (t := V))).mul ((isCocycleOn_hom hΦ'
    invMonoidHom).mono (inter_subset_right (s := U)))).exists_potential_of_loops fun p hp => by
      rw [h p (fun t => (hp t).1) fun t => (hp t).2]
      exact mul_inv_cancel _
  obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_isCocycleOn_union_of_eq hU hV hΦ (hΦ'.gauge u)
    fun {a b} p hpU hpV => by
      have h1 := hu p fun t => ⟨hpU t, hpV t⟩
      exact (mul_inv_eq_iff_eq_mul.1 h1).trans (mul_right_comm _ _ _)
  exact ⟨Ψ, hΨ, fun p hp => hΨU p hp, fun {a} p hp => by
    rw [hΨV p hp, mul_right_comm, inv_mul_cancel, one_mul]⟩

/-- There is a cocycle that counts the turns of the values of a function about the origin. -/
theorem exists_isCocycleOn_logTurns {f : M → ℂ} {s : Set M} (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, f x ≠ 0) : ∃ Φ : ∀ a b : M, Path a b → Multiplicative ℤ, IsCocycleOn s Φ ∧
      ∀ {a : M} (p : Path a a), (∀ t, p t ∈ s) → Φ _ _ p = ofAdd (logTurns fun t => f (p t)) := by
  obtain ⟨Φ, hΦ, hv⟩ := exists_isCocycleOn_turns hf h0 (ofAdd (1 : ℤ))
  refine ⟨Φ, hΦ, fun {a} p hp => ?_⟩
  have hc : Continuous fun t => f (p t) := hf.comp_continuous p.continuous hp
  have h1 : ∀ t, f (p t) ≠ 0 := fun t => h0 _ (hp t)
  obtain ⟨n, hn⟩ := exists_int_logChange hc h1 (by simp)
  obtain ⟨L, hL, hexp⟩ := exists_continuous_log_of_ne_zero hc h1
  rw [logTurns_eq hn, hv p L n hp hL hexp, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [← logChange_eq hL hexp, hn]
  ring

/-- The value of a cocycle on loops in a punctured disc is a multiple of the number of turns. -/
theorem exists_int_of_isCocycleOn {s : Set M} {Φ : ∀ a b : M, Path a b → Multiplicative ℤ}
    (hΦ : IsCocycleOn s Φ) {d : ({0}ᶜ : Set ℂ) → M} (hd : Continuous d) (hds : ∀ z, d z ∈ s) :
    ∃ m : ℤ, ∀ {a : M} (p : Path a a) {v : I → ({0}ᶜ : Set ℂ)}, Continuous v → v 0 = v 1 →
      (∀ t, p t = d (v t)) → Φ _ _ p = ofAdd (m * logTurns fun t => (v t).1) := by
  let e : C(ℂ, M) := ⟨fun z => d ⟨exp z, exp_ne_zero z⟩, hd.comp (continuous_exp.subtype_mk _)⟩
  have he : ∀ z, e z ∈ s := fun z => hds _
  have hT : ∀ z, e (z + 2 * π * Complex.I) = e z := fun z =>
    congrArg d (Subtype.ext (by simp [exp_add]))
  refine ⟨toAdd (Φ _ _ ((Path.segment 0 (0 + 2 * π * Complex.I)).map e.continuous)),
    fun {a} p v hv hv1 hp => ?_⟩
  have hc : Continuous fun t => (v t).1 := continuous_subtype_val.comp hv
  have hv0 : ∀ t, (v t).1 ≠ 0 := fun t => (v t).2
  obtain ⟨n, hn⟩ := exists_int_logChange hc hv0 (congrArg Subtype.val hv1)
  obtain ⟨L, hL, hexp⟩ := exists_continuous_log_of_ne_zero hc hv0
  let P : Path (L 0) (L 0 + n * (2 * π * Complex.I)) :=
    ⟨⟨L, hL⟩, rfl, by rw [← hn, logChange_eq hL hexp]; simp⟩
  have h1 : Φ _ _ p = Φ _ _ (P.map e.continuous) := congr_of_forall_eq Φ _ _ fun t =>
    (hp t).trans (congrArg d (Subtype.ext (hexp t).symm))
  rw [logTurns_eq hn, h1, hΦ.map_eq e he P (Path.segment _ _), hΦ.segment_int_period he hT _ 0,
    mul_right_comm, mul_inv_cancel, one_mul]
  exact toAdd.injective (mul_comm _ _)

/-- The number of turns of a closed curve does not change under a constant factor. -/
theorem logTurns_const_mul {c : ℂ} (hc : c ≠ 0) {v : I → ℂ} (hv : Continuous v)
    (hv0 : ∀ t, v t ≠ 0) (hv1 : v 0 = v 1) : logTurns (fun t => c * v t) = logTurns v := by
  obtain ⟨n, hn⟩ := exists_int_logChange hv hv0 hv1
  rw [logTurns_eq hn, logTurns_eq ((logChange_const_mul hc hv hv0).trans hn)]

/-- A circle turns once about its centre. -/
theorem logTurns_circle {c : ℂ} (hc : c ≠ 0) :
    logTurns (fun t : I => c * exp (2 * π * Complex.I * t)) = 1 := by
  refine logTurns_eq ?_
  rw [logChange_const_mul hc (by fun_prop) fun t => exp_ne_zero _, logChange_exp_two_pi]
  simp

/-- A closed curve in the plane without the negative ray does not turn about the origin. -/
theorem logTurns_of_mem_slitPlane {v : I → ℂ} (hv : Continuous v) (hvs : ∀ t, v t ∈ slitPlane)
    (hv1 : v 0 = v 1) : logTurns v = 0 :=
  logTurns_eq (by rw [logChange_of_mem_slitPlane hv hvs, hv1]; simp)

/-- The number of turns of a closed curve does not change under a closed factor in the plane without
the negative ray. -/
theorem logTurns_mul_of_mem_slitPlane {v h : I → ℂ} (hv : Continuous v) (hv0 : ∀ t, v t ≠ 0)
    (hh : Continuous h) (hhs : ∀ t, h t ∈ slitPlane) (hv1 : v 0 = v 1) (hh1 : h 0 = h 1) :
    logTurns (fun t => v t * h t) = logTurns v := by
  obtain ⟨n, hn⟩ := exists_int_logChange hv hv0 hv1
  rw [logTurns_eq hn, logTurns_eq]
  rw [logChange_mul hv hv0 hh fun t => slitPlane_ne_zero (hhs t), hn,
    logChange_of_mem_slitPlane hh hhs, hh1, sub_self, add_zero]

/-- The cocycle `Φ` counts the turns about the centre of the chart `d`. -/
def CountsTurns (d : ℂ → M) (Φ : ∀ a b : M, Path a b → Multiplicative ℤ) : Prop :=
  IsCocycleOn {d 0}ᶜ Φ ∧ ∀ {a : M} (p : Path a a) {v : I → ℂ}, (∀ t, v t ≠ 0) →
    (∀ t, p t = d (v t)) → Φ _ _ p = ofAdd (logTurns v)

/-- Some cocycle off the point `x` counts the turns about `x` and is trivial on loops at the end `l`
of the space. -/
def HasTurns (l : Filter M) (x : M) : Prop :=
  ∃ (d : ℂ → M) (Φ : ∀ a b : M, Path a b → Multiplicative ℤ), IsOpenEmbedding d ∧ d 0 = x ∧
    CountsTurns d Φ ∧ ∃ E ∈ l, x ∉ E ∧ ∀ {a : M} (p : Path a a), (∀ t, p t ∈ E) → Φ _ _ p = 1

/-- A curve in the image of an open embedding is the image of a curve. -/
theorem continuous_of_forall_eq {d : ℂ → M} (hd : IsOpenEmbedding d) {a b : M} (p : Path a b)
    {v : I → ℂ} (h : ∀ t, p t = d (v t)) : Continuous v :=
  hd.isEmbedding.continuous_iff.2 (by rw [show d ∘ v = p from funext fun t => (h t).symm]; fun_prop)

/-- A closed curve in the image of an open embedding is the image of a closed curve. -/
theorem eq_of_forall_eq {d : ℂ → M} (hd : IsOpenEmbedding d) {a : M} (p : Path a a)
    {v : I → ℂ} (h : ∀ t, p t = d (v t)) : v 0 = v 1 :=
  hd.injective (by rw [← h, ← h, p.source, p.target])

variable {l : Filter M} {x : M}

/-- Every chart at the point has a cocycle that counts the turns about its centre. -/
theorem HasTurns.exists_countsTurns (h : HasTurns l x) {c : ℂ → M} (hc : IsOpenEmbedding c)
    (hcx : c 0 = x) : ∃ Φ : ∀ a b : M, Path a b → Multiplicative ℤ, CountsTurns c Φ ∧
      ∃ E ∈ l, x ∉ E ∧ ∀ {a : M} (p : Path a a), (∀ t, p t ∈ E) → Φ _ _ p = 1 := by
  obtain ⟨d, Φ, hd, rfl, ⟨hΦ, hΦd⟩, E, hE, hxE, hΦE⟩ := h
  obtain ⟨m, hm'⟩ := exists_int_of_isCocycleOn hΦ (hc.continuous.comp continuous_subtype_val)
    fun z h => z.2 (hc.injective (h.trans hcx.symm))
  have hm : ∀ {a : M} (p : Path a a) {v : I → ℂ}, (∀ t, v t ≠ 0) → (∀ t, p t = c (v t)) →
      Φ _ _ p = ofAdd (m * logTurns v) := fun p v hv hp => hm' p (v := fun t => ⟨v t, hv t⟩)
    ((continuous_of_forall_eq hc p hp).subtype_mk _) (Subtype.ext (eq_of_forall_eq hc p hp)) hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hc.isOpen_range.preimage hd.continuous) 0 ⟨0, hcx⟩
  let w : I → ℂ := fun t => (ε / 2 : ℝ) * exp (2 * π * Complex.I * t)
  have hw : Continuous w := by fun_prop
  have hw0 : ∀ t, w t ≠ 0 := fun t => mul_ne_zero (by exact_mod_cast (half_pos hε).ne')
    (exp_ne_zero _)
  have hw1 : w 1 = w 0 := by simp [w, exp_two_pi_mul_I]
  let p : Path (d (w 0)) (d (w 0)) := ⟨⟨fun t => d (w t), hd.continuous.comp hw⟩, rfl,
    congrArg d hw1⟩
  have hwc : ∀ t, d (w t) ∈ range c := fun t => hball <| by
    rw [mem_ball_zero_iff, norm_mul, norm_exp]
    simp [abs_of_pos hε]
    linarith
  choose v hv using hwc
  have hv0 : ∀ t, v t ≠ 0 := fun t h => hw0 t (hd.injective (by rw [← hv, h, hcx]))
  have h1 := hΦd p hw0 fun t => rfl
  rw [hm p hv0 fun t => (hv t).symm] at h1
  rw [logTurns_circle (by exact_mod_cast (half_pos hε).ne')] at h1
  have h3 : m * m = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (ofAdd.injective h1) with rfl | rfl <;> rfl
  refine ⟨fun a b q => zpowGroupHom m (Φ a b q), ⟨hcx ▸ isCocycleOn_hom hΦ _,
    fun {a} q v hv hq => ?_⟩, E, hE, hxE, fun q hq => ?_⟩
  · refine (congrArg _ (hm q hv hq)).trans (toAdd.injective ?_)
    simp [← mul_assoc, h3]
  · exact (congrArg _ (hΦE q hq)).trans (map_one _)

/-- The number `1 - w / z` is in the slit plane for `z` off the segment from `0` to `w`. -/
theorem one_sub_div_mem_slitPlane {z w : ℂ} (h : z ∉ segment ℝ 0 w) : 1 - w / z ∈ slitPlane := by
  have hz : z ≠ 0 := fun h0 => h (h0 ▸ left_mem_segment ℝ _ _)
  by_contra hs
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
  refine h ?_
  rw [segment_eq_image]
  have h1 : w / z = ((w / z).re : ℂ) := by
    refine Complex.ext rfl ?_
    have := hs.2
    simp at this ⊢
    linarith
  have h2 : 1 ≤ (w / z).re := by
    have := hs.1
    simp at this ⊢
    linarith
  refine ⟨((w / z).re)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ h2⟩, ?_⟩
  simp only [smul_zero, zero_add, real_smul, ofReal_inv, ← h1]
  have hw : w ≠ 0 := fun h0 => by simp [h0] at h2; linarith
  field_simp

/-- The points of one chart. -/
theorem HasTurns.apply [T2Space M] (hl : l ≤ cocompact M) {c : ℂ → M} (hc : IsOpenEmbedding c)
    (h : HasTurns l (c 0)) (w : ℂ) : HasTurns l (c w) := by
  obtain ⟨Φ, ⟨hΦ, hΦc⟩, E, hE, hxE, hΦE⟩ := h.exists_countsTurns hc rfl
  let e := hc.toOpenPartialHomeomorph c
  have he : ∀ z, e.symm (c z) = z := fun z => e.left_inv (mem_univ z)
  have hK : IsCompact (c '' segment ℝ 0 w) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).image hc.continuous
  have hV : IsOpen (c '' {w}ᶜ) := hc.isOpenMap _ isOpen_compl_singleton
  obtain ⟨T, hT, hTv⟩ := exists_isCocycleOn_logTurns (f := fun x => e.symm x - w) (s := c '' {w}ᶜ)
    ((e.continuousOn_symm.mono (by
      rintro _ ⟨z, -, rfl⟩
      exact e.map_source (mem_univ z))).sub continuousOn_const) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [he]
      exact sub_ne_zero.2 hz)
  have hU : (c '' segment ℝ 0 w)ᶜ ⊆ {c 0}ᶜ := fun x hx h =>
    hx ⟨0, left_mem_segment ℝ _ _, (mem_singleton_iff.1 h).symm⟩
  obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_isCocycleOn_union_of_loops hK.isClosed.isOpen_compl hV
    (hΦ.mono hU) hT fun {a} p hp hp' => by
      have hTp := hTv p hp'
      choose v hv hvp using hp'
      have hvs : ∀ t, v t ∉ segment ℝ 0 w := fun t h => hp t ⟨v t, h, hvp t⟩
      have hv0 : ∀ t, v t ≠ 0 := fun t h => hvs t (h ▸ left_mem_segment ℝ _ _)
      have hvc := continuous_of_forall_eq hc p fun t => (hvp t).symm
      have hv1 := eq_of_forall_eq hc p fun t => (hvp t).symm
      rw [hTp, hΦc p hv0 fun t => (hvp t).symm, ← logTurns_mul_of_mem_slitPlane
        (h := fun t => 1 - w / v t) hvc hv0 (continuous_const.sub (continuous_const.div hvc hv0))
        (fun t => one_sub_div_mem_slitPlane (hvs t)) hv1 (by rw [hv1])]
      congr 2 with t
      rw [← hvp, he, mul_sub, mul_one, mul_div_cancel₀ _ (hv0 t)]
  have hUV : (c '' segment ℝ 0 w)ᶜ ∪ c '' {w}ᶜ = {c w}ᶜ := by
    refine Subset.antisymm (union_subset (fun x hx h => hx ⟨w, right_mem_segment ℝ _ _, h.symm⟩) ?_)
      fun x hx => or_iff_not_imp_left.2 fun h => ?_
    · rintro _ ⟨z, hz, rfl⟩ h
      exact hz (hc.injective h)
    · obtain ⟨z, -, rfl⟩ := not_not.1 h
      exact ⟨z, fun h => hx (congrArg c h), rfl⟩
  refine ⟨fun z => c (w + z), Ψ, hc.comp (Homeomorph.addLeft w).isOpenEmbedding, by simp,
    ⟨by simpa [hUV] using hΨ, fun {a} p v hv hp => ?_⟩, E ∩ (c '' segment ℝ 0 w)ᶜ,
    inter_mem hE (hl hK.compl_mem_cocompact), fun h => h.2 ⟨w, right_mem_segment ℝ _ _, rfl⟩,
    fun p hp => (hΨU p fun t => (hp t).2).trans (hΦE p fun t => (hp t).1)⟩
  have hpV : ∀ t, p t ∈ c '' {w}ᶜ := fun t => ⟨w + v t, by simpa using hv t, (hp t).symm⟩
  rw [hΨV p hpV, hTv p hpV]
  congr 2 with t
  rw [hp, he, add_sub_cancel_left]

/-- The points of a connected set of points with charts. -/
theorem HasTurns.of_isPreconnected [T2Space M] (hl : l ≤ cocompact M) {S : Set M}
    (hS : IsPreconnected S) (hc : ∀ y ∈ S, ∃ c : ℂ → M, IsOpenEmbedding c ∧ c 0 = y) {y : M}
    (hx : x ∈ S) (hy : y ∈ S) (h : HasTurns l x) : HasTurns l y := by
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have h1 : IsLocallyConstant fun z : S => HasTurns l z.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      obtain ⟨c, hc, hcz⟩ := hc z z.2
      filter_upwards [continuous_subtype_val.continuousAt.eventually_mem
        (hc.isOpen_range.mem_nhds ⟨0, hcz⟩)] with z' hz'
      obtain ⟨w, hw⟩ := hz'
      rw [← hcz, ← hw]
      refine propext ⟨fun h => ?_, fun h => h.apply hl hc w⟩
      have h2 := HasTurns.apply (c := fun z => c (w + z)) hl
        (hc.comp (Homeomorph.addLeft w).isOpenEmbedding) (by simpa using h) (-w)
      simpa using h2
  exact (h1.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩).mp h

/-- A chart of a subset of the plane gives a chart of the whole plane at each of its points. -/
theorem exists_isOpenEmbedding_ball {N : Set ℂ} {g : N → M} (hg : IsOpenEmbedding g) {p : N}
    (hp : N ∈ 𝓝 p.1) : ∃ (χ : ℂ → N) (h : ℂ → ℝ), IsOpenEmbedding (g ∘ χ) ∧ χ 0 = p ∧ Continuous h ∧
      (∀ z, 0 < h z) ∧ ∀ z, (χ z).1 - p = z * h z := by
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hp
  let u := OpenPartialHomeomorph.univBall p.1 r
  have hu : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = Metric.ball p.1 r := OpenPartialHomeomorph.univBall_target _ hr
  have huN : ∀ z, u z ∈ N := fun z => hrN (hut ▸ u.map_source (hu ▸ mem_univ z))
  have hue : IsOpenEmbedding u := u.isOpenEmbedding hu
  refine ⟨N.codRestrict u huN, fun z => r * (√(1 + ‖z‖ ^ 2))⁻¹, hg.comp
    ⟨.of_comp (hue.continuous.codRestrict huN) continuous_subtype_val hue.isEmbedding, ?_⟩,
    Subtype.ext (OpenPartialHomeomorph.univBall_apply_zero _ _), ?_, fun z => by positivity,
    fun z => ?_⟩
  · rw [range_codRestrict]
    exact hue.isOpen_range.preimage continuous_subtype_val
  · exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun z => by positivity)
  · have h1 : u z = r • OpenPartialHomeomorph.univUnitBall z + p.1 := by
      simp only [u, OpenPartialHomeomorph.univBall, dif_pos hr]
      rfl
    simp [h1, OpenPartialHomeomorph.univUnitBall_apply]
    ring

/-- A closed set in a chart that contains a ray from a point gives a cocycle that counts the turns
about the point and is trivial off the closed set. -/
theorem exists_countsTurns_of_ray [T1Space M] {N : Set ℂ} {g : N → M} (hg : IsOpenEmbedding g)
    {p : N} (hp : N ∈ 𝓝 p.1) {q : ℂ} (hq : q ≠ 0) {K : Set N} (hK : IsClosed (g '' K))
    (hKq : ∀ z : N, ∀ s : ℝ, 0 ≤ s → z.1 = p.1 - s * q → z ∈ K) :
    ∃ (d : ℂ → M) (Φ : ∀ a b : M, Path a b → Multiplicative ℤ), IsOpenEmbedding d ∧ d 0 = g p ∧
      CountsTurns d Φ ∧ (∀ {a : M} (P : Path a a) {v : I → N}, (∀ t, v t ≠ p) →
        (∀ t, P t = g (v t)) → Φ _ _ P = ofAdd (logTurns fun t => (v t).1 - p.1)) ∧
      ∀ {a : M} (P : Path a a), (∀ t, P t ∉ g '' K) → Φ _ _ P = 1 := by
  obtain ⟨χ, h, hd, hχ, hh, hh0, hχh⟩ := exists_isOpenEmbedding_ball hg hp
  have : Nonempty N := ⟨p⟩
  let e := hg.toOpenPartialHomeomorph g
  have he : ∀ z, e.symm (g z) = z := fun z => e.left_inv (mem_univ z)
  obtain ⟨T, hT, hTv⟩ := exists_isCocycleOn_logTurns (f := fun x => (e.symm x).1 - p.1)
    (s := g '' {p}ᶜ) ((continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.mono (by
      rintro _ ⟨z, -, rfl⟩
      exact e.map_source (mem_univ z)))).sub continuousOn_const) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [he]
      exact sub_ne_zero.2 fun h => hz (Subtype.ext h))
  have hTP : ∀ {a : M} (P : Path a a) {v : I → N}, (∀ t, v t ≠ p) → (∀ t, P t = g (v t)) →
      T _ _ P = ofAdd (logTurns fun t => (v t).1 - p.1) := fun {a} P v hv hP => by
    rw [hTv P fun t => ⟨v t, hv t, (hP t).symm⟩]
    simp only [hP, he]
  obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_isCocycleOn_union_of_loops (hg.isOpenMap _
    isOpen_compl_singleton) hK.isOpen_compl hT (isCocycleOn_increment (g '' K)ᶜ fun _ => 1)
    fun {a} P hP hP' => by
      choose v hv hvP using hP
      have hvc : Continuous v := hg.isEmbedding.continuous_iff.2
        (by rw [show g ∘ v = P from funext hvP]; fun_prop)
      have hv1 : v 0 = v 1 := hg.injective (by rw [hvP, hvP, P.source, P.target])
      have hvs : ∀ t, ((v t).1 - p.1) / q ∈ slitPlane := fun t => by
        by_contra hs
        rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
        refine hP' t ⟨v t, hKq _ (-(((v t).1 - p.1) / q).re) (neg_nonneg.2 hs.1) ?_, hvP t⟩
        have h1 : ((((v t).1 - p.1) / q).re : ℂ) = ((v t).1 - p.1) / q := Complex.ext rfl hs.2.symm
        rw [ofReal_neg, h1, neg_mul, div_mul_cancel₀ _ hq]
        ring
      have h0 := logTurns_of_mem_slitPlane (by fun_prop) hvs (by rw [hv1])
      rw [← logTurns_const_mul hq (by fun_prop) (fun t => slitPlane_ne_zero (hvs t))
        (by rw [hv1])] at h0
      simp only [mul_div_cancel₀ _ hq] at h0
      rw [hTP P hv fun t => (hvP t).symm, h0]
      exact (inv_mul_cancel _).symm
  refine ⟨g ∘ χ, Ψ, hd, congrArg g hχ, ⟨hΨ.mono fun y hy => ?_, fun {a} P v hv hP => ?_⟩,
    fun P v hv hP => (hΨU P fun t => ⟨v t, hv t, (hP t).symm⟩).trans (hTP P hv hP),
    fun P hP => (hΨV P hP).trans (inv_mul_cancel _)⟩
  · refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨z, -, rfl⟩ := not_not.1 h
    exact ⟨z, fun h => hy (by rw [mem_singleton_iff.1 h, ← hχ]; rfl), rfl⟩
  · have hvc := continuous_of_forall_eq hd P hP
    have hv1 := eq_of_forall_eq hd P hP
    have hvp : ∀ t, χ (v t) ≠ p := fun t h => hv t (hd.injective (congrArg g (h.trans hχ.symm)))
    rw [hΨU P fun t => ⟨_, hvp t, (hP t).symm⟩, hTP P hvp hP, ← logTurns_mul_of_mem_slitPlane
      (h := fun t => h (v t)) hvc hv (by fun_prop) (fun t => .inl (by simpa using hh0 _)) hv1
      (by rw [hv1])]
    simp only [hχh]

/-- Two cocycles that count the turns about a point give one on the whole space. -/
theorem HasTurns.exists_isCocycleOn_univ [T1Space M] (h : HasTurns l x) {d : ℂ → M}
    (hd : IsOpenEmbedding d) (hdx : d 0 = x) {Θ : ∀ a b : M, Path a b → Multiplicative ℤ}
    (hΘ : CountsTurns d Θ) :
    ∃ Ψ : ∀ a b : M, Path a b → Multiplicative ℤ, IsCocycleOn univ Ψ ∧
      ∃ E ∈ l, x ∉ E ∧ ∀ {a : M} (p : Path a a), (∀ t, p t ∈ E) → Ψ _ _ p = Θ _ _ p := by
  obtain ⟨Φ, ⟨hΦ, hΦd⟩, E, hE, hxE, hΦE⟩ := h.exists_countsTurns hd hdx
  obtain ⟨Ψ, hΨ, hΨU, -⟩ := exists_isCocycleOn_union_of_loops isOpen_compl_singleton hd.isOpen_range
    (hΘ.1.mul (isCocycleOn_hom hΦ invMonoidHom)) (isCocycleOn_increment (range d) fun _ => 1)
    fun {a} p hp hp' => by
      choose v hv using hp'
      have hv0 : ∀ t, v t ≠ 0 := fun t h => hp t (by rw [← hv, h]; rfl)
      rw [hΘ.2 p hv0 fun t => (hv t).symm, hΦd p hv0 fun t => (hv t).symm]
      exact (mul_inv_cancel _).trans (inv_mul_cancel _).symm
  refine ⟨Ψ, ?_, E, hE, hxE, fun p hp => ?_⟩
  · rwa [show {d 0}ᶜ ∪ range d = univ from eq_univ_of_forall fun y =>
      or_iff_not_imp_left.2 fun h => ⟨0, (not_not.1 h).symm⟩] at hΨ
  · rw [hΨU p fun t h => hxE (hdx ▸ (mem_singleton_iff.1 h) ▸ hp t), hΦE p hp]
    simp

end FurtherNotions.TurnCocycle
