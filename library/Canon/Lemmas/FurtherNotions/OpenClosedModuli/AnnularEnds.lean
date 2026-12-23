/-
Integer cocycles with given values on the annular ends of a surface.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.TurnCocycles
import Canon.Lemmas.StatementNotions.OpenModuli.ClosedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Annulus

/-!
# Cocycles with given values on annular ends

Disjoint annuli in a surface run out of it at their outer circles.  If every one of them contains a
point about which a cocycle counts turns that is trivial near these ends, there are cocycles of the
surface with any given values on the circles of the annuli.

## Main results

* `FurtherNotions.TurnCocycle.exists_cocycle_of_annuli`
* `FurtherNotions.TurnCocycle.HasTurns.of_inner`: an annulus that runs out of the surface at its inner
  circle contains such points.
-/

open Set Topology Filter unitInterval VanKampen Complex Multiplicative StatementNotions.OpenModuli
open scoped Real

namespace FurtherNotions.TurnCocycle

variable {M : Type*} [TopologicalSpace M]

/-- The annulus does not contain the origin. -/
theorem norm_pos_of_annulus (z : annulus) : 0 < ‖z.1‖ := one_pos.trans z.2.1

/-- The annulus is a punctured plane. -/
theorem exists_annulus_punctured : ∃ (ρ : ({0}ᶜ : Set ℂ) → annulus) (w : annulus → ({0}ᶜ : Set ℂ))
    (k : annulus → ℝ), Continuous ρ ∧ Continuous w ∧ Continuous k ∧ (∀ z, ρ (w z) = z) ∧
      ∀ z, 0 < k z ∧ (w z).1 = z.1 * k z := by
  have hr : ∀ z : ({0}ᶜ : Set ℂ), z.1 * ((1 + 8 * ‖z.1‖) / (1 + ‖z.1‖) / ‖z.1‖ : ℝ) ∈ annulus :=
    fun z => by
      have h0 : 0 < ‖z.1‖ := norm_pos_iff.2 z.2
      have h1 : ‖z.1 * ((1 + 8 * ‖z.1‖) / (1 + ‖z.1‖) / ‖z.1‖ : ℝ)‖ =
          (1 + 8 * ‖z.1‖) / (1 + ‖z.1‖) := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
        field_simp
      show 1 < ‖_‖ ∧ ‖_‖ < 8
      rw [h1, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      constructor <;> linarith
  have h0 : ∀ z : ({0}ᶜ : Set ℂ), ‖z.1‖ ≠ 0 := fun z => norm_ne_zero_iff.2 z.2
  have h1 : ∀ z : ({0}ᶜ : Set ℂ), 1 + ‖z.1‖ ≠ 0 := fun z => by positivity
  have h2 : ∀ z : annulus, ‖z.1‖ ≠ 0 := fun z => (norm_pos_of_annulus z).ne'
  have h3 : ∀ z : annulus, 8 - ‖z.1‖ ≠ 0 := fun z => (sub_pos.2 z.2.2).ne'
  have h4 : ∀ z : annulus, 0 < (‖z.1‖ - 1) / (8 - ‖z.1‖) / ‖z.1‖ := fun z =>
    div_pos (div_pos (sub_pos.2 z.2.1) (sub_pos.2 z.2.2)) (norm_pos_of_annulus z)
  have h5 : Continuous fun z : annulus => (‖z.1‖ - 1) / (8 - ‖z.1‖) / ‖z.1‖ := by
    fun_prop (disch := assumption)
  refine ⟨fun z => ⟨_, hr z⟩, fun z => ⟨z.1 * ((‖z.1‖ - 1) / (8 - ‖z.1‖) / ‖z.1‖ : ℝ),
    mul_ne_zero (norm_ne_zero_iff.1 (h2 z)) (ofReal_ne_zero.2 (h4 z).ne')⟩, _,
    Continuous.subtype_mk (by fun_prop (disch := assumption)) _, Continuous.subtype_mk
    (continuous_subtype_val.mul (continuous_ofReal.comp h5)) _, h5, fun z => Subtype.ext ?_,
    fun z => ⟨h4 z, rfl⟩⟩
  have h6 : ‖z.1 * ((‖z.1‖ - 1) / (8 - ‖z.1‖) / ‖z.1‖ : ℝ)‖ = (‖z.1‖ - 1) / (8 - ‖z.1‖) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (h4 z).le]
    field_simp [h2 z]
  have h7 : 1 + (‖z.1‖ - 1) / (8 - ‖z.1‖) = 7 / (8 - ‖z.1‖) := by
    field_simp [h3 z]
    ring
  have h8 : 1 + 8 * ((‖z.1‖ - 1) / (8 - ‖z.1‖)) = 7 * ‖z.1‖ / (8 - ‖z.1‖) := by
    field_simp [h3 z]
    ring
  have h9 : ‖z.1‖ - 1 ≠ 0 := (sub_pos.2 z.2.1).ne'
  dsimp only
  rw [h6, h7, h8, mul_assoc, ← ofReal_mul]
  convert mul_one z.1
  rw [ofReal_eq_one]
  field_simp [h2 z, h3 z]

/-- The value of a cocycle on closed curves in an annulus is a multiple of the number of turns. -/
theorem exists_int_of_annulus {s : Set M} {Φ : ∀ a b : M, Path a b → Multiplicative ℤ}
    (hΦ : IsCocycleOn s Φ) {g : annulus → M} (hg : Continuous g) (hgs : ∀ z, g z ∈ s) :
    ∃ m : ℤ, ∀ {a : M} (P : Path a a) {v : I → annulus}, Continuous v → v 0 = v 1 →
      (∀ t, P t = g (v t)) → Φ _ _ P = ofAdd (m * logTurns fun t => (v t).1) := by
  obtain ⟨ρ, w, k, hρ, hw, hk, hρw, hwk⟩ := exists_annulus_punctured
  obtain ⟨m, hm⟩ := exists_int_of_isCocycleOn hΦ (hg.comp hρ) fun _ => hgs _
  refine ⟨m, fun {a} P v hv hv1 hP => ?_⟩
  rw [hm P (hw.comp hv) (congrArg w hv1) fun t => (hP t).trans (congrArg g (hρw _).symm),
    ← logTurns_mul_of_mem_slitPlane (h := fun t => k (v t)) (by fun_prop)
    (fun t => norm_pos_iff.1 (norm_pos_of_annulus _)) (by fun_prop)
    (fun t => .inl (by simpa using (hwk (v t)).1)) (by rw [hv1]) (by rw [hv1])]
  simp only [Function.comp, (hwk _).2]

/-- The neighbourhoods of the outer circle in the annulus. -/
theorem mem_outerEnd {S : Set annulus} : S ∈ comap (fun z : annulus => ‖z.1‖) (𝓝[<] 8) ↔
    ∃ r < 8, ∀ z : annulus, r < ‖z.1‖ → z ∈ S := by
  constructor
  · rintro ⟨T, hT, hTS⟩
    obtain ⟨r, hr, hrT⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hT
    exact ⟨r, hr, fun z hz => hTS (hrT ⟨hz, z.2.2⟩)⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨Ioo r 8, Ioo_mem_nhdsLT hr, fun z hz => h z hz.1⟩

/-- The outer part of an annulus that runs out of a space is closed. -/
theorem isClosed_image_annulus [T2Space M] [WeaklyLocallyCompactSpace M] {g : annulus → M}
    (hg : Continuous g) (hgl : Tendsto g (comap (fun z => ‖z.1‖) (𝓝[<] 8)) (cocompact M)) {r : ℝ}
    (hr : 1 < r) : IsClosed (g '' {z | r ≤ ‖z.1‖}) := by
  have hA : IsClosed {z : annulus | r ≤ ‖z.1‖} := isClosed_le continuous_const (by fun_prop)
  have h := isClosed_exists_eq (B := Unit) (c := fun _ => g) (hg.comp continuous_snd) hA
    (fun S hS => ?_) (.of_forall fun _ _ _ => rfl) fun _ => hgl
  · exact h.preimage (Continuous.prodMk_right ())
  · obtain ⟨s, hs, hsS⟩ := mem_outerEnd.1 hS
    refine mem_inf_principal.2 (mem_of_superset (IsCompact.compl_mem_cocompact
      (s := {z : annulus | ‖z.1‖ ∈ Icc r s}) (Subtype.isCompact_iff.2 ?_)) ?_)
    · convert (isCompact_closedBall (0 : ℂ) s).inter_left (isClosed_le continuous_const
        continuous_norm : IsClosed {z : ℂ | r ≤ ‖z‖})
      ext z
      simp only [mem_image, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq]
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
        fun hz => ⟨⟨z, hr.trans_le hz.1, hz.2.trans_lt hs⟩, hz, rfl⟩⟩
    · exact fun z hz hrz => hsS z (not_le.1 fun h => hz ⟨hrz, h⟩)

/-- The circles in the annulus about its centre. -/
theorem exists_circle {r : ℝ} (hr : 1 < r) (hr' : r < 8) : ∃ v : I → annulus, Continuous v ∧
    v 0 = v 1 ∧ (∀ t, ‖(v t).1‖ = r) ∧ logTurns (fun t => (v t).1) = 1 := by
  have h0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have h1 : ∀ t : I, ‖r * exp (2 * π * Complex.I * t)‖ = r := fun t => by
    rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (by linarith)]
    simp
  refine ⟨fun t => ⟨r * exp (2 * π * Complex.I * t), by rwa [h1], by rwa [h1]⟩,
    Continuous.subtype_mk (by fun_prop) _, Subtype.ext (by simp [exp_two_pi_mul_I]), h1,
    logTurns_circle h0⟩

/-- The values of a cocycle on closed curves in an annulus are determined near its end. -/
theorem eq_of_outerEnd {Ψ : ∀ a b : M, Path a b → Multiplicative ℤ} (hΨ : IsCocycleOn univ Ψ)
    {g : annulus → M} (hg : Continuous g) {r : ℝ} (hr : r < 8) {m : ℤ}
    (h : ∀ {a : M} (P : Path a a) {v : I → annulus}, Continuous v → v 0 = v 1 →
      (∀ t, P t = g (v t)) → (∀ t, r < ‖(v t).1‖) → Ψ _ _ P = ofAdd (m * logTurns fun t => (v t).1))
    {a : M} (P : Path a a) {v : I → annulus} (hv : Continuous v) (hv1 : v 0 = v 1)
    (hP : ∀ t, P t = g (v t)) : Ψ _ _ P = ofAdd (m * logTurns fun t => (v t).1) := by
  obtain ⟨m', hm'⟩ := exists_int_of_annulus hΨ hg fun _ => mem_univ _
  obtain ⟨r', hr', hr8⟩ := exists_between (max_lt (by norm_num : (1 : ℝ) < 8) hr)
  obtain ⟨u, hu, hu1, hur, hut⟩ := exists_circle ((le_max_left _ _).trans_lt hr') hr8
  let Q : Path (g (u 0)) (g (u 0)) := ⟨⟨_, hg.comp hu⟩, rfl, congrArg g hu1.symm⟩
  have h1 := (hm' Q hu hu1 fun _ => rfl).symm.trans (h Q hu hu1 (fun _ => rfl) fun t =>
    (hur t).symm ▸ (le_max_right _ _).trans_lt hr')
  rw [hut, mul_one, mul_one] at h1
  rw [hm' P hv hv1 hP, ofAdd.injective h1]

variable {ι : Type*} {g : ι → annulus → M}

/-- The end of the space at the outer circles of the annuli. -/
noncomputable def outerEnds {M : Type*} (g : ι → annulus → M) : Filter M :=
  ⨆ k, map (g k) (comap (fun z => ‖z.1‖) (𝓝[<] 8))

/-- The neighbourhoods of the outer circles. -/
theorem mem_outerEnds {M : Type*} {g : ι → annulus → M} {E : Set M} : E ∈ outerEnds g ↔
    ∀ k, ∃ r < 8, ∀ z : annulus, r < ‖z.1‖ → g k z ∈ E := by
  simp only [outerEnds, mem_iSup, mem_map]
  exact forall_congr' fun k => mem_outerEnd

/-- In an annulus that runs out of the space at its outer circle, there is a cocycle that counts the
turns about a point and is trivial off the part of the annulus outside the point. -/
theorem exists_countsTurns_of_annulus [T2Space M] [WeaklyLocallyCompactSpace M] {g : annulus → M}
    (hg : IsOpenEmbedding g) (hgl : Tendsto g (comap (fun z => ‖z.1‖) (𝓝[<] 8)) (cocompact M))
    (p : annulus) : ∃ (d : ℂ → M) (Φ : ∀ a b : M, Path a b → Multiplicative ℤ),
      IsOpenEmbedding d ∧ d 0 = g p ∧ CountsTurns d Φ ∧
        (∀ {a : M} (P : Path a a) {v : I → annulus}, (∀ t, v t ≠ p) → (∀ t, P t = g (v t)) →
          Φ _ _ P = ofAdd (logTurns fun t => (v t).1 - p.1)) ∧
        ∀ {a : M} (P : Path a a), (∀ t, P t ∈ (g '' {z | ‖p.1‖ ≤ ‖z.1‖})ᶜ) → Φ _ _ P = 1 :=
  exists_countsTurns_of_ray hg (isOpen_annulus.mem_nhds p.2)
    (neg_ne_zero.2 (norm_pos_iff.1 (norm_pos_of_annulus p)))
    (isClosed_image_annulus hg.continuous hgl p.2.1) fun z s hs hz => by
      have h1 : z.1 = (1 + s : ℝ) * p.1 := by
        rw [hz]
        push_cast
        ring
      simp only [mem_ofPred_eq, h1, norm_mul, norm_real, Real.norm_eq_abs]
      exact le_mul_of_one_le_left (norm_nonneg _) ((le_abs_self _).trans' (by linarith))

/-- Cocycles that count the turns about the outer circle of one annulus. -/
theorem HasTurns.exists_of_annuli [T2Space M] [WeaklyLocallyCompactSpace M]
    (hg : ∀ k, IsOpenEmbedding (g k)) (hgl : outerEnds g ≤ cocompact M)
    (hne : ∀ k k', k ≠ k' → ∀ z w, g k z ≠ g k' w) {k : ι} {p : annulus}
    (h : HasTurns (outerEnds g) (g k p)) : ∃ Ψ : ∀ a b : M, Path a b → Multiplicative ℤ,
      IsCocycleOn univ Ψ ∧ (∀ {a : M} (P : Path a a) {v : I → annulus}, Continuous v → v 0 = v 1 →
        (∀ t, P t = g k (v t)) → Ψ _ _ P = ofAdd (1 * logTurns fun t => (v t).1)) ∧
      ∀ k' ≠ k, ∀ {a : M} (P : Path a a) {v : I → annulus}, Continuous v → v 0 = v 1 →
        (∀ t, P t = g k' (v t)) → Ψ _ _ P = ofAdd (0 * logTurns fun t => (v t).1) := by
  obtain ⟨d, Θ, hd, hdp, hΘ, hΘk, hΘ0⟩ :=
    exists_countsTurns_of_annulus (hg k) ((map_mono (le_iSup _ k)).trans hgl) p
  obtain ⟨Ψ, hΨ, E, hE, -, hΨE⟩ := h.exists_isCocycleOn_univ hd hdp hΘ
  rw [mem_outerEnds] at hE
  refine ⟨Ψ, hΨ, ?_, fun k' hk => ?_⟩
  · obtain ⟨r, hr, hrE⟩ := hE k
    refine eq_of_outerEnd hΨ (hg k).continuous (max_lt hr p.2.2) fun {a} P v hv hv1 hP hvr => ?_
    have h1 : ∀ t, (v t).1 ≠ 0 := fun t => norm_pos_iff.1 (norm_pos_of_annulus _)
    rw [hΨE P fun t => hP t ▸ hrE _ ((le_max_left _ _).trans_lt (hvr t)), hΘk P (fun t h => ?_) hP,
      ← logTurns_mul_of_mem_slitPlane (h := fun t => 1 - p.1 / v t) (by fun_prop) h1 (by fun_prop)
      (fun t => .inl ?_) (by rw [hv1]) (by rw [hv1]), one_mul]
    · congr 2 with t
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (h1 t)]
    · have h2 : ‖p.1 / (v t).1‖ < 1 := by
        rw [norm_div]
        exact (div_lt_one (norm_pos_of_annulus _)).2 ((le_max_right _ _).trans_lt (hvr t))
      simpa using (re_le_norm _).trans_lt h2
    · exact ((le_max_right _ _).trans_lt (hvr t)).ne' (by rw [h])
  · obtain ⟨r, hr, hrE⟩ := hE k'
    refine eq_of_outerEnd hΨ (hg k').continuous hr fun {a} P v hv hv1 hP hvr => ?_
    rw [hΨE P fun t => hP t ▸ hrE _ (hvr t), hΘ0 P fun t h => ?_, zero_mul]
    · rfl
    · obtain ⟨z, -, hz⟩ := h
      exact hne _ _ hk _ _ ((hP t).symm.trans hz.symm)

/-- There are cocycles with given values on the outer circles of annuli. -/
theorem exists_cocycle_of_annuli [T2Space M] [WeaklyLocallyCompactSpace M] [Finite ι]
    (hg : ∀ k, IsOpenEmbedding (g k)) (hgl : outerEnds g ≤ cocompact M)
    (hne : ∀ k k', k ≠ k' → ∀ z w, g k z ≠ g k' w) (h : ∀ k, ∃ p, HasTurns (outerEnds g) (g k p))
    (w : ι → ℤ) : ∃ Ψ : ∀ a b : M, Path a b → Multiplicative ℤ, IsCocycleOn univ Ψ ∧
      ∀ k {a : M} (P : Path a a) {v : I → annulus}, Continuous v → v 0 = v 1 →
        (∀ t, P t = g k (v t)) → Ψ _ _ P = ofAdd (w k * logTurns fun t => (v t).1) := by
  have := Fintype.ofFinite ι
  choose p hp using h
  choose Ψ hΨ hΨ1 hΨ0 using fun k => (hp k).exists_of_annuli hg hgl hne
  refine ⟨fun a b P => ∏ k, Ψ k a b P ^ w k, ⟨fun P Q hP hQ => ?_, fun P Q hP hQ hPQ => ?_⟩,
    fun k {a} P v hv hv1 hP => ?_⟩
  · simp only [(hΨ _).1 P Q hP hQ, mul_zpow, Finset.prod_mul_distrib]
  · simp only [(hΨ _).2 P Q hP hQ hPQ]
  · dsimp only
    rw [Finset.prod_eq_single k (fun k' _ hk => by rw [hΨ0 k' k hk.symm P hv hv1 hP]; simp)
      fun hk => (hk (Finset.mem_univ k)).elim, hΨ1 k P hv hv1 hP, one_mul]
    rfl

/-- The inversion of the annulus, which exchanges its two ends. -/
noncomputable def invAnnulus : annulus ≃ₜ annulus :=
  have hn : ∀ z : annulus, ‖8 / z.1‖ = 8 / ‖z.1‖ := fun z => by simp
  have hm : ∀ z : annulus, 8 / z.1 ∈ annulus := fun z => by
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [hn, lt_div_iff₀ (norm_pos_of_annulus z), div_lt_iff₀ (norm_pos_of_annulus z)]
    constructor <;> linarith [z.2.1, z.2.2]
  have h0 : ∀ z : annulus, z.1 ≠ 0 := fun z => norm_pos_iff.1 (norm_pos_of_annulus z)
  have hc : Continuous fun z : annulus => (⟨8 / z.1, hm z⟩ : annulus) :=
    (continuous_const.div continuous_subtype_val h0).subtype_mk _
  { toFun := fun z => ⟨8 / z.1, hm z⟩
    invFun := fun z => ⟨8 / z.1, hm z⟩
    left_inv := fun z => Subtype.ext (div_div_cancel₀ (by norm_num))
    right_inv := fun z => Subtype.ext (div_div_cancel₀ (by norm_num))
    continuous_toFun := hc
    continuous_invFun := hc }

/-- The inversion inverts distances from the centre. -/
theorem norm_invAnnulus (z : annulus) : ‖(invAnnulus z).1‖ = 8 / ‖z.1‖ := by
  simp [invAnnulus]

/-- The inversion is an involution. -/
theorem invAnnulus_invAnnulus (z : annulus) : invAnnulus (invAnnulus z) = z :=
  invAnnulus.left_inv z

/-- The inversion carries the outer end to the inner one. -/
theorem tendsto_invAnnulus : Tendsto invAnnulus (comap (fun z => ‖z.1‖) (𝓝[<] 8))
    (comap (fun z => ‖z.1‖) (𝓝[>] 1)) := by
  refine tendsto_comap_iff.2 ?_
  rw [show (fun z : annulus => ‖z.1‖) ∘ invAnnulus = (fun r => 8 / r) ∘ fun z => ‖z.1‖ from
    funext norm_invAnnulus]
  refine Tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) tendsto_comap
  · have h1 : Tendsto (fun r : ℝ => 8 / r) (𝓝 8) (𝓝 (8 / 8)) :=
      tendsto_const_nhds.div tendsto_id (by norm_num)
    rw [div_self (by norm_num)] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 8 by norm_num)] with r hr
    exact (one_lt_div hr.1).2 hr.2

/-- The points of an annulus that runs out of the space at its inner circle. -/
theorem HasTurns.of_inner [T2Space M] [WeaklyLocallyCompactSpace M] {h : annulus → M}
    (hh : IsOpenEmbedding h)
    (hhl : Tendsto h (comap (fun z => ‖z.1‖) (𝓝[>] 1)) (cocompact M))
    (hle : ∀ k z w, h z = g k w → ‖w.1‖ ≤ ‖z.1‖) (p : annulus) :
    HasTurns (outerEnds g) (h p) := by
  have hp : (h ∘ invAnnulus) (invAnnulus p) = h p := congrArg h (invAnnulus_invAnnulus p)
  obtain ⟨d, Θ, hd, hdp, hΘ, -, hΘ0⟩ := exists_countsTurns_of_annulus
    (hh.comp invAnnulus.isOpenEmbedding) (hhl.comp tendsto_invAnnulus) (invAnnulus p)
  refine ⟨d, Θ, hd, hdp.trans hp, hΘ, _, mem_outerEnds.2 fun k => ⟨‖p.1‖, p.2.2, fun w hw => ?_⟩,
    not_not.2 ⟨_, le_refl ‖(invAnnulus p).1‖, hp⟩, hΘ0⟩
  rintro ⟨z, hz, e⟩
  have h1 := hle k _ w e
  have h2 : 8 / ‖p.1‖ ≤ ‖z.1‖ := (norm_invAnnulus p).symm.trans_le hz
  rw [norm_invAnnulus, le_div_iff₀ (norm_pos_of_annulus z)] at h1
  rw [div_le_iff₀ (norm_pos_of_annulus p)] at h2
  nlinarith [norm_pos_of_annulus z]

end FurtherNotions.TurnCocycle
