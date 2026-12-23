/-
Crossing charts joined by an embedding of surfaces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.AxisSigns
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarSignFamily

/-!
# Crossing charts joined by an embedding

An embedding of one surface in another that carries the two curves of a crossing to those of a
crossing reads in crossing charts as a map that keeps the axes.  A path that starts along an end
of the crossing is carried to one that starts along the end turned by the signs of this map.

## Main definitions

* `FloerTheory.BorderedUniqueness.Stabilised.flatChart`: a chart of a surface, taken as a subset
  of itself, as a chart of the surface.
* `FloerTheory.BorderedUniqueness.Stabilised.endRay`: the start of an end.
* `FloerTheory.BorderedUniqueness.Stabilised.StartsAlong`: paths that start along an end.

## Main results

* `exists_keepsAxes`: the change of coordinates keeps the axes.
* `signs_eq_one`: the signs along two known ends.
* `StartsAlong.map`: paths starting along an end are carried to paths starting along one.
* `StartsAlong.exists_endRay_subset`: such a path covers the start of its end.
-/

open Set Metric Filter Topology HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A chart of a surface, taken as a subset of itself, as a chart of the surface. -/
def flatChart (c : OpenPartialHomeomorph (univ : Set M) ℂ) : OpenPartialHomeomorph M ℂ :=
  (Homeomorph.Set.univ M).symm.transOpenPartialHomeomorph c

/-- Its inverse is that of the chart. -/
theorem flatChart_symm_apply (c : OpenPartialHomeomorph (univ : Set M) ℂ) (z : ℂ) :
    (flatChart c).symm z = ((c.symm z : (univ : Set M)) : M) :=
  rfl

/-- It has the same target. -/
theorem flatChart_target (c : OpenPartialHomeomorph (univ : Set M) ℂ) :
    (flatChart c).target = c.target := by
  simp [flatChart]

/-- A point on a half axis inside the unit disc. -/
theorem mul_I_pow_mem_ball {s r : ℝ} (hs : 0 < s) (hr : s < r) (j : ZMod 4) :
    (s : ℂ) * Complex.I ^ j.val ∈ ball (0 : ℂ) r := by
  simpa [abs_of_pos hs] using hr

/-- The half axes are apart. -/
theorem eq_of_mul_I_pow_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {i j : ZMod 4}
    (h : (s : ℂ) * Complex.I ^ i.val = (t : ℂ) * Complex.I ^ j.val) : i = j := by
  have hn : s = t := by simpa [abs_of_pos hs, abs_of_pos ht] using congrArg norm h
  subst hn
  have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') h
  have hz : ∀ k : ZMod 4, Complex.I ^ k.val = 1 → k = 0 := by
    intro k hk
    rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl
    · rfl
    all_goals exfalso
    · rw [show (1 : ZMod 4).val = 1 from rfl, pow_one] at hk
      simpa using congrArg Complex.re hk
    · rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq] at hk
      norm_num at hk
    · rw [show (3 : ZMod 4).val = 3 from rfl, Complex.I_pow_three] at hk
      simpa using congrArg Complex.re hk
  refine sub_eq_zero.1 (hz _ (mul_right_cancel₀ (pow_ne_zero j.val Complex.I_ne_zero) ?_))
  have hv : ((i - j).val + j.val) % 4 = i.val := by
    rw [← ZMod.val_add (n := 4), sub_add_cancel]
  rw [one_mul, ← pow_add, Complex.I_pow_eq_pow_mod, hv]
  exact h1

/-- The start of the end `j` of a chart, as far as `δ`. -/
def endRay (D : OpenPartialHomeomorph M ℂ) (j : ZMod 4) (δ : ℝ) : Set M :=
  (fun s : ℝ => D.symm ((s : ℂ) * Complex.I ^ j.val)) '' Ioo 0 δ

/-- The path `η` starts at the centre of the chart along its end `j`. -/
def StartsAlong (D : OpenPartialHomeomorph M ℂ) (j : ZMod 4) (η : ℝ → M) : Prop :=
  Tendsto η (𝓝[>] 0) (𝓝 (D.symm 0)) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1, η t = D.symm ((r : ℂ) * Complex.I ^ j.val)

section Ray

variable {D : OpenPartialHomeomorph M ℂ} (hD : D.target = ball 0 1) {j : ZMod 4} {δ : ℝ}
include hD

/-- Such a start is connected. -/
theorem isPreconnected_endRay (hδ : δ ≤ 1) : IsPreconnected (endRay D j δ) := by
  refine isPreconnected_Ioo.image _ (D.continuousOn_symm.comp (by fun_prop) fun s hs => ?_)
  rw [hD]
  exact mul_I_pow_mem_ball hs.1 (hs.2.trans_le hδ) j

/-- The centre is in its closure. -/
theorem centre_mem_closure_endRay (hδ : 0 < δ) : D.symm 0 ∈ closure (endRay D j δ) := by
  have h0 : (0 : ℂ) ∈ D.target := hD ▸ mem_ball_self one_pos
  have hin : ContinuousAt (fun s : ℝ => (s : ℂ) * Complex.I ^ j.val) 0 := by fun_prop
  have hc : ContinuousAt (fun s : ℝ => D.symm ((s : ℂ) * Complex.I ^ j.val)) 0 :=
    ContinuousAt.comp (g := D.symm) (f := fun s : ℝ => (s : ℂ) * Complex.I ^ j.val)
      (by simpa using D.continuousAt_symm h0) hin
  have := hc.continuousWithinAt.mem_closure_image (s := Ioo 0 δ)
    (show (0 : ℝ) ∈ closure (Ioo 0 δ) by rw [closure_Ioo hδ.ne]; exact left_mem_Icc.2 hδ.le)
  simpa [endRay] using this

/-- The starts of two ends are apart. -/
theorem disjoint_endRay {i : ZMod 4} (hij : i ≠ j) {δ' : ℝ} (hδ : δ ≤ 1) (hδ' : δ' ≤ 1) :
    Disjoint (endRay D i δ') (endRay D j δ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  refine hij (eq_of_mul_I_pow_eq hs.1 ht.1 (D.symm.injOn ?_ ?_ he.symm))
  · rw [D.symm_source, hD]
    exact mul_I_pow_mem_ball hs.1 (hs.2.trans_le hδ') i
  · rw [D.symm_source, hD]
    exact mul_I_pow_mem_ball ht.1 (ht.2.trans_le hδ) j

variable {η : ℝ → M} (hη : StartsAlong D j η)
include hη

/-- Near its start the path is near the centre. -/
theorem StartsAlong.eventually_lt {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ r ∈ Ioo (0 : ℝ) (min ρ 1), η t = D.symm ((r : ℂ) * Complex.I ^ j.val) := by
  have h0 : (0 : ℂ) ∈ D.target := hD ▸ mem_ball_self one_pos
  have hlim : Tendsto (fun t => ‖D (η t)‖) (𝓝[>] 0) (𝓝 0) := by
    have := ((D.continuousAt (D.map_target h0)).tendsto.comp hη.1).norm
    rwa [D.right_inv h0, norm_zero] at this
  filter_upwards [hη.2, hlim.eventually (Iio_mem_nhds (lt_min hρ one_pos))] with t ⟨r, hr, he⟩ ht
  refine ⟨r, ⟨hr.1, ?_⟩, he⟩
  rw [he, D.right_inv (hD ▸ mul_I_pow_mem_ball hr.1 hr.2 j)] at ht
  simpa [abs_of_pos hr.1] using ht

/-- The path covers the start of its end. -/
theorem StartsAlong.exists_endRay_subset {ε : ℝ} (hε : 0 < ε) (hc : ContinuousOn η (Ioo 0 ε)) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, endRay D j δ ⊆ η '' Ioo 0 ε := by
  obtain ⟨u, hu, hon⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (inter_mem (Ioo_mem_nhdsGT hε) (hη.eventually_lt hD one_pos))
  set t₀ := u / 2 with ht₀
  have hmem : t₀ ∈ Ioo 0 u := ⟨half_pos hu, half_lt_self hu⟩
  obtain ⟨hlt₀, r₀, hr₀, he₀⟩ := hon hmem
  refine ⟨r₀, ⟨hr₀.1, (hr₀.2.trans_le (min_le_right _ _)).le⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hnorm : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) (min 1 1) →
      ‖D (D.symm ((r : ℂ) * Complex.I ^ j.val))‖ = r := fun {r} hr => by
    rw [D.right_inv (hD ▸ mul_I_pow_mem_ball hr.1 (hr.2.trans_le (min_le_left _ _)) j)]
    simp [abs_of_pos hr.1]
  have hlim : Tendsto (fun t => ‖D (η t)‖) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℂ) ∈ D.target := hD ▸ mem_ball_self one_pos
    have := ((D.continuousAt (D.map_target h0)).tendsto.comp hη.1).norm
    rwa [D.right_inv h0, norm_zero] at this
  obtain ⟨t₁, ht₁, hts⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 t₀ from Ioo_mem_nhdsGT hmem.1).and
      (hlim.eventually (Iio_mem_nhds hs.1))).exists
  have hsub : Icc t₁ t₀ ⊆ Ioo 0 u := fun t ht =>
    ⟨ht₁.1.trans_le ht.1, ht.2.trans_lt hmem.2⟩
  have hcont : ContinuousOn (fun t => ‖D (η t)‖) (Icc t₁ t₀) := by
    refine (D.continuousOn.comp (hc.mono fun t ht => (hon (hsub ht)).1) fun t ht => ?_).norm
    obtain ⟨-, r, hr, he⟩ := hon (hsub ht)
    rw [he]
    exact D.map_target (hD ▸ mul_I_pow_mem_ball hr.1 (hr.2.trans_le (min_le_left _ _)) j)
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc ht₁.2.le hcont
    ⟨hts.le, by rw [he₀, hnorm hr₀]; exact hs.2.le⟩
  obtain ⟨htε, r, hr, he⟩ := hon (hsub ht)
  refine ⟨t, htε, ?_⟩
  simp only [he, hnorm hr] at hte
  rw [he, hte]

end Ray

section Transition

variable {f : OpenPartialHomeomorph M M'} {D : OpenPartialHomeomorph M ℂ}
  {D' : OpenPartialHomeomorph M' ℂ}

/-- The embedding read in the two charts. -/
def transitionMap (f : OpenPartialHomeomorph M M') (D : OpenPartialHomeomorph M ℂ)
    (D' : OpenPartialHomeomorph M' ℂ) (z : ℂ) : ℂ :=
  D' (f (D.symm z))

/-- On the disc of radius `ρ` the embedding is defined and has values in the second chart. -/
def IsTransitionRadius (f : OpenPartialHomeomorph M M') (D : OpenPartialHomeomorph M ℂ)
    (D' : OpenPartialHomeomorph M' ℂ) (ρ : ℝ) : Prop :=
  ρ ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) ρ, D.symm z ∈ f.source ∧ f (D.symm z) ∈ D'.source

/-- **The change of coordinates keeps the axes.** -/
theorem exists_keepsAxes (hD : D.target = ball 0 1) (hD' : D'.target = ball 0 1)
    (hf : D.symm 0 ∈ f.source) (hc : f (D.symm 0) = D'.symm 0) {L U : Set M} {L' U' : Set M'}
    (hL : ∀ x ∈ f.source, f x ∈ L' ↔ x ∈ L) (hU : ∀ x ∈ f.source, f x ∈ U' ↔ x ∈ U)
    (hax : ∀ z ∈ ball (0 : ℂ) 1, (D.symm z ∈ L ↔ z.im = 0) ∧ (D.symm z ∈ U ↔ z.re = 0))
    (hax' : ∀ z ∈ ball (0 : ℂ) 1, (D'.symm z ∈ L' ↔ z.im = 0) ∧ (D'.symm z ∈ U' ↔ z.re = 0)) :
    ∃ ρ, IsTransitionRadius f D D' ρ ∧ KeepsAxes (transitionMap f D D') ρ := by
  have h0 : (0 : ℂ) ∈ D.target := hD ▸ mem_ball_self one_pos
  have h0' : (0 : ℂ) ∈ D'.target := hD' ▸ mem_ball_self one_pos
  have hopen := ((D.symm.trans f).trans D').open_source
  have hmem : (0 : ℂ) ∈ ((D.symm.trans f).trans D').source :=
    ⟨⟨h0, hf⟩, show f (D.symm 0) ∈ D'.source from hc ▸ D'.map_target h0'⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hopen 0 hmem
  have hρ1 : ball (0 : ℂ) (min ρ 1) ⊆ ((D.symm.trans f).trans D').source :=
    (ball_subset_ball (min_le_left _ _)).trans hsub
  refine ⟨min ρ 1, ⟨min_le_right _ _, fun z hz => ⟨(hρ1 hz).1.2, (hρ1 hz).2⟩⟩,
    lt_min hρ one_pos, (((D.symm.trans f).trans D').continuousOn.mono hρ1),
    (((D.symm.trans f).trans D').injOn.mono hρ1), ?_, fun z hz => ?_, fun z hz => ?_⟩
  · show D' (f (D.symm 0)) = 0
    rw [hc, D'.right_inv h0']
  all_goals
    have hs : D.symm z ∈ f.source := (hρ1 hz).1.2
    have hd : f (D.symm z) ∈ D'.source := (hρ1 hz).2
    have hT : transitionMap f D D' z ∈ ball (0 : ℂ) 1 := hD' ▸ D'.map_source hd
    have he : D'.symm (transitionMap f D D' z) = f (D.symm z) := D'.left_inv hd
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (min_le_right _ _) hz
  · rw [← (hax' _ hT).1, he, hL _ hs, (hax z hz1).1]
  · rw [← (hax' _ hT).2, he, hU _ hs, (hax z hz1).2]

variable {ρ : ℝ} (hrad : IsTransitionRadius f D D' ρ)
include hrad

/-- The embedding is the change of coordinates read back. -/
theorem IsTransitionRadius.symm_transitionMap {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) :
    D'.symm (transitionMap f D D' z) = f (D.symm z) :=
  D'.left_inv (hrad.2 z hz).2

/-- Its values are in the unit disc. -/
theorem IsTransitionRadius.transitionMap_mem (hD' : D'.target = ball 0 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ρ) : transitionMap f D D' z ∈ ball (0 : ℂ) 1 :=
  hD' ▸ D'.map_source (hrad.2 z hz).2

variable (hD : D.target = ball 0 1) (hD' : D'.target = ball 0 1)
  (hc : f (D.symm 0) = D'.symm 0) {j : ZMod 4} {η : ℝ → M} {e : ℤ}
  (hk : KeepsAxes (transitionMap f D D') ρ) (he : e = 1 ∨ e = -1)
  (hre : ∀ z ∈ ball (0 : ℂ) ρ, z.re ≠ 0 → 0 < (e : ℝ) * (z.re * (transitionMap f D D' z).re))
  (him : ∀ z ∈ ball (0 : ℂ) ρ, z.im ≠ 0 → 0 < (e : ℝ) * (z.im * (transitionMap f D D' z).im))

include hD hD' hc hk he hre him in
/-- **Paths starting along an end go to paths starting along the turned end.** -/
theorem StartsAlong.map (hη : StartsAlong D j η) :
    StartsAlong D' (j + halfTurn e) (f ∘ η) := by
  refine ⟨?_, ?_⟩
  · rw [← hc]
    exact (f.continuousAt (hrad.2 0 (mem_ball_self hk.pos)).1).tendsto.comp hη.1
  · filter_upwards [hη.eventually_lt hD hk.pos] with t ⟨r, hr, hrη⟩
    have hrρ := hr.2.trans_le (min_le_left _ _)
    have hzb := mul_I_pow_mem_ball hr.1 hrρ j
    obtain ⟨t', ht', hT⟩ := exists_axis_of_signs hk he hre him j hr.1 hrρ
    have hTb := hrad.transitionMap_mem hD' hzb
    rw [hT] at hTb
    refine ⟨t', ⟨ht', by simpa [abs_of_pos ht'] using hTb⟩, ?_⟩
    rw [← hT, hrad.symm_transitionMap hzb, Function.comp_apply, hrη]

omit hrad in
/-- **Along the axes the signs are one.**  If two paths that start along the ends `0` and `1` go to
paths that start along the same ends, both signs of the change of coordinates are one. -/
theorem signs_eq_one (hD : D.target = ball 0 1) (hD' : D'.target = ball 0 1) (hρ : 0 < ρ)
    {e₁ e₂ : ℤ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    (hre : ∀ z ∈ ball (0 : ℂ) ρ, z.re ≠ 0 →
      0 < (e₁ : ℝ) * (z.re * (transitionMap f D D' z).re))
    (him : ∀ z ∈ ball (0 : ℂ) ρ, z.im ≠ 0 →
      0 < (e₂ : ℝ) * (z.im * (transitionMap f D D' z).im))
    {η : Fin 2 → ℝ → M} (hη : ∀ s : Fin 2, StartsAlong D (s.val : ZMod 4) (η s))
    (hη' : ∀ s : Fin 2, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      f (η s t) = D'.symm ((r : ℂ) * Complex.I ^ (s.val : ZMod 4).val)) :
    e₁ = 1 ∧ e₂ = 1 := by
  have key : ∀ s : Fin 2, ∃ r r' : ℝ, 0 < r ∧ r < ρ ∧ 0 < r' ∧
      transitionMap f D D' ((r : ℂ) * Complex.I ^ (s.val : ZMod 4).val) =
        (r' : ℂ) * Complex.I ^ (s.val : ZMod 4).val := by
    intro s
    obtain ⟨t, ⟨r, hr, he⟩, r', hr', he'⟩ := (((hη s).eventually_lt hD hρ).and (hη' s)).exists
    refine ⟨r, r', hr.1, hr.2.trans_le (min_le_left _ _), hr'.1, ?_⟩
    rw [transitionMap, ← he, he', OpenPartialHomeomorph.right_inv]
    rw [hD']
    exact mul_I_pow_mem_ball hr'.1 hr'.2 _
  obtain ⟨r, r', hr, hrρ, hr', he⟩ := key 0
  obtain ⟨u, u', hu, huρ, hu', he'⟩ := key 1
  simp only [Fin.val_zero, Nat.cast_zero, ZMod.val_zero, pow_zero, mul_one, Fin.val_one,
    Nat.cast_one, show (1 : ZMod 4).val = 1 from rfl, pow_one] at he he'
  have a1 := hre (r : ℂ) (by simpa [abs_of_pos hr] using hrρ) (by simp [hr.ne'])
  have a2 := him ((u : ℂ) * Complex.I) (by simpa [abs_of_pos hu] using huρ) (by simp [hu.ne'])
  rw [he] at a1
  rw [he'] at a2
  simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_im, Complex.I_re, mul_one,
    Complex.ofReal_im, mul_zero, add_zero] at a1 a2
  constructor
  · refine h₁.resolve_right fun e => ?_
    subst e
    push_cast at a1
    nlinarith [mul_pos hr hr']
  · refine h₂.resolve_right fun e => ?_
    subst e
    push_cast at a2
    nlinarith [mul_pos hu hu']

/-- **Signs multiply.** -/
theorem IsTransitionRadius.localSign_eq (hρ : 0 < ρ)
    (hT : ContinuousOn (transitionMap f D D') (ball 0 ρ))
    (hTi : InjOn (transitionMap f D D') (ball 0 ρ)) (hD' : D'.target = ball 0 1)
    (hT0 : transitionMap f D D' 0 = 0) {χ : OpenPartialHomeomorph M' ℂ}
    (hχ : D'.symm 0 ∈ χ.source) :
    Complex.localSign (fun z => f.trans χ (D.symm z)) 0 =
      Complex.localSign (fun z => χ (D'.symm z)) 0 *
        Complex.localSign (transitionMap f D D') 0 := by
  have hV : (0 : ℂ) ∈ (D'.symm.trans χ).source := ⟨hD' ▸ mem_ball_self one_pos, hχ⟩
  have := Complex.localSign_comp isOpen_ball hT hTi (D'.symm.trans χ).open_source
    (D'.symm.trans χ).continuousOn (D'.symm.trans χ).injOn (mem_ball_self hρ) (hT0.symm ▸ hV)
  rw [hT0] at this
  refine (Complex.localSign_congr ?_).trans this
  filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
  simp [hrad.symm_transitionMap hz]

end Transition

end FloerTheory.BorderedUniqueness.Stabilised

end
