/-
The realisation of the flags of a symmetric system of sites in the completed hyperboloid.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Horoballs

/-!
# The realisation of the flags

A flag of cells maps the standard simplex to the hyperboloid completed by the ideal points: a
barycentric point goes to the ray of the combination of the centres, and the first vertex to its
ideal point when it is a null site. These maps are continuous and equivariant, the tetrahedra
cover, and a point determines its barycentric coordinates and the vertices at which they are
positive.

## Main results

* `Hyperbolic.SiteCells.Sites.Action.realise`
* `Hyperbolic.SiteCells.Sites.Action.exists_realise_eq`: the tetrahedra cover.
* `Hyperbolic.SiteCells.Sites.Action.weight_eq_of_realise_eq`: their cells do not overlap.
-/

noncomputable section

open Filter Set Finset
open SingularSubdivision (Splx)
open scoped Topology Pointwise

namespace Hyperbolic.SiteCells.Sites

variable {ι : Type*} {S : Sites ι}

namespace Flag

variable (C : S.Centres) {k : ℕ} (f : S.Flag k)

/-- The combination of the centres of a flag with barycentric weights. -/
def comb (t : Fin (k + 1) → ℝ) : Space := ∑ i, t i • C.centre (f.vertex i)

/-- The combination depends continuously on the weights. -/
theorem continuous_comb : Continuous (f.comb C) := by
  unfold comb
  fun_prop

/-- A combination with nonnegative weights lies in the closed cone. -/
theorem comb_mem_causal {t : Fin (k + 1) → ℝ} (ht : ∀ i, 0 ≤ t i) (s : Finset (Fin (k + 1))) :
    ∑ i ∈ s, t i • C.centre (f.vertex i) ∈ causal :=
  Finset.sum_induction _ (· ∈ causal) (fun _ _ => add_mem_causal) ⟨le_rfl, le_rfl, by simp [quad]⟩
    fun i _ => smul_mem_causal (ht i) (C.centre_mem_causal (f.isCell_vertex i)).1

/-- A combination outside the open cone is a null site at the first vertex. -/
theorem eq_of_comb_notMem_future (t : Splx k) (h : f.comb C t ∉ future) :
    (∀ i, i ≠ 0 → t i = 0) ∧
      ∃ a, f.vertex 0 = {a} ∧ quad (S.site a) = 0 ∧ f.comb C t = S.site a := by
  classical
  have h0 : ∀ i, i ≠ 0 → t i = 0 := by
    intro i hi
    by_contra hne
    refine h ?_
    rw [comb, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact add_mem_future (smul_mem_future (lt_of_le_of_ne (stdSimplex.zero_le t i) (Ne.symm hne))
      (f.centre_mem_future C hi)) (f.comb_mem_causal C t.2.1 _)
  have h1 : t 0 = 1 := by
    rw [← stdSimplex.sum_eq_one t, Finset.sum_eq_single 0 (fun i _ hi => h0 i hi) (by simp)]
  have he : f.comb C t = C.centre (f.vertex 0) := by
    rw [comb, Finset.sum_eq_single 0 (fun i _ hi => by rw [h0 i hi, zero_smul]) (by simp), h1,
      one_smul]
  rcases C.singleton_or_mem_future (f.isCell_vertex 0) with ⟨a, ha⟩ | hf
  · rw [ha, C.centre_singleton] at he
    exact ⟨h0, a, ha, quad_eq_zero_of_mem_causal (S.site_mem a) (he ▸ h), he⟩
  · exact absurd (he ▸ hf.1) h

/-- A combination in the open cone is represented by the vertices at which the weights are
positive. -/
theorem exists_isRep_comb [DecidableEq ι] (C : S.Centres) (U : S.Tetrahedron) (s : Splx 3)
    {r : ℝ} (hr : 0 < r) (hU : U.comb C s ∈ future) :
    ∃ w : Finset ι → ℝ, (∀ j, w (U.vertex j) = r * s j) ∧
      C.IsRep ((Finset.univ.filter fun j => 0 < s j).image U.vertex) w (r • U.comb C s) := by
  refine ⟨fun A => ∑ j, if U.vertex j = A then r * s j else 0,
    fun j => by simp [U.strictMono_vertex.injective.eq_iff], ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hn
    refine zero_notMem_future (?_ : (0 : Space) ∈ future)
    convert hU
    rw [Flag.comb, Finset.sum_eq_zero fun j _ => ?_]
    rw [le_antisymm (not_lt.1 fun hj => by
      exact Finset.notMem_empty j (hn ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))
          (stdSimplex.zero_le s j),
      zero_smul]
  · simp only [Finset.mem_image, Finset.mem_filter]
    rintro A ⟨j, -, rfl⟩
    exact U.isCell_vertex j
  · simp only [Finset.mem_image, Finset.mem_filter]
    rintro A ⟨j, -, rfl⟩ B ⟨l, -, rfl⟩
    exact (le_total j l).imp (fun e => U.strictMono_vertex.monotone e)
      fun e => U.strictMono_vertex.monotone e
  · simp only [Finset.mem_image, Finset.mem_filter]
    rintro A ⟨j, ⟨-, hj⟩, rfl⟩
    simpa [U.strictMono_vertex.injective.eq_iff] using mul_pos hr hj
  · rw [Finset.sum_image U.strictMono_vertex.injective.injOn, Flag.comb, Finset.smul_sum,
      Finset.sum_filter_of_ne fun j _ hne => lt_of_le_of_ne (stdSimplex.zero_le s j) fun h0 =>
          hne (by
        simp [U.strictMono_vertex.injective.eq_iff, ← h0])]
    exact Finset.sum_congr rfl fun j _ => by
      simp [U.strictMono_vertex.injective.eq_iff, smul_smul]

end Flag

namespace Action

variable {G : Type*} [Group G] [MulAction G ι] (ρ : S.Action G) (C : S.Centres) {k : ℕ}

/-- The null site at the first vertex, where the combination leaves the open cone. -/
def idealVertex (f : S.Flag k) (t : Splx k) (h : f.comb C t ∉ future) : ρ.idealSites :=
  ⟨(f.eq_of_comb_notMem_future C t h).2.choose,
    (f.eq_of_comb_notMem_future C t h).2.choose_spec.2.1⟩

open Classical in
/-- The realisation as a function. -/
def realiseFun (f : S.Flag k) (t : Splx k) : ρ.ballSystem.Hat :=
  if h : f.comb C t ∈ future then ρ.ballSystem.incl (ρ.normalise _ h)
  else ρ.ballSystem.ideal (ρ.idealVertex C f t h)

variable {ρ C}

/-- The realisation at a combination in the open cone. -/
theorem realiseFun_of_mem {f : S.Flag k} {t : Splx k} (h : f.comb C t ∈ future) :
    ρ.realiseFun C f t = ρ.ballSystem.incl (ρ.normalise _ h) := dif_pos h

/-- The realisation at a null site. -/
theorem realiseFun_of_eq_site {f : S.Flag k} {t : Splx k} {a : ι} (ha : quad (S.site a) = 0)
    (h : f.comb C t = S.site a) : ρ.realiseFun C f t = ρ.ballSystem.ideal ⟨a, ha⟩ := by
  have hn : f.comb C t ∉ future := fun hf => hf.2.ne' (h ▸ ha)
  rw [realiseFun, dif_neg hn]
  exact congrArg _ (Subtype.ext (S.site_injective
    ((f.eq_of_comb_notMem_future C t hn).2.choose_spec.2.2.symm.trans h)))

/-- Equal combinations have equal realisations. -/
theorem realiseFun_congr {l : ℕ} {f : S.Flag k} {f' : S.Flag l} {t : Splx k} {t' : Splx l}
    (h : f.comb C t = f'.comb C t') : ρ.realiseFun C f t = ρ.realiseFun C f' t' := by
  by_cases hf : f.comb C t ∈ future
  · rw [realiseFun_of_mem hf, realiseFun_of_mem (h ▸ hf)]
    congr 2
  · obtain ⟨-, a, -, ha, he⟩ := f.eq_of_comb_notMem_future C t hf
    rw [realiseFun_of_eq_site ha he, realiseFun_of_eq_site ha (h.symm.trans he)]

/-- Near a null site on a combination, the value of the site is small on the ray. -/
theorem eventually_value_lt (f : S.Flag k) {t : Splx k} (h : f.comb C t ∉ future) {a : ι}
    (ha : f.vertex 0 = {a}) (hq : quad (S.site a) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : Splx k in 𝓝 t, ∀ hs : f.comb C s ∈ future,
      S.value a (ρ.normalise _ hs).vec < δ := by
  obtain ⟨h0, b, hb, -, he⟩ := f.eq_of_comb_notMem_future C t h
  obtain rfl : b = a := Finset.singleton_injective (hb.symm.trans ha)
  have hc : Continuous fun s : Splx k => f.comb C s :=
    (f.continuous_comb C).comp continuous_subtype_val
  have hv : ∀ᶠ s : Splx k in 𝓝 t, S.value b (f.comb C s) < δ ^ 2 / 2 :=
    ((continuous_polar _).comp hc).continuousAt.eventually_lt_const (by
      show polar (S.site b) (f.comb C t) < _
      rw [he, polar_self, hq, mul_zero]
      positivity)
  have h1 : ∀ᶠ s : Splx k in 𝓝 t, 1 / 2 < s 0 :=
    ((continuous_apply 0).comp continuous_subtype_val).continuousAt.eventually_const_lt (by
      show (1 : ℝ) / 2 < t 0
      rw [show t 0 = 1 by rw [← stdSimplex.sum_eq_one t,
        Finset.sum_eq_single 0 (fun i _ hi => h0 i hi) (by simp)]]
      norm_num)
  filter_upwards [hv, h1] with s hs h1s hsf
  set z := ∑ i ∈ Finset.univ.erase 0, s i • C.centre (f.vertex i) with hz
  have hsum : f.comb C s = s 0 • S.site b + z := by
    rw [Flag.comb, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1))), hb,
      C.centre_singleton]
  have hzc : z ∈ causal := f.comb_mem_causal C s.2.1 _
  have hval : S.value b (f.comb C s) = S.value b z := by
    rw [hsum, map_add, map_smul]
    simp [polar_self, hq]
  have hquad : s 0 * S.value b z ≤ quad (f.comb C s) := by
    rw [hsum, quad_add, quad_smul, hq, map_smul, LinearMap.smul_apply, smul_eq_mul]
    nlinarith [hzc.2.2]
  have hpos : 0 ≤ S.value b z := polar_nonneg (S.site_mem b) hzc
  rw [ρ.vec_normalise, map_smul, smul_eq_mul, hval,
    inv_mul_lt_iff₀ (Real.sqrt_pos.2 hsf.2)]
  rw [hval] at hs
  by_contra! hcon
  have hsq : δ ^ 2 * quad (f.comb C s) ≤ S.value b z ^ 2 := by
    calc δ ^ 2 * quad (f.comb C s) = (√(quad (f.comb C s)) * δ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hsf.2.le]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hcon 2
  nlinarith [mul_le_mul_of_nonneg_left hquad (sq_nonneg δ), hsf.2]

/-- The realisation is continuous. -/
theorem continuous_realiseFun (f : S.Flag k) : Continuous (ρ.realiseFun C f) := by
  have hc : Continuous fun s : Splx k => f.comb C s :=
    (f.continuous_comb C).comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases h : f.comb C t ∈ future
  · refine ContinuousOn.continuousAt (s := {s : Splx k | f.comb C s ∈ future}) ?_
      ((isOpen_future.preimage hc).mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hn : Continuous fun s : {s : Splx k | f.comb C s ∈ future} =>
        ρ.normalise _ s.2 := by
      refine continuous_induced_rng.2 ?_
      show Continuous fun s : {s : Splx k | f.comb C s ∈ future} =>
        (√(quad (f.comb C s.1)))⁻¹ • f.comb C s.1
      exact ((Real.continuous_sqrt.comp (continuous_quad.comp
        (hc.comp continuous_subtype_val))).inv₀ fun s =>
          (Real.sqrt_pos.2 (s.2 : f.comb C s.1 ∈ future).2).ne').smul
        (hc.comp continuous_subtype_val)
    exact (ρ.ballSystem.isOpenEmbedding_incl.continuous.comp hn).congr fun s =>
      (realiseFun_of_mem s.2).symm
  · obtain ⟨-, a, ha, hq, he⟩ := f.eq_of_comb_notMem_future C t h
    rw [ContinuousAt, realiseFun_of_eq_site hq he, tendsto_nhds]
    intro U hU hmem
    obtain ⟨V, hV, hVU⟩ := hU.2 _ hmem
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [eventually_value_lt (ρ := ρ) f h ha hq hδ] with s hs
    by_cases hsf : f.comb C s ∈ future
    · show ρ.realiseFun C f s ∈ U
      rw [realiseFun_of_mem hsf]
      refine hVU (hδV ?_)
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg
        (polar_nonneg (S.site_mem a) (future_subset_causal (ρ.normalise _ hsf).vec_mem_future))]
      exact hs hsf
    · obtain ⟨-, b, hb, -, hbe⟩ := f.eq_of_comb_notMem_future C s hsf
      obtain rfl : b = a := Finset.singleton_injective (hb.symm.trans ha)
      show ρ.realiseFun C f s ∈ U
      rwa [realiseFun_of_eq_site hq hbe]

variable (ρ C) in
/-- **The realisation of a flag.** -/
def realise (f : S.Flag k) : C(Splx k, ρ.ballSystem.Hat) :=
  ⟨ρ.realiseFun C f, continuous_realiseFun f⟩

variable [DecidableEq ι]

/-- The action on flags. -/
@[reducible]
def flagAction (ρ : S.Action G) (k : ℕ) : MulAction G (S.Flag k) where
  smul g f := ρ.smulFlag g f
  one_smul f := ρ.one_smulFlag f
  mul_smul g g' f := ρ.mul_smulFlag g g' f

/-- The realisation is equivariant. -/
theorem realise_smulFlag (hC : ρ.IsEquivariant C) (g : G) (f : S.Flag k) :
    ρ.realise C (ρ.smulFlag g f) = g • ρ.realise C f := by
  refine ContinuousMap.ext fun t => ?_
  have he : (ρ.smulFlag g f).comb C t = ρ.rep g (f.comb C t) := by
    simp only [Flag.comb, map_sum, map_smul, smulFlag_vertex, hC g _ (f.isCell_vertex _)]
  show ρ.realiseFun C (ρ.smulFlag g f) t = g • ρ.realiseFun C f t
  by_cases h : f.comb C t ∈ future
  · rw [realiseFun_of_mem (he ▸ ρ.rep_mem_future g _ h), realiseFun_of_mem h]
    refine congrArg Sum.inl (Point.vec_injective ?_)
    simp [he, ρ.quad_rep]
  · obtain ⟨-, a, -, ha, hea⟩ := f.eq_of_comb_notMem_future C t h
    rw [realiseFun_of_eq_site ha hea, realiseFun_of_eq_site (a := g • a)
      (ρ.idealSites.smul_mem' g ha) (by rw [he, hea, ρ.rep_site])]
    rfl

omit [DecidableEq ι] in
/-- **The tetrahedra cover.** -/
theorem exists_realise_eq (C : S.Centres) (x : ρ.ballSystem.Hat) :
    ∃ (T : S.Tetrahedron) (t : Splx 3), ρ.realise C T t = x := by
  classical
  rcases x with x | ⟨a, ha⟩
  · obtain ⟨τ, hτ, h4, w, hw, hsum⟩ := Centres.exists_mem_coneOn C x.vec_mem_future
    obtain ⟨T, rfl⟩ := exists_tetrahedron_cells_eq hτ h4
    rw [Tetrahedron.cells, Finset.sum_image T.strictMono_vertex.injective.injOn] at hsum
    set W := ∑ i, w (T.vertex i) with hW
    have hWpos : 0 < W := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hw _ (T.vertex_mem_cells i))
        fun h0 => zero_notMem_future ?_
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw _ (T.vertex_mem_cells i)).1 h0.symm
      have := x.vec_mem_future
      rwa [← hsum, Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_smul]] at this
    let t : Splx 3 := ⟨fun i => W⁻¹ * w (T.vertex i), fun i => mul_nonneg (inv_pos.2 hWpos).le
      (hw _ (T.vertex_mem_cells i)), by rw [← Finset.mul_sum, inv_mul_cancel₀ hWpos.ne']⟩
    have he : T.comb C t = W⁻¹ • x.vec := by
      rw [← hsum, Finset.smul_sum]
      simp only [smul_smul]
      rfl
    refine ⟨T, t, (realiseFun_of_mem (he ▸ smul_mem_future (inv_pos.2 hWpos)
        x.vec_mem_future)).trans
      (congrArg Sum.inl (Point.vec_injective ?_))⟩
    rw [ρ.vec_normalise, he, quad_smul, x.quad_vec, mul_one,
      Real.sqrt_sq (inv_pos.2 hWpos).le, inv_inv, smul_smul, mul_inv_cancel₀ hWpos.ne', one_smul]
  · obtain ⟨T, hT⟩ := exists_tetrahedron_range_supset C (σ := {{a}})
      ⟨Finset.singleton_nonempty _, fun A hA => by
        rw [Finset.mem_singleton.1 hA]; exact S.isCell_singleton a, by simp⟩
    obtain ⟨i, hi⟩ := T.mem_cells.1 (hT (Finset.mem_singleton_self _))
    obtain rfl : i = 0 := by
      by_contra hne
      simpa [hi] using T.one_lt_card_vertex hne
    exact ⟨T, stdSimplex.vertex 0, realiseFun_of_eq_site ha (by
      rw [Flag.comb, Finset.sum_eq_single 0 (fun i _ hi => by simp [stdSimplex.vertex, hi])
        (by simp), hi, C.centre_singleton]
      simp [stdSimplex.vertex])⟩

omit [DecidableEq ι] in
/-- **The cells do not overlap**: a realised point determines the coordinates and the vertices at
which they are positive. -/
theorem weight_eq_of_realise_eq {T T' : S.Tetrahedron} {t t' : Splx 3}
    (h : ρ.realise C T t = ρ.realise C T' t') (i : Fin 4) :
    t i = t' i ∧ (t i ≠ 0 → T.vertex i = T'.vertex i) := by
  classical
  replace h : ρ.realiseFun C T t = ρ.realiseFun C T' t' := h
  by_cases hf : T.comb C t ∈ future
  swap
  · obtain ⟨h0, a, ha, hq, he⟩ := T.eq_of_comb_notMem_future C t hf
    by_cases hf' : T'.comb C t' ∈ future
    · rw [realiseFun_of_mem hf', realiseFun_of_eq_site hq he] at h
      exact (Sum.inr_ne_inl h).elim
    obtain ⟨h0', a', ha', hq', he'⟩ := T'.eq_of_comb_notMem_future C t' hf'
    rw [realiseFun_of_eq_site hq he, realiseFun_of_eq_site hq' he'] at h
    obtain rfl : a = a' := congrArg Subtype.val (Sum.inr.inj h)
    have h1 : ∀ s : Splx 3, (∀ j, j ≠ 0 → s j = 0) → s 0 = 1 := fun s hs => by
      rw [← stdSimplex.sum_eq_one s, Finset.sum_eq_single 0 (fun j _ hj => hs j hj) (by simp)]
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨by rw [h1 t h0, h1 t' h0'], fun _ => ha.trans ha'.symm⟩
    · exact ⟨by rw [h0 i hi, h0' i hi], fun hn => absurd (h0 i hi) hn⟩
  by_cases hf' : T'.comb C t' ∈ future
  swap
  · obtain ⟨-, a', -, hq', he'⟩ := T'.eq_of_comb_notMem_future C t' hf'
    rw [realiseFun_of_mem hf, realiseFun_of_eq_site hq' he'] at h
    exact (Sum.inl_ne_inr h).elim
  rw [realiseFun_of_mem hf, realiseFun_of_mem hf'] at h
  set p := √(quad (T.comb C t)) with hp
  set q := √(quad (T'.comb C t')) with hq
  have hp0 : 0 < p := Real.sqrt_pos.2 hf.2
  have hq0 : 0 < q := Real.sqrt_pos.2 hf'.2
  have hvec : p⁻¹ • T.comb C t = q⁻¹ • T'.comb C t' := congrArg Point.vec (Sum.inl.inj h)
  obtain ⟨w, hw, hr⟩ := Flag.exists_isRep_comb C T t (inv_pos.2 hp0) hf
  obtain ⟨w', hw', hr'⟩ := Flag.exists_isRep_comb C T' t' (inv_pos.2 hq0) hf'
  obtain ⟨hσ, hww⟩ := hr.unique (hvec ▸ hr') (smul_mem_future (inv_pos.2 hp0) hf)
  have hkey : ∀ j, 0 < t j → T.vertex j = T'.vertex j ∧ p⁻¹ * t j = q⁻¹ * t' j := fun j hj => by
    have hm : T.vertex j ∈ (Finset.univ.filter fun l => 0 < t l).image T.vertex :=
      Finset.mem_image.2 ⟨j, by simp [hj], rfl⟩
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (hσ ▸ hm)
    have e := T'.finrank_cellSpace C l
    rw [hl, T.finrank_cellSpace C j] at e
    obtain rfl : j = l := Fin.ext (by omega)
    exact ⟨hl.symm, by rw [← hw j, hww _ hm, ← hl, hw' j]⟩
  have hzero : ∀ j, t j = 0 → t' j = 0 := fun j hj => by
    by_contra hne
    have hm : T'.vertex j ∈ (Finset.univ.filter fun l => 0 < t' l).image T'.vertex :=
      Finset.mem_image.2 ⟨j, by simp [lt_of_le_of_ne (stdSimplex.zero_le t' j) (Ne.symm hne)], rfl⟩
    obtain ⟨l, hl, he⟩ := Finset.mem_image.1 (hσ ▸ hm)
    have e := T.finrank_cellSpace C l
    rw [he, T'.finrank_cellSpace C j] at e
    obtain rfl : j = l := Fin.ext (by omega)
    exact (Finset.mem_filter.1 hl).2.ne' hj
  have hscale : ∀ j, p⁻¹ * t j = q⁻¹ * t' j := fun j => by
    rcases (stdSimplex.zero_le t j).lt_or_eq with hj | hj
    · exact (hkey j hj).2
    · have hj0 : t j = 0 := hj.symm
      rw [hj0, hzero j hj0]
      ring
  have hpq : p⁻¹ = q⁻¹ := by
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hscale j
    rwa [← Finset.mul_sum, ← Finset.mul_sum, stdSimplex.sum_eq_one, stdSimplex.sum_eq_one,
      mul_one, mul_one] at this
  exact ⟨mul_left_cancel₀ (inv_pos.2 hp0).ne' ((hscale i).trans (by rw [hpq])),
    fun hne => (hkey i (lt_of_le_of_ne (stdSimplex.zero_le t i) (Ne.symm hne))).1⟩

end Action

end Hyperbolic.SiteCells.Sites
