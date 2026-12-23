/-
The map between two flat covers on the regular points.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Affine
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.LocalMap

/-!
# The map on the regular points

On a complete leaf of each foliation a point is determined by its two distances.  As these points
are dense, the local maps to corresponding points fit together to a map of the regular points of
`D'` to those of `D` which is linear in natural coordinates.

* `FurtherTheorems.PseudoAnosov.eq_of_vdist_eq_zero`: points on complete leaves.
* `FurtherTheorems.PseudoAnosov.eq_of_eventually_vdist_eq_zero`: continuous maps at distance zero.
* `FurtherTheorems.PseudoAnosov.exists_regular_map`: the map.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D D' : FlatCover G X} {l m : ℝ → X} {k k' : ℝ} {A B : ℕ → X → X} {x p p' : X}
  [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A regular point at distance zero from a complete leaf lies on it. -/
theorem mem_range_of_vdist_eq_zero (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hx : ∀ q, D.point q ≠ some x) {t : ℝ} (h : vdist D x (l t) = 0) : x ∈ range l := by
  by_contra hxl
  obtain ⟨U₀, W₀, h₀⟩ := exists_isSidePair P hl
  obtain ⟨U, W, hs, hxU⟩ : ∃ U W, IsSidePair (range l) U W ∧ x ∈ U := by
    rcases h₀.union_eq.symm.subset hxl with h | h
    exacts [⟨_, _, h₀, h⟩, ⟨_, _, h₀.symm, h⟩]
  obtain ⟨ρ, hρ, F, hF, hF0, hside⟩ := exists_square_of_side P hl hs 0
  have hQ : ∀ t ∈ Icc (-(ρ / 2)) 0, (t : ℂ) * I ∈ Ioo (-ρ) ρ ×ℂ Ioo (-ρ) ρ := fun t ht =>
    ⟨by simpa using hρ, by simp; constructor <;> linarith [ht.1, ht.2]⟩
  have hm : D.IsVSeg (fun t : ℝ => F ((t : ℂ) * I)) (Icc (-(ρ / 2)) 0) := by
    simpa using isVSeg_comp hF 1 0 (s := Icc (-(ρ / 2)) 0) fun t ht => by simpa using hQ t ht
  obtain ⟨c, hc, hdec⟩ := exists_vdist_eq_sub P (by linarith) hm hl (by simpa using hF0.symm)
    hs.symm (fun t ht => (hside _ (hQ t ⟨ht.1, ht.2.le⟩)).2.1 (by simpa using ht.2)) hxU hx
  obtain ⟨u, hu⟩ := exists_between hc.2
  have h1 := hdec u ⟨hu.1, hu.2.le⟩
  have h2 := vdist_nonneg D x (F ((u : ℂ) * I))
  rw [ofReal_zero, zero_mul, hF0, vdist_leaf hl x ⟨0, rfl⟩ t, h] at h1
  linarith [hu.2]

/-- **Two distances determine a point** which lies on a complete leaf of each foliation. -/
theorem eq_of_vdist_eq_zero (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hm : D.IsVSeg m univ)
    (hpl : p ∈ range l) (hpm : p ∈ range m) (hp' : ∀ q, D.point q ≠ some p')
    (h : vdist D p p' = 0) (h' : vdist D.rotate p p' = 0) : p' = p := by
  obtain ⟨s, rfl⟩ := hpl
  obtain ⟨t, ht⟩ := hpm
  rw [vdist_comm] at h h'
  rw [← ht] at h'
  obtain ⟨s', hs'⟩ := mem_range_of_vdist_eq_zero P hl hp' h
  obtain ⟨t', ht'⟩ := mem_range_of_vdist_eq_zero P.rotate (isHSeg_rotate_univ.2 hm) hp' h'
  rw [← hs', (meet_unique P ordConnected_univ ordConnected_univ hl hm (mem_univ s') (mem_univ s)
    (mem_univ t') (mem_univ t) (hs'.trans ht'.symm) ht.symm).1]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- Points on complete leaves of both foliations are dense in natural rectangles. -/
theorem exists_mem_leaves {F : ℂ → X} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF : IsNatural D.charts F (Ioo (-a) a ×ℂ Ioo (-b) b)) {N : Set ℂ} (hN : N ∈ 𝓝 (0 : ℂ)) :
    ∃ w ∈ N, ∃ l m, D.IsHSeg l univ ∧ D.IsVSeg m univ ∧ F w ∈ range l ∧ F w ∈ range m := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  set δ := min (ε / 2) (min a b)
  have hδ : 0 < δ := by positivity
  have hδa : δ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have hQ : ∀ s ∈ Ioo (-a) a, ∀ t ∈ Ioo (-b) b, (s : ℂ) + t * I ∈ Ioo (-a) a ×ℂ Ioo (-b) b :=
    fun s hs t ht => ⟨by simpa using hs, by simpa using ht⟩
  have hver : ∀ s ∈ Ioo (-a) a, D.IsVSeg (fun t : ℝ => F (s + t * I)) (Ioo (-b) b) := fun s hs => by
    simpa [add_comm] using isVSeg_comp hF 1 (s : ℂ) (s := Ioo (-b) b) fun t ht => by
      simpa [add_comm] using hQ s hs t ht
  have hhor : ∀ t ∈ Ioo (-b) b, D.IsHSeg (fun s : ℝ => F (s + t * I)) (Ioo (-a) a) := fun t ht => by
    simpa using isHSeg_comp hF 1 (t * I) (s := Ioo (-a) a) fun s hs => by simpa using hQ s hs t ht
  have h0a : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  have h0b : (0 : ℝ) ∈ Ioo (-b) b := ⟨by linarith, hb⟩
  obtain ⟨t, ht, l, hl, hl0⟩ := (hver 0 h0a).exists_complete hδ fun t ht =>
    ⟨by linarith [ht.1], ht.2.trans_le hδb⟩
  obtain ⟨s, hs, m, hm, hm0⟩ := (hhor 0 h0b).exists_complete hδ fun t ht =>
    ⟨by linarith [ht.1], ht.2.trans_le hδa⟩
  have hsa : s ∈ Ioo (-a) a := ⟨by linarith [hs.1], hs.2.trans_le hδa⟩
  have htb : t ∈ Ioo (-b) b := ⟨by linarith [ht.1], ht.2.trans_le hδb⟩
  refine ⟨s + t * I, hball ?_, l, m, hl, hm,
    hl.image_subset_range (hhor t htb) isPreconnected_Ioo h0a ⟨0, hl0⟩ (mem_image_of_mem _ hsa),
    hm.image_subset_range (hver s hsa) isPreconnected_Ioo h0b ⟨0, hm0⟩ (mem_image_of_mem _ htb)⟩
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  rw [Metric.mem_ball, dist_zero_right]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [abs_of_pos hs.1, abs_of_pos ht.1]
  linarith [hs.2, ht.2]

/-- **Uniqueness.** A continuous map at distance zero from a natural map has the same value. -/
theorem eq_of_eventually_vdist_eq_zero (P : D.IsIrreducible) {F : ℂ → X} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hF : IsNatural D.charts F (Ioo (-a) a ×ℂ Ioo (-b) b)) {g : ℂ → X}
    (hg : ContinuousAt g 0) (h : ∀ᶠ w in 𝓝 0, (∀ q, D.point q ≠ some (g w)) ∧
      vdist D (F w) (g w) = 0 ∧ vdist D.rotate (F w) (g w) = 0) : g 0 = F 0 := by
  by_contra hne
  have hFc : ContinuousAt F 0 := hF.continuousOn.continuousAt
    ((IsOpen.reProdIm isOpen_Ioo isOpen_Ioo).mem_nhds ⟨by simpa using ha, by simpa using hb⟩)
  obtain ⟨U, V, hU, hV, h0U, h0V, hUV⟩ := t2_separation hne
  obtain ⟨w, ⟨⟨h1, h2, h3⟩, h4, h5⟩, l, m, hl, hm, hwl, hwm⟩ := exists_mem_leaves ha hb hF
    (h.and ((hg.eventually (hU.mem_nhds h0U)).and (hFc.eventually (hV.mem_nhds h0V))))
  exact disjoint_left.1 hUV h4 (eq_of_vdist_eq_zero P hl hm hwl hwm h1 h2 h3 ▸ h5)

omit [T2Space X] [LocallyPathConnectedSpace X] in
/-- Two points corresponding to one point are at distance zero. -/
theorem Corresponds.vdist_eq_zero (h : Corresponds D A B x p) (h' : Corresponds D A B x p') :
    vdist D p p' = 0 ∧ vdist D.rotate p p' = 0 := by
  have key : ∀ (D : FlatCover G X) (T : ℕ → X → X),
      Tendsto (fun n => vdist D (T n x) p) atTop (𝓝 0) →
      Tendsto (fun n => vdist D (T n x) p') atTop (𝓝 0) → vdist D p p' = 0 := fun D T h h' => by
    refine le_antisymm ?_ (vdist_nonneg _ _ _)
    have := ge_of_tendsto' (h.add h') (b := vdist D p p') fun n => by
      rw [vdist_comm D (T n x) p]; exact vdist_triangle _ _ _ _
    simpa using this
  exact ⟨key D B h.1 h'.1, key D.rotate A h.2 h'.2⟩

/-- **The map on the regular points.** -/
theorem exists_regular_map (P : D.IsIrreducible) (hV : Approximates D D' B k)
    (hH : Approximates D.rotate D'.rotate A k') :
    ∃ h : X → X, ∀ x, (∀ q, D'.point q ≠ some x) →
      (∀ q, D.point q ≠ some (h x)) ∧ Corresponds D A B x (h x) ∧ IsAffineAt D D' k' k h x := by
  classical
  have hk := hV.pos
  have hk' := hH.pos
  have hloc := fun (x : X) (hx : ∀ q, D'.point q ≠ some x) => exists_local P hV hH hx
  choose! r hr f F σ hf hf0 hF hcor using hloc
  have hQ : ∀ {a b : ℝ}, 0 < a → 0 < b → (0 : ℂ) ∈ Ioo (-a) a ×ℂ Ioo (-b) b := fun ha hb =>
    ⟨by simpa using ha, by simpa using hb⟩
  -- the correspondence in terms of complex coordinates
  set L : ℤˣ → ℂ → ℂ := fun σ z => ((k' * z.re : ℝ) : ℂ) + ((σ : ℤ) * (k * z.im) : ℝ) * I
  have hL : ∀ σ, Continuous (L σ) := fun σ => by fun_prop
  have hcor' : ∀ x, (∀ q, D'.point q ≠ some x) → ∀ z ∈ Ioo (-r x) (r x) ×ℂ Ioo (-r x) (r x),
      Corresponds D A B (f x z) (F x (L (σ x) z)) := fun x hx z hz => by
    simpa only [re_add_im] using hcor x hx z.re hz.1 z.im hz.2
  refine ⟨fun x => F x 0, fun x hx => ⟨point_ne_of_isNatural (hF x hx)
    (hQ (mul_pos hk' (hr x hx)) (mul_pos hk (hr x hx))), ?_, r x, hr x hx, f x, F x, σ x, hf x hx,
    hf0 x hx, hF x hx, fun s hs t ht => ?_⟩⟩
  · simpa [L, hf0 x hx] using hcor' x hx 0 (hQ (hr x hx) (hr x hx))
  -- the local maps at `x` and at a point `y` close to it agree at `y`
  set z' : ℂ := s + t * I
  have hzQ : z' ∈ Ioo (-r x) (r x) ×ℂ Ioo (-r x) (r x) :=
    ⟨by simpa [z'] using hs, by simpa [z'] using ht⟩
  have hQo : IsOpen (Ioo (-r x) (r x) ×ℂ Ioo (-r x) (r x)) := IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  set y := f x z'
  have hy : ∀ q, D'.point q ≠ some y := point_ne_of_isNatural (hf x hx) hzQ
  have hQy := hQ (hr y hy) (hr y hy)
  have hQyo : IsOpen (Ioo (-r y) (r y) ×ℂ Ioo (-r y) (r y)) := IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  obtain ⟨τ, hτ⟩ := exists_affine_eq (hf y hy) (hf x hx) (hQo.mem_nhds hzQ) hQy (hf0 y hy)
  rw [hQyo.nhdsWithin_eq hQy] at hτ
  set M : ℂ → ℂ := fun w => ((w.re / k' : ℝ) : ℂ) + ((σ y : ℤ) * (w.im / k) : ℝ) * I
  have hM : Continuous M := by fun_prop
  have hM0 : M 0 = 0 := by simp [M]
  have hσy : ((σ y : ℤ) : ℝ) * (σ y : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hLM : ∀ w, L (σ y) (M w) = w := fun w => by
    refine Complex.ext ?_ ?_
    · simp [L, M, mul_div_cancel₀ _ hk'.ne']
    · simp only [L, M, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      rw [mul_left_comm k, mul_div_cancel₀ _ hk.ne', ← mul_assoc, hσy, one_mul]
  set v : ℂ → ℂ := fun w => ((τ : ℤ) : ℂ) * (M w - 0) + z'
  have hv : Continuous v := by fun_prop
  have hv0 : v 0 = z' := by simp [v, hM0]
  have hLQ : ∀ z ∈ Ioo (-r x) (r x) ×ℂ Ioo (-r x) (r x),
      L (σ x) z ∈ Ioo (-(k' * r x)) (k' * r x) ×ℂ Ioo (-(k * r x)) (k * r x) := fun z hz => by
    have h1 := abs_lt.2 hz.1
    have h2 := abs_lt.2 hz.2
    refine ⟨abs_lt.1 ?_, abs_lt.1 ?_⟩
    · simpa [L, abs_mul, abs_of_pos hk', hk'] using h1
    · rcases Int.units_eq_one_or (σ x) with h | h <;>
        simpa [L, h, abs_mul, abs_of_pos hk, hk] using h2
  have hvQ : ∀ᶠ w in 𝓝 0, v w ∈ Ioo (-r x) (r x) ×ℂ Ioo (-r x) (r x) :=
    hv.continuousAt.eventually (hQo.mem_nhds (hv0 ▸ hzQ))
  have key := eq_of_eventually_vdist_eq_zero P (mul_pos hk' (hr y hy)) (mul_pos hk (hr y hy))
    (hF y hy) (g := fun w => F x (L (σ x) (v w))) ?_ ?_
  · have hLz : L (σ x) z' = (k' * s : ℝ) + ((σ x : ℤ) * (k * t) : ℝ) * I := by simp [L, z']
    simpa only [hv0, hLz] using key.symm
  · refine ContinuousAt.comp (f := fun w => L (σ x) (v w)) ?_ ((hL _).comp hv).continuousAt
    exact (hF x hx).continuousOn.continuousAt ((IsOpen.reProdIm isOpen_Ioo isOpen_Ioo).mem_nhds
      (by simpa only [hv0] using hLQ z' hzQ))
  · have hMt : Tendsto M (𝓝 0) (𝓝 0) := by simpa only [hM0] using hM.tendsto 0
    filter_upwards [hvQ, hMt.eventually (hQyo.mem_nhds hQy), hMt.eventually hτ] with w h1 h2 h3
    refine ⟨point_ne_of_isNatural (hF x hx) (hLQ _ h1), ?_⟩
    have h4 := hcor' y hy _ h2
    rw [hLM, h3] at h4
    exact h4.vdist_eq_zero (hcor' x hx _ h1)

end FurtherTheorems.PseudoAnosov
