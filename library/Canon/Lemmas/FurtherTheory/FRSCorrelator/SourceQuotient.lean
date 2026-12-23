/-
The connecting manifold as a quotient of the product of the double and an interval.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar

/-!
# The connecting manifold as a quotient

The region `t² ≤ h x` of `X × ℝ` is the quotient of the product of the double and `[-1, 1]` by the
identification of `(s, t)` with `(σ s, -t)`, where `σ` exchanges the sheets.  Away from the
boundary the quotient map multiplies the height by `t`.  In a collar, with the depth `v²` of a
point of the double as its place, it is the squaring of `v + i t`, bent so that it keeps the double
and the inner edge of the collar.

## Main results

* `FurtherTheory.FRSCorrelator.exists_regionQuotient`: the quotient map onto the region.
* `FurtherTheory.FRSCorrelator.exists_isQuotientMap`: the quotient map onto the manifold.
-/

open Set Filter Manifold CategoryTheory MonoidalCategory DefectTQFT.FRS
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

/-! ### Two equations of the boundary -/

section Rescale

variable {X : Type} {f g : X → ℝ}

/-- The height of a point over `X` when the region is measured by `g` in place of `f`. -/
def rescale (f g : X → ℝ) (p : X × ℝ) : ℝ :=
  p.2 * √(g p.1 / f p.1)

theorem rescale_sq (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (p : X × ℝ) :
    rescale f g p ^ 2 = p.2 ^ 2 * (g p.1 / f p.1) := by
  rw [rescale, mul_pow, Real.sq_sqrt (div_nonneg (hg _) (hf _))]

theorem rescale_sq_of_eq (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (h : ∀ x, f x = 0 → g x = 0)
    {p : X × ℝ} (hp : p.2 ^ 2 = f p.1) : rescale f g p ^ 2 = g p.1 := by
  rw [rescale_sq hf hg, hp]
  rcases eq_or_ne (f p.1) 0 with h0 | h0
  · rw [h0, zero_mul, h _ h0]
  · exact mul_div_cancel₀ _ h0

theorem rescale_sq_le (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {p : X × ℝ}
    (hp : p.2 ^ 2 ≤ f p.1) : rescale f g p ^ 2 ≤ g p.1 := by
  rw [rescale_sq hf hg]
  rcases eq_or_ne (f p.1) 0 with h0 | h0
  · simpa [h0] using hg p.1
  · calc p.2 ^ 2 * (g p.1 / f p.1) ≤ f p.1 * (g p.1 / f p.1) :=
          mul_le_mul_of_nonneg_right hp (div_nonneg (hg _) (hf _))
      _ = g p.1 := mul_div_cancel₀ _ h0

theorem rescale_rescale (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (h : ∀ x, g x = 0 → f x = 0)
    {p : X × ℝ} (hp : p.2 ^ 2 ≤ f p.1) : rescale g f (p.1, rescale f g p) = p.2 := by
  rcases eq_or_ne (f p.1) 0 with h0 | h0
  · have : p.2 = 0 := by
      rw [h0] at hp
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hp (sq_nonneg _))
    simp [rescale, this]
  · have hg0 : g p.1 ≠ 0 := fun hc => h0 (h _ hc)
    simp only [rescale]
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (hg _) (hf _)), div_mul_div_cancel₀ h0,
      div_self hg0, Real.sqrt_one, mul_one]

theorem continuousOn_rescale [TopologicalSpace X] (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (h : ∀ x, f x = 0 → g x = 0) :
    ContinuousOn (rescale f g) {p | p.2 ^ 2 ≤ f p.1} := by
  intro p hp
  rcases eq_or_ne (f p.1) 0 with h0 | h0
  · have hv : rescale f g p = 0 := by simp [rescale, h0]
    rw [ContinuousWithinAt, hv]
    refine squeeze_zero_norm' (a := fun q : X × ℝ => √(g q.1)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact Real.abs_le_sqrt (rescale_sq_le hf hg hq)
    · have hc : Continuous fun q : X × ℝ => √(g q.1) := (hgc.comp continuous_fst).sqrt
      have h1 := hc.tendsto p
      rw [h _ h0, Real.sqrt_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
  · exact (continuousAt_snd.mul (((hgc.comp continuous_fst).continuousAt.div
      (hfc.comp continuous_fst).continuousAt h0).sqrt)).continuousWithinAt

end Rescale

/-! ### The bent square -/

/-- The depth of the image of the point at the places `v` and `t`. -/
def bentDepth (v t : ℝ) : ℝ :=
  (1 + v ^ 2 - t ^ 2 + v ^ 2 * t ^ 2) / 2

theorem bentDepth_one (v : ℝ) : bentDepth v 1 = v ^ 2 := by
  unfold bentDepth
  ring

theorem bentDepth_of_sq_eq_one {v : ℝ} (hv : v ^ 2 = 1) (t : ℝ) : bentDepth v t = 1 := by
  rw [bentDepth, hv]
  ring

theorem bentDepth_mem {v t : ℝ} (hv : v ^ 2 ≤ 1) (ht : t ^ 2 ≤ 1) :
    bentDepth v t ∈ Icc (0 : ℝ) 1 := by
  have h1 := mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 ht)
  have h2 := mul_nonneg (sq_nonneg v) (sq_nonneg t)
  have h3 := mul_nonneg (sub_nonneg.2 hv) (add_nonneg zero_le_one (sq_nonneg t))
  constructor <;> unfold bentDepth <;> nlinarith [sq_nonneg v]

theorem mul_sq_le_bentDepth {v t : ℝ} (ht : t ^ 2 ≤ 1) : (t * v) ^ 2 ≤ bentDepth v t := by
  have h1 := mul_nonneg (add_nonneg zero_le_one (sq_nonneg v)) (sub_nonneg.2 ht)
  unfold bentDepth
  nlinarith

/-- The bent square identifies opposite points only. -/
theorem eq_or_eq_neg_of_bentDepth {v t v' t' : ℝ} (h1 : t * v = t' * v')
    (h2 : bentDepth v t = bentDepth v' t') : v' = v ∧ t' = t ∨ v' = -v ∧ t' = -t := by
  have h3 : v ^ 2 - t ^ 2 = v' ^ 2 - t' ^ 2 := by
    have h4 : v ^ 2 * t ^ 2 = v' ^ 2 * t' ^ 2 := by
      rw [← mul_pow, ← mul_pow, mul_comm v, mul_comm v', h1]
    unfold bentDepth at h2
    linarith
  have h5 : v ^ 2 + t ^ 2 = v' ^ 2 + t' ^ 2 := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    linear_combination (v ^ 2 - t ^ 2 + v' ^ 2 - t' ^ 2) * h3 + 4 * (t * v + t' * v') * h1
  have hv : v' ^ 2 = v ^ 2 := by linarith
  have ht : t' ^ 2 = t ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hv with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases mul_eq_zero.1 (show t * v' = 0 by linarith) with h | h
    · exact Or.inl ⟨rfl, by rw [h, neg_zero]⟩
    · exact Or.inr ⟨by rw [h, neg_zero], rfl⟩
  · rcases mul_eq_zero.1 (show t' * v = 0 by linarith) with h | h
    · exact Or.inr ⟨rfl, by rw [h, neg_zero]⟩
    · exact Or.inl ⟨by rw [h, neg_zero], rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- The bent square covers the region. -/
theorem exists_bentDepth_eq {a y : ℝ} (ha : a ≤ 1) (hy : y ^ 2 ≤ a) :
    ∃ v, 0 ≤ v ∧ v ^ 2 ≤ 1 ∧ ∃ t ∈ Icc (-1 : ℝ) 1, t * v = y ∧ bentDepth v t = a := by
  set b := 2 * a - 1 - y ^ 2 with hb
  set r := √(b ^ 2 + 4 * y ^ 2) with hr
  have hr2 : r ^ 2 = b ^ 2 + 4 * y ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hbr : |b| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg y])
  obtain ⟨hb1, hb2⟩ := abs_le.1 hbr
  have h1 : r ≤ 2 - b := by
    refine Real.sqrt_le_iff.2 ⟨by nlinarith [sq_nonneg y], ?_⟩
    nlinarith
  have h2 : r ≤ b + 2 := by
    refine Real.sqrt_le_iff.2 ⟨by nlinarith [sq_nonneg y], ?_⟩
    nlinarith
  have hv2 : √((r + b) / 2) ^ 2 = (r + b) / 2 := Real.sq_sqrt (by linarith)
  have ht2 : √((r - b) / 2) ^ 2 = (r - b) / 2 := Real.sq_sqrt (by linarith)
  have hprod : √((r - b) / 2) * √((r + b) / 2) = |y| := by
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_sq_eq_abs]
    congr 1
    nlinarith
  have ht1 : √((r - b) / 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have ht0 : 0 ≤ √((r - b) / 2) := Real.sqrt_nonneg _
  refine ⟨√((r + b) / 2), Real.sqrt_nonneg _, by linarith, ?_⟩
  rcases le_total 0 y with h | h
  · refine ⟨√((r - b) / 2), ⟨by linarith, ht1⟩, by rw [hprod, abs_of_nonneg h], ?_⟩
    have e : √((r + b) / 2) ^ 2 * √((r - b) / 2) ^ 2 = y ^ 2 := by
      rw [← mul_pow, mul_comm, hprod, sq_abs]
    rw [bentDepth, e, hv2, ht2]
    linarith
  · refine ⟨-√((r - b) / 2), ⟨by linarith, by linarith⟩,
      by rw [neg_mul, hprod, abs_of_nonpos h, neg_neg], ?_⟩
    have e : √((r + b) / 2) ^ 2 * (-√((r - b) / 2)) ^ 2 = y ^ 2 := by
      rw [neg_sq, ← mul_pow, mul_comm, hprod, sq_abs]
    rw [bentDepth, e, neg_sq, hv2, ht2]
    linarith

/-! ### Sliding points of a collar -/

section Slide

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (c : BoundaryCollar X)

open Classical in
/-- The point of depth `a` over the foot of a point of the collar. -/
def slide (x : X) (a : ℝ) : X :=
  if h : ∃ p, c.map p = x then c.point a h.choose.2 else x

theorem slide_map (p : EuclideanHalfSpace 1 × c.base.carrier) (a : ℝ) :
    slide c (c.map p) a = c.point a p.2 := by
  have h : ∃ q, c.map q = c.map p := ⟨p, rfl⟩
  rw [slide, dif_pos h, c.injective h.choose_spec]

theorem slide_point (t a : ℝ) (m : c.base.carrier) : slide c (c.point t m) a = c.point a m :=
  slide_map c _ a

theorem depth_slide {x : X} (hx : c.depth x ≤ 1) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    c.depth (slide c x a) = a := by
  obtain ⟨t, -, m, rfl⟩ := c.exists_point_eq one_lt_two hx
  rw [slide_point, c.depth_point ha.1 (ha.2.trans one_le_two)]

theorem slide_depth {x : X} (hx : c.depth x ≤ 1) : slide c x (c.depth x) = x := by
  obtain ⟨t, ht, m, rfl⟩ := c.exists_point_eq one_lt_two hx
  rw [slide_point, c.depth_point ht.1 (ht.2.trans one_le_two)]

theorem slide_slide {x : X} (hx : c.depth x ≤ 1) (a b : ℝ) :
    slide c (slide c x b) a = slide c x a := by
  obtain ⟨t, -, m, rfl⟩ := c.exists_point_eq one_lt_two hx
  rw [slide_point, slide_point, slide_point]

theorem continuousOn_slide :
    ContinuousOn (fun z : X × ℝ => slide c z.1 z.2) {z | c.depth z.1 ≤ 1} := by
  rintro ⟨x, a⟩ hx
  obtain ⟨t, -, m, rfl⟩ := c.exists_point_eq one_lt_two hx
  refine ContinuousAt.continuousWithinAt ?_
  have hemb : Topology.IsOpenEmbedding c.map :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    c.isLocalDiffeomorph.contMDiff.continuous c.injective c.isLocalDiffeomorph.isOpenMap
  have hmap : 𝓝 (c.map (halfLineMk t, m), a) =
      map (Prod.map c.map id) (𝓝 ((halfLineMk t, m), a)) :=
    ((hemb.prodMap (Topology.IsOpenEmbedding.id (X := ℝ))).map_nhds_eq ((halfLineMk t, m), a)).symm
  rw [ContinuousAt]
  simp only
  rw [show c.point t m = c.map (halfLineMk t, m) from rfl, slide_map, hmap, tendsto_map'_iff]
  have hc : Continuous fun z : (EuclideanHalfSpace 1 × c.base.carrier) × ℝ =>
      c.map (halfLineMk z.2, z.1.2) :=
    c.isLocalDiffeomorph.contMDiff.continuous.comp
      ((continuous_halfLineMk.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))
  exact (hc.tendsto ((halfLineMk t, m), a)).congr fun z => (slide_map c _ _).symm

end Slide

/-! ### The quotient map -/

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (D : Double X)

theorem incl_sq (s : D.surface.surface.carrier) : (D.incl s).2 ^ 2 = D.height (D.incl s).1 :=
  D.range_incl.le (mem_range_self s)

/-- **The region is a quotient of the product of the double and an interval.** -/
theorem exists_regionQuotient :
    ∃ Q : C(D.surface.surface.carrier × Icc (-1 : ℝ) 1, X.carrier × ℝ),
      range Q = {p | p.2 ^ 2 ≤ D.height p.1} ∧
      (∀ z w, Q z = Q w ↔ w = z ∨
        D.incl w.1 = ((D.incl z.1).1, -(D.incl z.1).2) ∧ (w.2 : ℝ) = -z.2) ∧
      (∀ s, Q (s, ⟨1, by norm_num⟩) = D.incl s) ∧ ∀ s, (Q (s, ⟨0, by norm_num⟩)).2 = 0 := by
  obtain ⟨c, -⟩ := BoundaryCollar.exists_avoiding X.orientation (K := (∅ : Set X.carrier))
    isClosed_empty (empty_subset _)
  have hd := c.isCollar.1
  have hh := D.isBoundaryDefining
  set δ := c.depth
  set h := D.height
  have h0 : ∀ x, h x = 0 → δ x = 0 := fun x hx => (hd.eq_zero_iff x).2 ((hh.eq_zero_iff x).1 hx)
  have h0' : ∀ x, δ x = 0 → h x = 0 := fun x hx => (hh.eq_zero_iff x).2 ((hd.eq_zero_iff x).1 hx)
  let V : D.surface.surface.carrier → ℝ := fun s => rescale h δ (D.incl s)
  have hV2 : ∀ s, V s ^ 2 = δ (D.incl s).1 := fun s =>
    rescale_sq_of_eq hh.nonneg hd.nonneg h0 (incl_sq D s)
  have hVc : Continuous V := (continuousOn_rescale hh.contMDiff.continuous
    hd.contMDiff.continuous hh.nonneg hd.nonneg h0).comp_continuous D.incl.continuous
      fun s => (incl_sq D s).le
  have hVinv : ∀ s, rescale δ h ((D.incl s).1, V s) = (D.incl s).2 := fun s =>
    rescale_rescale hh.nonneg hd.nonneg h0' (incl_sq D s).le
  have ht2 : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ^ 2 ≤ 1 := fun t =>
    (sq_le_one_iff_abs_le_one _).2 (abs_le.2 t.2)
  let foot : D.surface.surface.carrier × Icc (-1 : ℝ) 1 → X.carrier := fun z =>
    if δ (D.incl z.1).1 ≤ 1 then slide c (D.incl z.1).1 (bentDepth (V z.1) z.2) else (D.incl z.1).1
  have hfoot : Continuous foot := by
    refine continuous_if_le (hd.contMDiff.continuous.comp
      (D.incl.continuous.fst.comp continuous_fst)) continuous_const ?_
      (D.incl.continuous.fst.comp continuous_fst).continuousOn fun z hz => ?_
    · refine (continuousOn_slide c).comp (f := fun z : D.surface.surface.carrier × Icc (-1 : ℝ) 1 =>
        ((D.incl z.1).1, bentDepth (V z.1) z.2)) (Continuous.continuousOn ?_) fun z hz => hz
      refine (D.incl.continuous.fst.comp continuous_fst).prodMk ?_
      have h1 : Continuous fun z : D.surface.surface.carrier × Icc (-1 : ℝ) 1 => V z.1 :=
        hVc.comp continuous_fst
      have h2 : Continuous fun z : D.surface.surface.carrier × Icc (-1 : ℝ) 1 => (z.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      unfold bentDepth
      fun_prop
    · rw [bentDepth_of_sq_eq_one ((hV2 _).trans hz)]
      exact (congrArg (slide c _) hz.symm).trans (slide_depth c hz.le)
  have hfoot2 : ∀ z, δ (D.incl z.1).1 ≤ 1 → δ (foot z) = bentDepth (V z.1) z.2 := fun z hz => by
    simp only [foot, if_pos hz]
    exact depth_slide c hz (bentDepth_mem ((hV2 _).trans_le hz) (ht2 _))
  have hmem : ∀ z, (z.2 * V z.1) ^ 2 ≤ δ (foot z) := fun z => by
    by_cases hz : δ (D.incl z.1).1 ≤ 1
    · rw [hfoot2 z hz]
      exact mul_sq_le_bentDepth (ht2 _)
    · simp only [foot, if_neg hz]
      rw [mul_pow, hV2]
      exact mul_le_of_le_one_left (hd.nonneg _) (ht2 _)
  let P : D.surface.surface.carrier × Icc (-1 : ℝ) 1 → X.carrier × ℝ := fun z =>
    (foot z, z.2 * V z.1)
  have hP : Continuous P := hfoot.prodMk
    ((continuous_subtype_val.comp continuous_snd).mul (hVc.comp continuous_fst))
  have hPinv : ∀ z, rescale h δ (foot z, rescale δ h (P z)) = z.2 * V z.1 := fun z =>
    rescale_rescale (p := P z) hd.nonneg hh.nonneg h0 (hmem z)
  refine ⟨⟨fun z => (foot z, rescale δ h (P z)), hfoot.prodMk
    ((continuousOn_rescale hd.contMDiff.continuous hh.contMDiff.continuous hd.nonneg hh.nonneg
      h0').comp_continuous hP hmem)⟩, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact rescale_sq_le (p := P z) hd.nonneg hh.nonneg (hmem z)
    · intro p hp
      have hy := rescale_sq_le hh.nonneg hd.nonneg hp
      have hback := rescale_rescale hh.nonneg hd.nonneg h0' hp
      -- the point of the upper sheet over a point of the sheet
      have hup : ∀ x, ∃ s, (D.incl s).1 = x ∧ V s = √(δ x) := fun x => by
        obtain ⟨s, hs⟩ : ((x, √(h x)) : X.carrier × ℝ) ∈ range D.incl := by
          rw [D.range_incl]
          exact Real.sq_sqrt (hh.nonneg x)
        refine ⟨s, congrArg Prod.fst hs, ?_⟩
        have hnn : 0 ≤ V s := by
          simp only [V, rescale, hs]
          positivity
        rw [← Real.sqrt_sq hnn, hV2, hs]
      by_cases hp1 : δ p.1 ≤ 1
      · obtain ⟨v, hv0, hv1, t, ht, htv, hbent⟩ := exists_bentDepth_eq hp1 hy
        obtain ⟨s, hs, hVs⟩ := hup (slide c p.1 (v ^ 2))
        rw [show δ (slide c p.1 (v ^ 2)) = v ^ 2 from depth_slide c hp1 ⟨sq_nonneg v, hv1⟩,
          Real.sqrt_sq hv0] at hVs
        have hf : foot (s, ⟨t, ht⟩) = p.1 := by
          have h1 : δ (D.incl s).1 ≤ 1 := by rw [← hV2, hVs]; exact hv1
          simp only [foot, if_pos h1]
          rw [hs, hVs, hbent, slide_slide c hp1, slide_depth c hp1]
        refine ⟨(s, ⟨t, ht⟩), Prod.ext hf ?_⟩
        show rescale δ h (foot (s, ⟨t, ht⟩), t * V s) = p.2
        rw [hf, hVs, htv, hback]
      · obtain ⟨s, hs, hVs⟩ := hup p.1
        have hpos : 0 < √(δ p.1) := Real.sqrt_pos.2 (zero_lt_one.trans (not_le.1 hp1))
        have ht : rescale h δ p / √(δ p.1) ∈ Icc (-1 : ℝ) 1 := by
          refine abs_le.1 ?_
          rw [abs_div, abs_of_pos hpos, div_le_one hpos]
          exact Real.abs_le_sqrt hy
        have hf : foot (s, ⟨_, ht⟩) = p.1 := by
          simp only [foot, hs, if_neg hp1]
        refine ⟨(s, ⟨_, ht⟩), Prod.ext hf ?_⟩
        show rescale δ h (foot (s, ⟨_, ht⟩), rescale h δ p / √(δ p.1) * V s) = p.2
        rw [hf, hVs, div_mul_cancel₀ _ hpos.ne', hback]
  · rintro ⟨s, t⟩ ⟨s', t'⟩
    constructor
    · intro heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have hprod : (t : ℝ) * V s = t' * V s' := by
        rw [← hPinv (s, t), ← hPinv (s', t'), h1, h2]
      -- the places are equal or opposite, over one point
      have key : (D.incl s').1 = (D.incl s).1 ∧
          (V s' = V s ∧ (t' : ℝ) = t ∨ V s' = -V s ∧ (t' : ℝ) = -t) := by
        by_cases hs : δ (D.incl s).1 ≤ 1 <;> by_cases hs' : δ (D.incl s').1 ≤ 1
        · have hb : bentDepth (V s) t = bentDepth (V s') t' := by
            rw [← hfoot2 (s, t) hs, ← hfoot2 (s', t') hs', h1]
          have hor := eq_or_eq_neg_of_bentDepth hprod hb
          refine ⟨?_, hor⟩
          have hδ : δ (D.incl s').1 = δ (D.incl s).1 := by
            rw [← hV2, ← hV2]
            rcases hor with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
            exact neg_sq _
          simp only [foot, if_pos hs, if_pos hs'] at h1
          have h3 := congrArg (fun x => slide c x (δ (D.incl s).1)) h1
          simp only [slide_slide c hs, slide_slide c hs'] at h3
          rw [← hδ, slide_depth c hs', hδ, slide_depth c hs] at h3
          exact h3.symm
        · have h3 := hfoot2 (s, t) hs
          rw [h1] at h3
          simp only [foot, if_neg hs'] at h3
          exact absurd (h3.trans_le (bentDepth_mem ((hV2 _).trans_le hs) (ht2 _)).2) hs'
        · have h3 := hfoot2 (s', t') hs'
          rw [← h1] at h3
          simp only [foot, if_neg hs] at h3
          exact absurd (h3.trans_le (bentDepth_mem ((hV2 _).trans_le hs') (ht2 _)).2) hs
        · simp only [foot, if_neg hs, if_neg hs'] at h1
          refine ⟨h1.symm, ?_⟩
          have hne : V s ≠ 0 := fun h => hs (by rw [← hV2, h]; norm_num)
          rcases sq_eq_sq_iff_eq_or_eq_neg.1
            (show V s' ^ 2 = V s ^ 2 by rw [hV2, hV2, h1]) with h | h
          · refine Or.inl ⟨h, ?_⟩
            rw [h] at hprod
            exact (mul_right_cancel₀ hne hprod).symm
          · refine Or.inr ⟨h, ?_⟩
            rw [h, mul_neg, ← neg_mul] at hprod
            rw [mul_right_cancel₀ hne hprod, neg_neg]
      obtain ⟨hx, ⟨hv, ht⟩ | ⟨hv, ht⟩⟩ := key
      · refine Or.inl (Prod.ext (D.injective_incl (Prod.ext hx ?_)) (Subtype.ext ht))
        rw [← hVinv s', ← hVinv s, hx, hv]
      · refine Or.inr ⟨Prod.ext hx ?_, ht⟩
        show (D.incl s').2 = -(D.incl s).2
        rw [← hVinv s', ← hVinv s, hx, hv]
        simp [rescale]
    · rintro (he | ⟨he, ht⟩)
      · rw [he]
      · change D.incl s' = ((D.incl s).1, -(D.incl s).2) at he
        change (t' : ℝ) = -t at ht
        have hv : V s' = -V s := by
          simp only [V, rescale, he]
          ring
        have hx : (D.incl s').1 = (D.incl s).1 := by rw [he]
        have hf : foot (s', t') = foot (s, t) := by
          simp only [foot, hx, hv, ht, bentDepth, neg_sq]
        refine Prod.ext hf.symm ?_
        show rescale δ h (foot (s, t), t * V s) = rescale δ h (foot (s', t'), t' * V s')
        rw [hf, hv, ht, neg_mul_neg]
  · intro s
    have hf : foot (s, ⟨1, by norm_num⟩) = (D.incl s).1 := by
      simp only [foot]
      split_ifs with hs
      · rw [bentDepth_one, hV2, slide_depth c hs]
      · rfl
    refine Prod.ext hf ?_
    show rescale δ h (foot (s, _), 1 * V s) = (D.incl s).2
    rw [hf, one_mul, hVinv]
  · intro s
    show rescale δ h (foot (s, _), 0 * V s) = 0
    rw [zero_mul, rescale, zero_mul]

/-- **The connecting manifold is a quotient of the product of the double and an interval.** -/
theorem exists_isQuotientMap [RightRigidCategory C]
    {W : BordismB (DGGPR.DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e) :
    ∃ q : D.surface.surface.carrier × Icc (-1 : ℝ) 1 → W.carrier, Topology.IsQuotientMap q ∧
      (∀ z w, q z = q w ↔ w = z ∨
        D.incl w.1 = ((D.incl z.1).1, -(D.incl z.1).2) ∧ (w.2 : ℝ) = -z.2) ∧
      (∀ s, q (s, ⟨1, by norm_num⟩) = W.outEnd s) ∧ ∀ s, (e (q (s, ⟨0, by norm_num⟩))).2 = 0 := by
  obtain ⟨Q, hrange, heq, hone, hzero⟩ := exists_regionQuotient D
  have hQ : ∀ z, ∃ w, e w = Q z := fun z => by
    have h : Q z ∈ range e := by
      rw [he.range_eq, ← hrange]
      exact mem_range_self z
    exact h
  choose q hq using hQ
  have hemb : Topology.IsClosedEmbedding e :=
    he.contMDiff.continuous.isClosedEmbedding he.injective
  have hqc : Continuous q := hemb.isInducing.continuous_iff.2
    (by rw [show e ∘ q = Q from funext hq]; exact Q.continuous)
  have hqs : Function.Surjective q := fun w => by
    obtain ⟨z, hz⟩ : e w ∈ range Q := by
      rw [hrange, ← he.range_eq]
      exact mem_range_self w
    exact ⟨z, he.injective ((hq z).trans hz)⟩
  refine ⟨q, hqc.isClosedMap.isQuotientMap hqc hqs, fun z w => ?_, fun s => ?_, fun s => ?_⟩
  · rw [← heq, ← hq, ← hq, he.injective.eq_iff]
  · exact he.injective ((hq _).trans ((hone s).trans (he.outEnd s).symm))
  · rw [hq, hzero]

end FurtherTheory.FRSCorrelator

end
