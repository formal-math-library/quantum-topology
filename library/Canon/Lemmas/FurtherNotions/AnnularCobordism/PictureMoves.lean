/-
Building pictures from arcs.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PictureArcs

/-!
# Moving and building pictures

Finitely many disjoint arcs with the right ends form a picture.  Arcs are carried to arcs by
diffeomorphisms of the plane that keep the levels, in particular by the maps that slide the right
side of the plane by two units over some levels, and by the reflection that exchanges the levels
`0` and `1`.

## Main definitions

* `FurtherNotions.AnnularCobordism.slideMap`: the sliding maps.
* `FurtherNotions.AnnularCobordism.Picture.flip`: a picture upside down.

## Main results

* `FurtherNotions.AnnularCobordism.exists_picture`: arcs form a picture.
* `FurtherNotions.AnnularCobordism.IsArc.slide`: arcs after sliding.
* `FurtherNotions.AnnularCobordism.isArc_turn`: a strand that turns up.
-/

open Set Function Filter Topology Metric Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

open PlaneCurve (IsCurveAt)

variable {K K' : Set ℂ} {e e' : Bool × ℝ}

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- **Disjoint arcs form a picture.** -/
theorem exists_picture {ι : Type*} [Finite ι] {K : ι → Set ℂ} {e e' : ι → Bool × ℝ}
    (h : ∀ i, IsArc (K i) (e i) (e' i)) (hd : Pairwise (Disjoint on K)) {n m : ℕ}
    (hn : ∀ r, (∃ i, (false, r) = e i ∨ (false, r) = e' i) ↔ ∃ k < n, r = k + 1)
    (hm : ∀ r, (∃ i, (true, r) = e i ∨ (true, r) = e' i) ↔ ∃ k < m, r = k + 1) :
    ∃ α : Picture n m, α.carrier = ⋃ i, K i := by
  choose a b ha hab using fun i => (h i).exists_bound
  choose ε hε hc using fun i => (h i).exists_collar
  obtain ⟨a₀, ha₀, ha₀a⟩ := exists_pos_le ha
  obtain ⟨ε₀, hε₀, hε₀ε⟩ := exists_pos_le hε
  obtain ⟨b₀, hb₀⟩ := (finite_range b).bddAbove
  refine ⟨⟨⋃ i, K i, isClosed_iUnion_of_finite fun i => (h i).isClosed, fun p hp => ?_,
    ⟨a₀, b₀, ha₀, fun p hp => ?_⟩, ε₀, hε₀, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩, rfl⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    have hcl : IsClosed (⋃ j : {j // j ≠ i}, K j) :=
      isClosed_iUnion_of_finite fun j => (h j).isClosed
    refine ((h i).isCurveAt p hi).of_inter_eq hcl.isOpen_compl ?_ ?_
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun j hj => (hd j.2).le_bot ⟨hj, hi⟩
    · ext q
      refine ⟨fun h1 => ⟨mem_iUnion.2 ⟨i, h1.1⟩, h1.2⟩, fun h1 => ⟨?_, h1.2⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h1.1
      by_cases hij : j = i
      · exact hij ▸ hj
      · exact absurd (mem_iUnion.2 ⟨⟨j, hij⟩, hj⟩) h1.2
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ⟨(ha₀a i).trans (hab i p hi).1, (hab i p hi).2.trans (hb₀ (mem_range_self i))⟩
  · rw [mem_iUnion, ← hn]
    exact exists_congr fun i => (hc i p).1 (hp.trans_le (hε₀ε i))
  · rw [mem_iUnion, ← hm]
    exact exists_congr fun i => (hc i p).2 (by linarith [hε₀ε i])

/-- The preimage of an arc under a diffeomorphism of the plane. -/
theorem IsArc.preimage (h : IsArc K e e') {T : ℂ → ℂ} (hT : ContDiff ℝ ∞ T) (hb : Bijective T)
    (hd : ∀ p, Injective (fderiv ℝ T p)) {f f' : Bool × ℝ}
    (hbound : ∃ a b : ℝ, 0 < a ∧ ∀ p, T p ∈ K → a ≤ p.re ∧ p.re ≤ b)
    (hcollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℂ,
      (p.im < ε → (T p ∈ K ↔ (false, p.re) = f ∨ (false, p.re) = f')) ∧
        (1 - ε < p.im → (T p ∈ K ↔ (true, p.re) = f ∨ (true, p.re) = f'))) :
    IsArc (T ⁻¹' K) f f' := by
  have hd' : ∀ p, Bijective (fderiv ℝ T p) := fun p =>
    ⟨hd p, LinearMap.surjective_of_injective (f := (fderiv ℝ T p).toLinearMap) (hd p)⟩
  have hopen : IsOpenMap T := isOpenMap_of_hasStrictFDerivAt_equiv
    (f' := fun z => (LinearEquiv.ofBijective (fderiv ℝ T z : ℂ →ₗ[ℝ] ℂ)
      (hd' z)).toContinuousLinearEquiv) fun z => hT.contDiffAt.hasStrictFDerivAt (by simp)
  exact ⟨h.isClosed.preimage hT.continuous,
    h.isPreconnected.preimage_of_isOpenMap hb.1 hopen fun p _ => hb.2 p,
    fun p hp => isCurveAt_preimage (h.isCurveAt _ hp) hT (hd' p).2, hbound, hcollar⟩

/-! ### Sliding -/

/-- The line with its part right of `a + 1 / 2` slid by up to `2 w`. -/
def slide (a w r : ℝ) : ℝ := r + 2 * w * Real.smoothTransition (2 * (r - a) - 1)

/-- Up to `a + 1 / 2` nothing slides. -/
theorem slide_of_le {a r : ℝ} (w : ℝ) (h : r ≤ a + 1 / 2) : slide a w r = r := by
  rw [slide, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- From `a + 1` on everything slides by `2 * w`. -/
theorem slide_of_ge {a r : ℝ} (w : ℝ) (h : a + 1 ≤ r) : slide a w r = r + 2 * w := by
  rw [slide, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Sliding by zero is the identity. -/
theorem slide_zero (a r : ℝ) : slide a 0 r = r := by
  rw [slide, mul_zero, zero_mul, add_zero]

/-- Sliding to the right keeps the order of the points. -/
theorem strictMono_slide {a w : ℝ} (hw : 0 ≤ w) : StrictMono (slide a w) := fun r s hrs =>
  add_lt_add_of_lt_of_le hrs (mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (by linarith)) (by linarith))

/-- Sliding to the right moves no point to the left. -/
theorem le_slide {a w : ℝ} (hw : 0 ≤ w) (r : ℝ) : r ≤ slide a w r :=
  le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

/-- Sliding to the right moves no point by more than `2 * w`. -/
theorem slide_le {a w : ℝ} (hw : 0 ≤ w) (r : ℝ) : slide a w r ≤ r + 2 * w :=
  add_le_add_right (mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)) r

/-- The slid point depends smoothly on the place, the size of the slide and the point. -/
theorem contDiff_slide : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => slide x.1 x.2.1 x.2.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  exact h2.add ((contDiff_const.mul h1).mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (h2.sub contDiff_fst)).sub contDiff_const)))

/-- Sliding to the right is a bijection of the line. -/
theorem bijective_slide {a w : ℝ} (hw : 0 ≤ w) : Bijective (slide a w) := by
  refine ⟨(strictMono_slide hw).injective, Continuous.surjective ?_ ?_ ?_⟩
  · exact contDiff_slide.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  · exact tendsto_atTop_mono (le_slide hw) tendsto_id
  · exact tendsto_atBot_mono (slide_le hw) (tendsto_atBot_add_const_right _ _ tendsto_id)

/-- The plane slid by `2 w t` over the level `t`. -/
def slideMap (a : ℝ) (w : ℝ → ℝ) (p : ℂ) : ℂ := ⟨slide a (w p.im) p.re, p.im⟩

section SlideMap

variable {a : ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t, 0 ≤ w t)

include hw

/-- The sliding map of a smooth function is smooth. -/
theorem contDiff_slideMap : ContDiff ℝ ∞ (slideMap a w) :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_slide.comp (contDiff_const.prodMk
    ((hw.comp Complex.imCLM.contDiff).prodMk Complex.reCLM.contDiff))).prodMk
      Complex.imCLM.contDiff)

include hw0

/-- The sliding map of a smooth nonnegative function has an injective differential. -/
theorem injective_fderiv_slideMap (p : ℂ) : Injective (fderiv ℝ (slideMap a w) p) := by
  have h1 := ((contDiff_slideMap (a := a) hw).differentiable (by simp) p).hasFDerivAt
  rw [injective_iff_map_eq_zero]
  intro v hv
  have him : v.im = 0 := by
    have h2 := Complex.imCLM.hasFDerivAt.comp p h1
    have h3 : Complex.imCLM ∘ slideMap a w = Complex.imCLM := rfl
    rw [h3] at h2
    have h4 := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) (Complex.imCLM.hasFDerivAt.unique h2)
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h4
    exact h4
  have hre : (fderiv ℝ (slideMap a w) p 1).re =
      1 + 2 * w p.im * (deriv Real.smoothTransition (2 * (p.re - a) - 1) * 2) := by
    have h2 : HasDerivAt (fun t : ℝ => p + t • (1 : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add p
    have h3 : HasFDerivAt (slideMap a w) (fderiv ℝ (slideMap a w) p) (p + (0 : ℝ) • (1 : ℂ)) := by
      rwa [zero_smul, add_zero]
    have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3.comp_hasDerivAt (0 : ℝ) h2)
    have h5 : HasDerivAt (fun t : ℝ => (p.re + t) + 2 * w p.im *
        Real.smoothTransition (2 * (p.re + t - a) - 1))
        (1 + 2 * w p.im * (deriv Real.smoothTransition (2 * (p.re + 0 - a) - 1) * 2)) 0 := by
      have h6 : HasDerivAt (fun t : ℝ => 2 * (p.re + t - a) - 1) 2 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).const_add p.re).sub_const a).const_mul 2).sub_const 1
      have h7 : HasDerivAt (fun t : ℝ => p.re + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add p.re
      exact h7.add ((((Real.smoothTransition.contDiff (n := 1)).differentiable
        (by simp) _).hasDerivAt.comp (0 : ℝ) h6).const_mul _)
    rw [add_zero] at h5
    refine h4.unique (h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp [slideMap, slide]
  have hpos : 0 < (fderiv ℝ (slideMap a w) p 1).re := by
    rw [hre]
    have := Real.smoothTransition.monotone.deriv_nonneg (x := 2 * (p.re - a) - 1)
    have := hw0 p.im
    positivity
  have hv' : v = v.re • (1 : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hv', map_smul] at hv
  have h2 := congrArg Complex.re hv
  rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.zero_re] at h2
  exact Complex.ext ((mul_eq_zero.1 h2).resolve_right hpos.ne') him

omit hw in
/-- The sliding map of a nonnegative function is a bijection of the plane. -/
theorem bijective_slideMap : Bijective (slideMap a w) := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · have h1 : p.im = q.im := (congrArg Complex.im h :)
    have h2 : slide a (w p.im) p.re = slide a (w q.im) q.re := congrArg Complex.re h
    rw [h1] at h2
    exact Complex.ext ((bijective_slide (hw0 _)).1 h2) h1
  · obtain ⟨r, hr⟩ := (bijective_slide (a := a) (hw0 q.im)).2 q.re
    exact ⟨⟨r, q.im⟩, Complex.ext hr rfl⟩

/-- **Arcs after sliding.**  If nothing moves at the lower levels, and the width of the slide is
constant at the upper ones, the preimage of an arc is an arc. -/
theorem IsArc.slide (h : IsArc K e e') (ha : 0 ≤ a) {ε w₁ : ℝ} (hε : 0 < ε)
    (hbot : ∀ t < ε, w t = 0) (htop : ∀ t, 1 - ε < t → w t = w₁) {f f' : Bool × ℝ}
    (hf : e = (f.1, AnnularCobordism.slide a (if f.1 then w₁ else 0) f.2))
    (hf' : e' = (f'.1, AnnularCobordism.slide a (if f'.1 then w₁ else 0) f'.2)) :
    IsArc (slideMap a w ⁻¹' K) f f' := by
  obtain ⟨a₀, b₀, ha₀, hab⟩ := h.exists_bound
  obtain ⟨ε₀, hε₀, hc⟩ := h.exists_collar
  have hw₁ : 0 ≤ w₁ := htop 1 (sub_lt_self 1 hε) ▸ hw0 1
  refine h.preimage (contDiff_slideMap hw) (bijective_slideMap hw0)
    (injective_fderiv_slideMap hw hw0) ⟨min a₀ (1 / 2), b₀, by positivity, fun p hp => ?_⟩
    ⟨min ε ε₀, by positivity, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨h1, h2⟩ : a₀ ≤ AnnularCobordism.slide a (w p.im) p.re ∧
        AnnularCobordism.slide a (w p.im) p.re ≤ b₀ := hab _ hp
    refine ⟨?_, (le_slide (hw0 _) _).trans h2⟩
    rcases le_total p.re (1 / 2) with h3 | h3
    · rw [slide_of_le _ (by linarith)] at h1
      exact (min_le_left _ _).trans h1
    · exact (min_le_right _ _).trans h3
  · have h1 : slideMap a w p = p := Complex.ext (by
      simp only [slideMap, hbot _ (hp.trans_le (min_le_left _ _)), slide_zero]) rfl
    rw [h1, (hc p).1 (hp.trans_le (min_le_right _ _)), hf, hf']
    have h2 : ∀ d : Bool × ℝ, (false, p.re) = (d.1, AnnularCobordism.slide a
        (if d.1 then w₁ else 0) d.2) ↔ (false, p.re) = d := by
      rintro ⟨_ | _, r⟩
      · simp [slide_zero]
      · simp
    rw [h2, h2]
  · have h0 : 1 - ε < p.im := by linarith [min_le_left ε ε₀]
    rw [(hc (slideMap a w p)).2 (by
      change 1 - ε₀ < p.im
      linarith [min_le_right ε ε₀]), hf, hf']
    have h1 : (slideMap a w p).re = AnnularCobordism.slide a w₁ p.re := by
      simp only [slideMap, htop _ h0]
    have h2 : ∀ d : Bool × ℝ, (true, (slideMap a w p).re) = (d.1, AnnularCobordism.slide a
        (if d.1 then w₁ else 0) d.2) ↔ (true, p.re) = d := by
      rintro ⟨_ | _, r⟩
      · simp
      · simp [h1, (bijective_slide hw₁).1.eq_iff]
    rw [h2, h2]

end SlideMap

/-! ### Graphs and turns -/

/-- The graph of a function that is constant at the ends is an arc. -/
theorem isArc_graph {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {r₀ r₁ a b ε : ℝ} (hε : 0 < ε)
    (hbot : ∀ t < ε, u t = r₀) (htop : ∀ t, 1 - ε < t → u t = r₁) (ha : 0 < a) (hau : ∀ t, a ≤ u t)
    (hub : ∀ t, u t ≤ b) : IsArc {p | p.re = u p.im} (false, r₀) (true, r₁) := by
  have hr : {p : ℂ | p.re = u p.im} = range fun t : ℝ => (⟨u t, t⟩ : ℂ) := by
    ext p
    constructor
    · intro hp
      exact ⟨p.im, Complex.ext (Eq.symm hp) rfl⟩
    · rintro ⟨t, rfl⟩
      rfl
  refine ⟨isClosed_eq Complex.continuous_re (hu.continuous.comp Complex.continuous_im), ?_,
    fun p hp => ?_, ⟨a, b, ha, fun p hp => ?_⟩, ε, hε, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · rw [hr]
    exact isPreconnected_range (Complex.equivRealProdCLM.symm.continuous.comp
      (hu.continuous.prodMk continuous_id))
  · refine ⟨univ, fun q => q.re - u q.im, isOpen_univ, mem_univ p,
      (Complex.reCLM.contDiff.sub (hu.comp Complex.imCLM.contDiff)).contDiffOn, ?_, ?_⟩
    · have h1 : HasFDerivAt (fun q : ℂ => q.re - u q.im)
          (Complex.reCLM - deriv u p.im • Complex.imCLM) p :=
        Complex.reCLM.hasFDerivAt.sub ((hu.differentiable (by simp)
          p.im).hasDerivAt.comp_hasFDerivAt p Complex.imCLM.hasFDerivAt)
      rw [h1.fderiv]
      intro h2
      have h3 := congrArg (fun A : ℂ →L[ℝ] ℝ => A 1) h2
      simp at h3
    · ext q
      simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, and_true, sub_eq_zero]
  · rw [show p.re = u p.im from hp]
    exact ⟨hau _, hub _⟩
  · rw [mem_ofPred_eq, hbot _ hp]
    simp
  · rw [mem_ofPred_eq, htop _ hp]
    simp

/-- The squared half-width of a strand that turns up at the level `t₀`, and is vertical from the
level `t₁` on. -/
theorem exists_turnProfile {t₀ t₁ : ℝ} (h : t₀ < t₁) : ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧
    (∀ t < t₀, v t < 0) ∧ (∀ t, t₀ < t → 0 < v t) ∧ (∀ t, v t ≤ 1 / 4) ∧
      (∀ t, t₁ ≤ t → v t = 1 / 4) ∧ 0 < deriv v t₀ := by
  have hd : 0 < t₁ - t₀ := sub_pos.2 h
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * (t - t₀) / (t₁ - t₀) - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _).sub contDiff_const)
  have hχ0 : ∀ t, t ≤ (t₀ + t₁) / 2 → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hd]
      linarith)
  have hχ1 : ∀ t, t₁ ≤ t → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hd]
    linarith)
  have hχn : ∀ t, 0 ≤ χ t := fun t => Real.smoothTransition.nonneg _
  have hχl : ∀ t, χ t ≤ 1 := fun t => Real.smoothTransition.le_one _
  set k : ℝ := (4 * (t₁ - t₀))⁻¹
  have hk : 0 < k := by positivity
  have hk1 : k * (t₁ - t₀) = 1 / 4 := by
    simp only [k]
    field_simp
  refine ⟨fun t => (1 - χ t) * (k * (t - t₀)) + χ t * (1 / 4), ?_, fun t ht => ?_, fun t ht => ?_,
    fun t => ?_, fun t ht => ?_, ?_⟩
  · exact ((contDiff_const.sub hχ).mul (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
      (hχ.mul contDiff_const)
  · beta_reduce
    rw [hχ0 t (by linarith)]
    nlinarith
  · beta_reduce
    rcases (hχl t).lt_or_eq with h1 | h1
    · have := mul_pos (sub_pos.2 h1) (mul_pos hk (sub_pos.2 ht))
      have := hχn t
      positivity
    · rw [h1]
      norm_num
  · beta_reduce
    rcases le_total t t₁ with h1 | h1
    · have h2 : k * (t - t₀) ≤ 1 / 4 := by
        rw [← hk1]
        exact mul_le_mul_of_nonneg_left (by linarith) hk.le
      nlinarith [hχn t, hχl t]
    · rw [hχ1 t h1]
      norm_num
  · beta_reduce
    rw [hχ1 t ht]
    norm_num
  · have h1 : (fun t => (1 - χ t) * (k * (t - t₀)) + χ t * (1 / 4)) =ᶠ[𝓝 t₀]
        fun t => k * (t - t₀) := by
      filter_upwards [Iio_mem_nhds (show t₀ < (t₀ + t₁) / 2 by linarith)] with t ht
      rw [hχ0 t (le_of_lt ht)]
      ring
    rw [h1.deriv_eq, deriv_const_mul_field, deriv_sub_const, deriv_id'', mul_one]
    exact hk

/-- **A strand that turns up is an arc.** -/
theorem isArc_turn {c t₀ t₁ : ℝ} {v : ℝ → ℝ} (hc : 1 / 2 < c) (ht₀ : 0 < t₀) (ht₁ : t₁ < 1)
    (hv : ContDiff ℝ ∞ v) (hneg : ∀ t < t₀, v t < 0) (hpos : ∀ t, t₀ < t → 0 < v t)
    (hle : ∀ t, v t ≤ 1 / 4) (heq : ∀ t, t₁ ≤ t → v t = 1 / 4) (hd : 0 < deriv v t₀) :
    IsArc (Picture.turn (fun _ => c) v) (true, c - 1 / 2) (true, c + 1 / 2) := by
  have h0 : ∀ p ∈ Picture.turn (fun _ => c) v, t₀ ≤ p.im := fun p hp => by
    by_contra! h1
    have h2 : (p.re - c) ^ 2 = v p.im := hp
    linarith [hneg _ h1, sq_nonneg (p.re - c)]
  have hv0 : v t₀ = 0 := by
    have h1 : v t₀ ≤ 0 := le_of_tendsto (hv.continuous.tendsto t₀ |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Iio t₀) fun t ht => (hneg t ht).le)
    have h2 : 0 ≤ v t₀ := ge_of_tendsto (hv.continuous.tendsto t₀ |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi t₀) fun t ht => (hpos t ht).le)
    exact le_antisymm h1 h2
  refine ⟨isClosed_eq (by fun_prop) (hv.continuous.comp Complex.continuous_im), ?_, fun p hp => ?_,
    ⟨c - 1 / 2, c + 1 / 2, by linarith, fun p hp => ?_⟩, min t₀ (1 - t₁), by
      rw [lt_min_iff]
      exact ⟨ht₀, by linarith⟩, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · -- the two branches meet at the turning point
    have hbr : ∀ σ : ℝ, IsPreconnected ((fun t : ℝ => (⟨c + σ * √(v t), t⟩ : ℂ)) '' Ici t₀) :=
      fun σ => isPreconnected_Ici.image _ (Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const.add (continuous_const.mul hv.continuous.sqrt)).prodMk
          continuous_id)).continuousOn
    have hsub : ∀ σ : ℝ, σ ^ 2 = 1 → (fun t : ℝ => (⟨c + σ * √(v t), t⟩ : ℂ)) '' Ici t₀ ⊆
        Picture.turn (fun _ => c) v := by
      rintro σ hσ _ ⟨t, ht, rfl⟩
      have h1 : 0 ≤ v t := (mem_Ici.1 ht).eq_or_lt.elim (fun h => by rw [← h, hv0])
        fun h => (hpos t h).le
      change (c + σ * √(v t) - c) ^ 2 = v t
      rw [add_sub_cancel_left, mul_pow, hσ, one_mul, Real.sq_sqrt h1]
    refine isPreconnected_of_forall (⟨c, t₀⟩ : ℂ) fun p hp => ?_
    have h1 : (p.re - c) ^ 2 = v p.im := hp
    rcases le_total c p.re with h2 | h2
    · refine ⟨_, hsub 1 (by norm_num), ⟨t₀, self_mem_Ici, by simp [hv0]⟩, ⟨p.im, h0 p hp, ?_⟩,
        hbr 1⟩
      refine Complex.ext ?_ rfl
      change c + 1 * √(v p.im) = p.re
      rw [← h1, Real.sqrt_sq (by linarith)]
      ring
    · refine ⟨_, hsub (-1) (by norm_num), ⟨t₀, self_mem_Ici, by simp [hv0]⟩,
        ⟨p.im, h0 p hp, ?_⟩, hbr (-1)⟩
      refine Complex.ext ?_ rfl
      change c + -1 * √(v p.im) = p.re
      rw [← h1, ← neg_sub, neg_sq, Real.sqrt_sq (by linarith)]
      ring
  · have h1 : (p.re - c) ^ 2 = v p.im := hp
    have hf : HasFDerivAt (fun q : ℂ => (q.re - c) ^ 2 - v q.im)
        ((2 * (p.re - c)) • Complex.reCLM - deriv v p.im • Complex.imCLM) p := by
      have h2 : HasFDerivAt (fun q : ℂ => q.re - c) Complex.reCLM p :=
        Complex.reCLM.hasFDerivAt.sub_const c
      have h3 := (hv.differentiable (by simp) p.im).hasDerivAt.comp_hasFDerivAt p
        Complex.imCLM.hasFDerivAt
      refine ((h2.pow 2).sub h3).congr_fderiv ?_
      ext v; simp
    refine ⟨univ, fun q => (q.re - c) ^ 2 - v q.im, isOpen_univ, mem_univ p, ?_, ?_, ?_⟩
    · exact (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).sub
        (hv.comp Complex.imCLM.contDiff)).contDiffOn
    · rw [hf.fderiv]
      intro h2
      have h3 := congrArg (fun A : ℂ →L[ℝ] ℝ => A 1) h2
      have h4 := congrArg (fun A : ℂ →L[ℝ] ℝ => A Complex.I) h2
      simp at h3 h4
      rw [h3, zero_pow two_ne_zero] at h1
      rcases (h0 p hp).eq_or_lt with h5 | h5
      · rw [← h5] at h4
        exact hd.ne' h4
      · exact (hpos _ h5).ne h1
    · ext q
      simp only [Picture.turn, mem_inter_iff, mem_ofPred_eq, mem_univ, and_true, sub_eq_zero]
  · have h1 : (p.re - c) ^ 2 = v p.im := hp
    have h2 := hle p.im
    constructor <;> nlinarith
  · refine iff_of_false (fun h1 => ?_) (by simp)
    linarith [h0 p h1, min_le_left t₀ (1 - t₁)]
  · have h1 : p ∈ Picture.turn (fun _ => c) v ↔ (p.re - c) ^ 2 = (1 / 2) ^ 2 := by
      rw [← show v p.im = (1 / 2) ^ 2 by
        rw [heq _ (by linarith [min_le_right t₀ (1 - t₁)])]
        norm_num]
      exact Iff.rfl
    rw [h1, sq_eq_sq_iff_eq_or_eq_neg, Prod.mk.injEq, Prod.mk.injEq, or_comm]
    simp only [true_and]
    refine or_congr ?_ ?_ <;> constructor <;> intro h2 <;> linarith

/-! ### Upside down -/

/-- The reflection of the half-plane that exchanges the levels `0` and `1`. -/
def mirror (p : ℂ) : ℂ := ⟨p.re, 1 - p.im⟩

/-- The reflection is its own inverse. -/
theorem mirror_mirror (p : ℂ) : mirror (mirror p) = p := Complex.ext rfl (sub_sub_cancel 1 p.im)

/-- The reflection is smooth. -/
theorem contDiff_mirror : ContDiff ℝ ∞ mirror :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (Complex.reCLM.contDiff.prodMk (contDiff_const.sub Complex.imCLM.contDiff))

/-- The reflection has a bijective differential. -/
theorem bijective_fderiv_mirror (p : ℂ) : Bijective (fderiv ℝ mirror p) := by
  have h0 : ∀ q, HasFDerivAt mirror (fderiv ℝ mirror q) q := fun q =>
    (contDiff_mirror.differentiable (by simp) q).hasFDerivAt
  have h1 := (h0 (mirror p)).comp p (h0 p)
  rw [show mirror ∘ mirror = id from funext mirror_mirror] at h1
  have h2 : Injective (fderiv ℝ mirror p) := LeftInverse.injective
    (g := fderiv ℝ mirror (mirror p)) fun v =>
      congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (h1.unique (hasFDerivAt_id p))
  exact ⟨h2, LinearMap.surjective_of_injective (f := (fderiv ℝ mirror p).toLinearMap) h2⟩

/-- An arc upside down. -/
theorem IsArc.flip (h : IsArc K e e') : IsArc (mirror ⁻¹' K) (!e.1, e.2) (!e'.1, e'.2) := by
  obtain ⟨a, b, ha, hab⟩ := h.exists_bound
  obtain ⟨ε, hε, hc⟩ := h.exists_collar
  have h1 : ∀ (d : Bool × ℝ) (x : Bool) (r : ℝ), (x, r) = (!d.1, d.2) ↔ (!x, r) = d := by
    rintro ⟨_ | _, s⟩ (_ | _) r <;> simp
  refine h.preimage contDiff_mirror (Involutive.bijective mirror_mirror)
    (fun p => (bijective_fderiv_mirror p).1) ⟨a, b, ha, fun p hp => hab (mirror p) hp⟩
    ⟨ε, hε, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · rw [h1, h1]
    exact (hc (mirror p)).2 (by
      change 1 - ε < 1 - p.im
      linarith)
  · rw [h1, h1]
    exact (hc (mirror p)).1 (by
      change 1 - p.im < ε
      linarith)

namespace Picture

variable {n m l : ℕ}

/-- A picture upside down. -/
def flip (α : Picture n m) : Picture m n where
  carrier := mirror ⁻¹' α.carrier
  isClosed := α.isClosed.preimage contDiff_mirror.continuous
  isCurveAt p hp := isCurveAt_preimage (α.isCurveAt _ hp) contDiff_mirror
    (bijective_fderiv_mirror p).2
  exists_bound := by
    obtain ⟨a, b, ha, hab⟩ := α.exists_bound
    exact ⟨a, b, ha, fun p hp => hab (mirror p) hp⟩
  exists_collar := by
    obtain ⟨ε, hε, hc⟩ := α.exists_collar
    exact ⟨ε, hε, fun p => ⟨fun hp => (hc (mirror p)).2 (by
      change 1 - ε < 1 - p.im
      linarith), fun hp => (hc (mirror p)).1 (by
        change 1 - p.im < ε
        linarith)⟩⟩

/-- A point lies on a picture turned upside down exactly if its mirror image lies on the picture. -/
theorem mem_flip {α : Picture n m} {p : ℂ} : p ∈ α.flip.carrier ↔ mirror p ∈ α.carrier := Iff.rfl

/-- A picture that is turned upside down twice is the picture itself. -/
theorem flip_flip (α : Picture n m) : α.flip.flip = α :=
  Picture.ext (Set.ext fun p => by rw [mem_flip, mem_flip, mirror_mirror])

end Picture

end FurtherNotions.AnnularCobordism
