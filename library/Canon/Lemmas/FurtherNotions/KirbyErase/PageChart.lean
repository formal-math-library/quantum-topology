/-
A chart of the front boundary along the page through the two feet of a standing 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.PageCoordinates
import Canon.Lemmas.FurtherNotions.KirbySteps.Push

/-!
# The page through a standing 1-handle

The vertical plane through the two feet of a standing 1-handle becomes a surface in the front
boundary, which runs through the handle.  We describe a chart of the front boundary along this
surface: near the handle it comes from a standard cable, and above the handle from space.

## Main definitions

* `FurtherNotions.KirbyErase.pageChart`: the chart.
* `FurtherNotions.KirbyErase.pageDomain`: the coordinates that we use.

## Main results

* `FurtherNotions.KirbyErase.IsPage.isLocalDiffeomorphAt_pageChart`,
  `FurtherNotions.KirbyErase.IsPage.injOn_pageChart`: it is an open embedding.
-/

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyErase

open RelativeHandlebody

/-- A map with a differentiable left inverse between spaces of the same dimension is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} {g : F → E} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hg : Differentiable ℝ g)
    (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  have h1 : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h2 : Injective (fderiv ℝ f x) := fun v w e => by
    have h3 : HasFDerivAt id ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
      ((hg (f x)).hasFDerivAt.comp x h1).congr_of_eventuallyEq (hgf.mono fun y hy => hy.symm)
    have h4 := h3.unique (hasFDerivAt_id x)
    calc v = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) v := by rw [h4]; rfl
      _ = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) w := congrArg (fderiv ℝ g (f x)) e
      _ = w := by rw [h4]; rfl
  exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective hf h1
    ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ f x).toLinearMap) hEF).1 h2⟩

variable {R : Region} {i : ℕ} {Z η T : ℝ} {p : ℂ × ℝ}

/-- The coordinates in the standard cable of a point near the handle. -/
def foldCoord (η : ℝ) (p : ℂ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((1 / 2 - pageDistance p.1, p.2), p.1.re / (2 * η * pageDistance p.1))

/-- The point of space that belongs to a point above the handle. -/
def flatPoint (i : ℕ) (Z η : ℝ) (p : ℂ × ℝ) : Space :=
  !₂[2 * i + 1 - p.1.re / (2 * η * pageHeight η p.1), p.2, Z + pageHeight η p.1 - 3 / 4]

/-- The coordinates of the points near the handle. -/
def nearDomain (η : ℝ) : Set ℂ :=
  {z | pageHeight η z < 3 / 2 ∧ 1 / 4 < pageDistance z ∧ pageDistance z < 3 / 4}

/-- The coordinates of the points above the handle, up to the height `T`. -/
def farDomain (η T : ℝ) : Set ℂ :=
  {z | 7 / 5 < pageHeight η z ∧ pageHeight η z < T ∧ |z.re| < 2 * η * pageHeight η z}

/-- The coordinates of the page above a standing handle, up to the height `15 / 2` above it. -/
def pageDomain : Set ℂ :=
  nearDomain (1 / 16) ∪ farDomain (1 / 16) (33 / 4)

variable (R i Z η) in
/-- The chart along the page through the feet of the standard handle `i` at the height `Z`. -/
def pageChart (x₀ : R.Front) (p : ℂ × ℝ) : R.Front :=
  if pageHeight η p.1 ≤ 7 / 5 then
    R.cableChart x₀ (fun b q => standardFoot i Z b (cableRay 1 q)) (foldCoord η p)
  else R.point x₀ (flatPoint i Z η p)

/-- The coordinates of the points near the handle form an open set. -/
theorem isOpen_nearDomain (η : ℝ) : IsOpen (nearDomain η) :=
  (isOpen_lt (continuous_pageHeight η) continuous_const).inter
    ((isOpen_lt continuous_const continuous_pageDistance).inter
      (isOpen_lt continuous_pageDistance continuous_const))

/-- The coordinates of the points above the handle form an open set. -/
theorem isOpen_farDomain (η T : ℝ) : IsOpen (farDomain η T) :=
  (isOpen_lt continuous_const (continuous_pageHeight η)).inter
    ((isOpen_lt (continuous_pageHeight η) continuous_const).inter
      (isOpen_lt Complex.continuous_re.abs (continuous_const.mul (continuous_pageHeight η))))

/-- Off the middle of the handle, the coordinates in the standard cable depend on those of the page
by a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_foldCoord (hη : 0 < η) (hp : 0 < pageDistance p.1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (foldCoord η) p := by
  have h0 : ∀ᶠ y : ℂ × ℝ in 𝓝 p, 0 < pageDistance y.1 :=
    (continuous_pageDistance.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hp)
  refine isLocalDiffeomorphAt_of_leftInverse (by simp)
    (g := fun q => (page η (1 / 2 - q.1.1) q.2, q.1.2)) (h0.mono fun y hy => ?_) ?_
    (h0.mono fun y hy => ?_)
  · have h1 : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => pageDistance y.1) y :=
      (contDiffAt_pageDistance hy).comp y contDiffAt_fst
    exact ((contDiffAt_const.sub h1).prodMk contDiffAt_snd).prodMk
      ((Complex.reCLM.contDiff.contDiffAt.comp y contDiffAt_fst).div (contDiffAt_const.mul h1)
        (by positivity))
  · exact (((contDiff_page η).comp ((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).prodMk
      contDiff_snd)).prodMk (contDiff_snd.comp contDiff_fst)).differentiable (by simp)
  · refine Prod.ext ?_ rfl
    simp only [foldCoord, sub_sub_cancel]
    exact page_pageDistance hη hy

/-- Above the floor, the point of space that belongs to coordinates on the page depends on them by a
local diffeomorphism. -/
theorem isLocalDiffeomorphAt_flatPoint (hη : 0 < η) (hp : 0 < pageHeight η p.1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (flatPoint i Z η) p := by
  have h0 : ∀ᶠ y : ℂ × ℝ in 𝓝 p, 0 < pageHeight η y.1 :=
    ((continuous_pageHeight η).comp continuous_fst).continuousAt.eventually (lt_mem_nhds hp)
  refine isLocalDiffeomorphAt_of_leftInverse (by simp)
    (g := fun q : Space => (page η (2 * i + 1 - q 0) (q 2 - Z + 3 / 4), q 1))
    (h0.mono fun y hy => ?_) ?_ (h0.mono fun y hy => ?_)
  · have h1 : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => pageHeight η y.1) y :=
      (contDiffAt_pageHeight hη hy).comp y contDiffAt_fst
    refine (contDiffAt_piLp 2).2 fun j => ?_
    fin_cases j
    · exact contDiffAt_const.sub ((Complex.reCLM.contDiff.contDiffAt.comp y contDiffAt_fst).div
        (contDiffAt_const.mul h1) (by positivity))
    · exact contDiffAt_snd
    · exact (contDiffAt_const.add h1).sub contDiffAt_const
  · have h1 : ∀ j, ContDiff ℝ ∞ fun q : Space => q j := fun j =>
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff
    exact (((contDiff_page η).comp ((contDiff_const.sub (h1 0)).prodMk
      (((h1 2).sub contDiff_const).add contDiff_const))).prodMk (h1 1)).differentiable (by simp)
  · refine Prod.ext ?_ rfl
    have h2 : Z + pageHeight η y.1 - 3 / 4 - Z + 3 / 4 = pageHeight η y.1 := by ring
    simp only [flatPoint, Matrix.cons_val_zero, Matrix.cons_val, sub_sub_cancel, h2]
    exact page_pageHeight hη hy

/-- The height with its sign in the coordinates of the cable. -/
theorem abs_foldCoord (hη : 0 < η) (hp : 0 < pageDistance p.1) :
    |(foldCoord η p).2| = pageHeight η p.1 := by
  rw [foldCoord, abs_div, abs_re hη, abs_of_pos (by positivity)]
  field_simp

/-- Near the handle, the coordinates in the standard cable lie in the domain of this cable. -/
theorem foldCoord_mem (hη : 0 < η) (hp : p.1 ∈ nearDomain η) :
    foldCoord η p ∈ {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-(3 / 2)) (3 / 2 : ℝ) := by
  refine ⟨?_, abs_lt.1 ?_⟩
  · show |1 / 2 - pageDistance p.1| < 1 / 4
    exact abs_lt.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
  · rw [abs_foldCoord hη (by linarith [hp.2.1])]
    exact hp.1

/-- The points of a standard cable at some height above the foot. -/
theorem standardFoot_cableRay_of_ge (i : ℕ) (Z : ℝ) (b : Bool) {q : (ℝ × ℝ) × ℝ}
    (hq : 6 / 5 ≤ q.2) : standardFoot i Z b (cableRay 1 q) =
      !₂[2 * i + 1 + (if b then 1 else -1) * (1 / 2 - q.1.1), q.1.2, Z + q.2 - 3 / 4] := by
  have h1 := cableHeight_of_ge hq
  have h2 : spread (q.2 - 3 / 4) = 1 := spread_of_ge (by linarith)
  ext j
  cases b <;> fin_cases j <;> simp [standardFoot, cableRay, h1, h2] <;> ring

/-- The points above the handle lie in a box between its feet, at the heights that the coordinates
prescribe. -/
theorem flatPoint_mem (hη : 0 < η) (hp : p.1 ∈ farDomain η T) :
    |flatPoint i Z η p 0 - (2 * i + 1)| < 1 ∧
      Z + 13 / 20 < flatPoint i Z η p 2 ∧ flatPoint i Z η p 2 < Z + T - 3 / 4 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have h0 : 0 < pageHeight η p.1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have e : flatPoint i Z η p 0 - (2 * i + 1) = -(p.1.re / (2 * η * pageHeight η p.1)) := by
      simp [flatPoint]
    rw [e, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * η * pageHeight η p.1),
      div_lt_one (by positivity)]
    exact h3
  · show Z + 13 / 20 < Z + pageHeight η p.1 - 3 / 4
    linarith
  · show Z + pageHeight η p.1 - 3 / 4 < Z + T - 3 / 4
    linarith

/-- Above the handle, the chart of the page is the inclusion of points of space. -/
theorem pageChart_of_far (x₀ : R.Front) (hp : p.1 ∈ farDomain η T) :
    pageChart R i Z η x₀ p = R.point x₀ (flatPoint i Z η p) :=
  if_neg (not_le.2 hp.1)

/-- Near the handle, the chart of the page is the chart of the standard cable. -/
theorem pageChart_of_near (hη : 0 < η) (x₀ : R.Front) (hp : p.1 ∈ nearDomain η) :
    pageChart R i Z η x₀ p =
      R.cableChart x₀ (fun b q => standardFoot i Z b (cableRay 1 q)) (foldCoord η p) := by
  rw [pageChart]
  split_ifs with hH
  · rfl
  have hX : 0 < pageDistance p.1 := by linarith [hp.2.1]
  have h1 := abs_foldCoord hη hX
  have h2 : (foldCoord η p).2 * (2 * η * pageDistance p.1) = p.1.re :=
    div_mul_cancel₀ _ (by positivity)
  have h3 : 0 < pageHeight η p.1 := by linarith
  rw [Region.cableChart]
  split_ifs with h0
  · rw [abs_of_nonneg h0] at h1
    have h4 : pageHeight η p.1 * (2 * η * pageDistance p.1) / (2 * η * pageHeight η p.1) =
        pageDistance p.1 := by field_simp
    rw [standardFoot_cableRay_of_ge i Z false (by linarith), flatPoint, ← h2, h1, h4]
    simp [foldCoord, sub_eq_add_neg]
  · rw [abs_of_neg (not_le.1 h0)] at h1
    have h4 : (foldCoord η p).2 * (2 * η * pageDistance p.1) / (2 * η * pageHeight η p.1) =
        -pageDistance p.1 := by
      rw [← h1]
      have : (foldCoord η p).2 ≠ 0 := by linarith
      field_simp
    rw [standardFoot_cableRay_of_ge i Z true (q := ((foldCoord η p).1, -(foldCoord η p).2))
      (by show 6 / 5 ≤ -(foldCoord η p).2; linarith), flatPoint, ← h2, h4, h1]
    simp [foldCoord]

/-- The surface through the feet of the standard handle `i` at the height `Z` is free up to the
height `T - 3 / 4` above the handle. -/
structure IsPage (R : Region) (i : ℕ) (Z T : ℝ) : Prop where
  le : 3 / 2 ≤ T
  mem_feet : standardFoot i Z ∈ R.feet
  isFreeAbove : R.IsFreeAbove i Z (3 / 4)
  mem_carrier : ∀ p : Space, |p 0 - (2 * i + 1)| < 1 → Z + 13 / 20 < p 2 → p 2 < Z + T - 3 / 4 →
    p ∈ R.carrier
  ne : ∀ p : Space, |p 0 - (2 * i + 1)| < 1 → Z + 13 / 20 < p 2 → p 2 < Z + T - 3 / 4 →
    ∀ ψ ∈ R.feet, ∀ (c : Bool), ∀ v ∈ closedBall (0 : Space) 2, ψ c v ≠ p

namespace IsPage

variable (h : IsPage R i Z T) (hη : 0 < η) (x₀ : R.Front)

include h

/-- The legs on the feet of the handle form a cable. -/
theorem isCable : R.IsCable {x | |x.1| < 1 / 4} 1 (3 / 2)
    fun b q => standardFoot i Z b (cableRay 1 q) :=
  isCable_standardFoot (one_pow 2) (by norm_num) h.mem_feet fun b p h1 h2 h3 =>
    h.isFreeAbove b p h1 (by rwa [one_mul] at h2) (by
      rw [one_mul] at h3
      exact h3.trans_eq (by norm_num))

include hη

/-- The points above the handle lie outside all feet. -/
theorem flatPoint_mem_outside (hp : p.1 ∈ farDomain η T) : flatPoint i Z η p ∈ R.outside := by
  obtain ⟨h1, h2, h3⟩ := flatPoint_mem (i := i) (Z := Z) hη hp
  refine ⟨h.mem_carrier _ h1 h2 h3, fun hm => ?_⟩
  simp only [mem_iUnion] at hm
  obtain ⟨ψ, hψ, b, v, hv, e⟩ := hm
  exact h.ne _ h1 h2 h3 ψ hψ b v (closedBall_subset_closedBall (by norm_num) hv) e

/-- No other point is identified with a point above the handle. -/
theorem rel_flatPoint_iff (hp : p.1 ∈ farDomain η T) {q : Space} :
    R.Rel q (flatPoint i Z η p) ↔ q = flatPoint i Z η p := by
  obtain ⟨h1, h2, h3⟩ := flatPoint_mem (i := i) (Z := Z) hη hp
  refine ⟨?_, Or.inl⟩
  rintro (e | ⟨ψ, hψ, b, v, hv, -, e⟩)
  · exact e
  · exact (h.ne _ h1 h2 h3 ψ hψ _ _ (mem_closedBall_of_mem_shell (invert_mem_shell hv)) e.symm).elim

/-- The chart of the page is a local diffeomorphism near the handle and above it. -/
theorem isLocalDiffeomorphAt_pageChart (hp : p.1 ∈ nearDomain η ∪ farDomain η T) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (pageChart R i Z η x₀) p := by
  obtain hp | hp := hp
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡 3) _
      (isLocalDiffeomorphAt_foldCoord hη (by linarith [hp.2.1]))
      (h.isCable.isLocalDiffeomorphAt_cableChart x₀ (foldCoord_mem hη hp))) ?_
    filter_upwards [((isOpen_nearDomain η).preimage continuous_fst).mem_nhds hp] with y hy
    exact (pageChart_of_near hη x₀ hy).symm
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡 3) _
      (isLocalDiffeomorphAt_flatPoint hη (by linarith [hp.1]))
      (Region.isLocalDiffeomorphAt_point (x₀ := x₀) (h.flatPoint_mem_outside hη hp))) ?_
    filter_upwards [((isOpen_farDomain η T).preimage continuous_fst).mem_nhds hp] with y hy
    exact (pageChart_of_far x₀ hy).symm

/-- The points near the handle that are also points above it. -/
theorem mem_farDomain_of_eq {p' : ℂ × ℝ} (hp : p.1 ∈ nearDomain η) (hp' : p'.1 ∈ farDomain η T)
    (e : pageChart R i Z η x₀ p = pageChart R i Z η x₀ p') : p.1 ∈ farDomain η T := by
  have hX : 0 < pageDistance p.1 := by linarith [hp.2.1]
  suffices hH : 7 / 5 < pageHeight η p.1 by
    have h0 : 0 < 2 * η * pageHeight η p.1 := by positivity
    refine ⟨hH, hp.1.trans_le h.le, ?_⟩
    rw [abs_re hη]
    nlinarith [hp.2.2]
  obtain ⟨b, hb⟩ := h.isCable.exists_eq_cableTurn (foldCoord_mem hη hp)
  have h1 := h.isCable.cableChart_cableTurn x₀ b hb
  rw [Region.cableTurn_cableTurn, ← pageChart_of_near hη x₀ hp, e, pageChart_of_far x₀ hp',
    eq_comm, Region.point_eq_point_iff (h.isCable.mem_outside b _ hb)
      (h.flatPoint_mem_outside hη hp'), h.rel_flatPoint_iff hη hp'] at h1
  have h2 : |(Region.cableTurn b (foldCoord η p)).2| = pageHeight η p.1 := by
    rw [← abs_foldCoord hη hX]
    cases b
    · rfl
    · exact abs_neg _
  have h3 := (flatPoint_mem (i := i) (Z := Z) hη hp').2.1
  have h4 := standardFoot_cableRay_apply_two (q := Region.cableTurn b (foldCoord η p))
    (one_pow 2) i Z b
  rw [← h1] at h3
  have h5 : 13 / 20 < cableHeight (Region.cableTurn b (foldCoord η p)) := by linarith
  have h6 := (lt_cableHeight_iff (x := (Region.cableTurn b (foldCoord η p)).1)
    (t := (Region.cableTurn b (foldCoord η p)).2) (by norm_num)).1 h5
  rw [← h2]
  linarith [le_abs_self (Region.cableTurn b (foldCoord η p)).2]

/-- The chart of the page is injective near the handle and above it. -/
theorem injOn_pageChart :
    InjOn (pageChart R i Z η x₀) ((nearDomain η ∪ farDomain η T) ×ˢ univ) := by
  -- the coordinates near the handle and above it determine the point
  have h1 : ∀ p p' : ℂ × ℝ, p.1 ∈ nearDomain η → p'.1 ∈ nearDomain η →
      pageChart R i Z η x₀ p = pageChart R i Z η x₀ p' → p = p' := fun p p' hp hp' e => by
    rw [pageChart_of_near hη x₀ hp, pageChart_of_near hη x₀ hp'] at e
    have h2 := h.isCable.injOn_cableChart x₀ (foldCoord_mem hη hp) (foldCoord_mem hη hp') e
    have h3 : pageDistance p.1 = pageDistance p'.1 := by
      have := congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.1) h2
      simpa [foldCoord] using this
    have h4 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.2) h2
    refine Prod.ext ?_ (congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.2) h2)
    rw [← page_pageDistance hη (z := p.1) (by linarith [hp.2.1]),
      ← page_pageDistance hη (z := p'.1) (by linarith [hp'.2.1])]
    simp only [foldCoord] at h4
    rw [h4, h3]
  have h2 : ∀ p p' : ℂ × ℝ, p.1 ∈ farDomain η T → p'.1 ∈ farDomain η T →
      pageChart R i Z η x₀ p = pageChart R i Z η x₀ p' → p = p' := fun p p' hp hp' e => by
    rw [pageChart_of_far x₀ hp, pageChart_of_far x₀ hp',
      Region.point_eq_point_iff (h.flatPoint_mem_outside hη hp) (h.flatPoint_mem_outside hη hp'),
      h.rel_flatPoint_iff hη hp'] at e
    have h3 := congrArg (fun q : Space => q 0) e
    have h4 := congrArg (fun q : Space => q 2) e
    simp [flatPoint] at h3 h4
    refine Prod.ext ?_ (congrArg (fun q : Space => q 1) e)
    rw [← page_pageHeight hη (z := p.1) (by linarith [hp.1]),
      ← page_pageHeight hη (z := p'.1) (by linarith [hp'.1]), h3, h4]
  rintro p ⟨hp | hp, -⟩ p' ⟨hp' | hp', -⟩ e
  · exact h1 p p' hp hp' e
  · exact h2 p p' (h.mem_farDomain_of_eq hη x₀ hp hp' e) hp' e
  · exact h2 p p' hp (h.mem_farDomain_of_eq hη x₀ hp' hp e.symm) e
  · exact h2 p p' hp hp' e

end IsPage

end FurtherNotions.KirbyErase

end
