/-
The picture of a framed link in an upright box.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.Shown
import Canon.Lemmas.FurtherNotions.KirbySlide.BoxedPicture
import Canon.Lemmas.FurtherNotions.KirbySlide.UprightBox

/-!
# The picture in an upright box

An upright box in space is drawn as an upright box in the cube of the pictures.  The picture of a
framed link shows there the curves along which its cores run in the box.

## Main definitions

* `FurtherNotions.KirbySlide.slidePoint`: the points of the box of a handle slide.
* `FurtherNotions.KirbySlide.RunsAt`: a core runs along a curve of the box.

## Main results

* `FurtherNotions.KirbySlide.showsCurves_picture`: the picture of a framed link in the box.
-/

open Set Function Filter Metric Topology Skein CategoryTheory
open RibbonGraphB hiding strands
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

open RelativeHandlebody RelativeHandlebody.OneHandlebody

/-- The picture plane in the box of a handle slide, in the coordinates of the unit cube. -/
def slidePlane (q : ℝ × ℝ × ℝ) : ℂ :=
  ⟨q.2.1 - 1 / 2, 11 / 20 * (q.2.2 - 1 / 2)⟩

/-- The points of the upright box of a handle slide, in the coordinates of the unit cube. -/
def slidePoint (p₀ : Space) (δ : ℝ) (q : ℝ × ℝ × ℝ) : Space :=
  p₀ + δ • boxVector (slidePlane q, q.1 - 1 / 2)

variable {p₀ : Space} {δ h : ℝ}

/-- The parametrisation of the box of a handle slide is smooth. -/
theorem contDiff_slidePoint (p₀ : Space) (δ : ℝ) : ContDiff ℝ ∞ (slidePoint p₀ δ) := by
  refine contDiff_const.add (ContDiff.const_smul δ (contDiff_euclidean.2 fun i => ?_))
  fin_cases i <;> simp [boxVector_apply, slidePlane] <;> fun_prop

/-- The parametrisation of the box is affine. -/
theorem slidePoint_add (p₀ : Space) (δ : ℝ) (q u : ℝ × ℝ × ℝ) : slidePoint p₀ δ (q + u) =
    slidePoint p₀ δ q + δ • boxVector (⟨u.2.1, 11 / 20 * u.2.2⟩, u.1) := by
  rw [slidePoint, slidePoint, add_assoc, ← smul_add, ← map_add]
  congr 3
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [slidePlane] <;> ring

/-- The derivative of the parametrisation of the box. -/
theorem fderiv_slidePoint (p₀ : Space) (δ : ℝ) (q u : ℝ × ℝ × ℝ) :
    fderiv ℝ (slidePoint p₀ δ) q u = δ • boxVector (⟨u.2.1, 11 / 20 * u.2.2⟩, u.1) := by
  have h1 : HasDerivAt (fun x : ℝ => slidePoint p₀ δ (q + x • u))
      (fderiv ℝ (slidePoint p₀ δ) (q + (0 : ℝ) • u) u) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => q + x • u) 0
      ((contDiff_slidePoint p₀ δ).differentiable (by simp) _).hasFDerivAt ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q
  have e : (fun x : ℝ => slidePoint p₀ δ (q + x • u)) = fun x : ℝ => slidePoint p₀ δ q +
      x • (δ • boxVector (⟨u.2.1, 11 / 20 * u.2.2⟩, u.1)) := by
    funext x
    rw [slidePoint_add, smul_comm x, ← map_smul boxVector x]
    congr 3
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    ring
  rw [zero_smul, add_zero, e] at h1
  refine h1.unique ?_
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (δ • boxVector (⟨u.2.1, 11 / 20 * u.2.2⟩, u.1))).const_add (slidePoint p₀ δ q)

/-- The parametrisation of a box of positive size is injective. -/
theorem slidePoint_injective (hδ : 0 < δ) : Injective (slidePoint p₀ δ) := by
  intro q q' e
  have h1 := boxVector.injective (smul_right_injective Space hδ.ne' (add_left_cancel e))
  have h2 : q.1 - 1 / 2 = q'.1 - 1 / 2 := congrArg Prod.snd h1
  have h3 : q.2.1 - 1 / 2 = q'.2.1 - 1 / 2 := congrArg (fun z : ℂ × ℝ => z.1.re) h1
  have h4 : 11 / 20 * (q.2.2 - 1 / 2) = 11 / 20 * (q'.2.2 - 1 / 2) :=
    congrArg (fun z : ℂ × ℝ => z.1.im) h1
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

/-- The derivative of the drawn box by the chain rule. -/
theorem fderiv_toCube_comp_slidePoint (h : ℝ) (q u : ℝ × ℝ × ℝ) :
    fderiv ℝ (toCube h ∘ slidePoint p₀ δ) q u =
      fderiv ℝ (toCube h) (slidePoint p₀ δ q) (fderiv ℝ (slidePoint p₀ δ) q u) := by
  rw [fderiv_comp q ((contDiff_toCube h).differentiable (by simp) _)
    ((contDiff_slidePoint p₀ δ).differentiable (by simp) q)]
  rfl

/-- The upright box in space is drawn as an upright box in the picture. -/
theorem isUprightBox_slidePoint (hδ : 0 < δ) (hh : 0 < h)
    (hs : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, toCube h (slidePoint p₀ δ q) ∈ openCube) :
    IsUprightBox (toCube h ∘ slidePoint p₀ δ) := by
  have hd : ∀ q u, fderiv ℝ (toCube h ∘ slidePoint p₀ δ) q u = _ := fun q u => by
    rw [fderiv_toCube_comp_slidePoint, fderiv_slidePoint, fderiv_toCube]
  refine ⟨(contDiff_toCube h).comp (contDiff_slidePoint p₀ δ), ?_, hs, fun q _ => ?_, fun q _ => ?_⟩
  · exact ((LeftInverse.injective (fromCube_toCube hh)).comp (slidePoint_injective hδ)).injOn
  · rw [hd, hd, hd]
    simp [det3, boxVector_apply]
    positivity
  · rw [hd]
    simp [boxVector_apply]
    positivity

section

variable {s t n : ℕ} (V : OneHandlebody s t) (g : Fin n → ℝ × ℝ → V.region.Front)

variable (p₀ δ) in
/-- At the parameter `y` the core `i` of the family of bands `g` runs along the curve `γ` of the
box, past the point with parameter `r`, in the direction `σ`. -/
def RunsAt (i : Fin n) (y : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (σ r : ℝ) : Prop :=
  ∃ m, 0 < m * σ ∧ ∀ᶠ z in 𝓝 (y, (0 : ℝ)),
    slidePoint p₀ δ (γ (r + m * (z.1 - y)) + (z.2, 0, 0)) ∈ V.region.trace {g i z}

variable {V g} {γ : ℝ → ℝ × ℝ × ℝ} {i : Fin n} {y σ r : ℝ}

/-- Where a core runs along a curve of the box, the point of this curve lies on the core. -/
theorem RunsAt.mem_trace (h : RunsAt p₀ δ V g i y γ σ r) :
    slidePoint p₀ δ (γ r) ∈ V.region.trace {g i (y, 0)} := by
  obtain ⟨m, -, h⟩ := h
  simpa [Prod.mk_zero_zero] using h.self_of_nhds

/-- The frames of a core that runs along a curve of the box. -/
theorem RunsAt.isFrame (h : RunsAt p₀ δ V g i y γ σ r) (hγ : ContDiff ℝ ∞ γ) :
    ∃ m, 0 < m * σ ∧ V.region.IsFrame id g (slidePoint p₀ δ (γ r))
        (m • fderiv ℝ (slidePoint p₀ δ) (γ r) (deriv γ r))
        (fderiv ℝ (slidePoint p₀ δ) (γ r) (1, 0, 0)) ∧
      (IsBandGerm (𝓡 3) g → ∀ τ ν, V.region.IsFrame id g (slidePoint p₀ δ (γ r)) τ ν →
        τ = m • fderiv ℝ (slidePoint p₀ δ) (γ r) (deriv γ r) ∧
          ν = fderiv ℝ (slidePoint p₀ δ) (γ r) (1, 0, 0)) := by
  obtain ⟨m, hm, h⟩ := h
  let k : ℝ × ℝ → Space := fun z => slidePoint p₀ δ (γ (r + m * (z.1 - y)) + (z.2, 0, 0))
  have hk : ContDiff ℝ ∞ k := (contDiff_slidePoint p₀ δ).comp ((hγ.comp (by fun_prop)).add
    (by fun_prop))
  have hk0 : k (y, 0) = slidePoint p₀ δ (γ r) := by
    show slidePoint p₀ δ (γ (r + m * (y - y)) + (0, 0, 0)) = _
    rw [sub_self, mul_zero, add_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero]
  have hB : ∀ u, HasDerivAt (fun x : ℝ => k ((y, 0) + x • u)) (fderiv ℝ k (y, 0) u) 0 := fun u => by
    refine HasFDerivAt.comp_hasDerivAt (l := k) (f := fun x : ℝ => (y, 0) + x • u) (0 : ℝ) ?_ ?_
    · rw [zero_smul, add_zero]
      exact (hk.differentiable (by simp) _).hasFDerivAt
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (y, (0 : ℝ))
  have hb : HasFDerivAt (slidePoint p₀ δ) (fderiv ℝ (slidePoint p₀ δ) (γ r)) (γ r) :=
    ((contDiff_slidePoint p₀ δ).differentiable (by simp) _).hasFDerivAt
  have hk1 : fderiv ℝ k (y, 0) (1, 0) = m • fderiv ℝ (slidePoint p₀ δ) (γ r) (deriv γ r) := by
    refine (hB (1, 0)).unique ?_
    have h1 : HasDerivAt (fun x : ℝ => γ (r + m * x)) (m • deriv γ r) 0 := by
      have h2 : HasDerivAt (fun x : ℝ => r + m * x) m 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul m).const_add r
      refine HasDerivAt.scomp (g₁ := γ) (h := fun x : ℝ => r + m * x) 0 ?_ h2
      rw [mul_zero, add_zero]
      exact (hγ.differentiable (by simp) r).hasDerivAt
    rw [← map_smul]
    refine (HasFDerivAt.comp_hasDerivAt (l := slidePoint p₀ δ) (f := fun x : ℝ => γ (r + m * x))
      (0 : ℝ) ?_ h1).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · rwa [mul_zero, add_zero]
    · simp [k, Prod.mk_zero_zero]
  have hk2 : fderiv ℝ k (y, 0) (0, 1) = fderiv ℝ (slidePoint p₀ δ) (γ r) (1, 0, 0) := by
    refine (hB (0, 1)).unique ?_
    refine (HasFDerivAt.comp_hasDerivAt (l := slidePoint p₀ δ)
      (f := fun x : ℝ => γ r + x • ((1, 0, 0) : ℝ × ℝ × ℝ)) (0 : ℝ) ?_
      ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · rwa [zero_smul, add_zero]
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0, 0) : ℝ × ℝ × ℝ)).const_add (γ r)
    · simp [k]
  refine ⟨m, hm, ⟨i, y, k, hk.contDiffAt, h, hk0, hk1, hk2⟩, fun hg τ ν hf => ?_⟩
  rw [← hk1, ← hk2]
  exact hf.eq_fderiv hg h hk.continuous.continuousAt hk0

/-- The curves in the box are smooth, and their directions are signs. -/
theorem contDiff_of_mem_boxCurves {slid : Bool} {x : (ℝ → ℝ × ℝ × ℝ) × ℝ}
    (hx : x ∈ boxCurves slid) : ContDiff ℝ ∞ x.1 ∧ x.2 * x.2 = 1 := by
  have h : ∀ top, ContDiff ℝ ∞ (squeeze top ∘ turnArc (1 / 4) (1 / 2) top) := fun top => by
    have h1 := (isTurnCurve_turnArc top (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)).contDiff
    exact h1.fst.prodMk (h1.snd.fst.prodMk ((contDiff_const.add h1.snd.snd).div_const 2))
  cases slid
  · rcases hx with rfl | rfl
    all_goals exact ⟨by fun_prop, by norm_num⟩
  · rcases hx with rfl | rfl | rfl
    · exact ⟨h false, by norm_num⟩
    · exact ⟨h true, by norm_num⟩
    · exact ⟨by fun_prop, by norm_num⟩

/-- The curves in the box stay in the unit cube. -/
theorem mem_Icc_of_mem_boxCurves {slid : Bool} {x : (ℝ → ℝ × ℝ × ℝ) × ℝ}
    (hx : x ∈ boxCurves slid) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    x.1 r ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have h : ∀ top, squeeze top (turnArc (1 / 4) (1 / 2) top r) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    intro top
    have h1 := smoothStep_nonneg (1 / 3) (2 / 3) r
    have h2 := smoothStep_le_one (1 / 3) (2 / 3) r
    have h3 := arcHeight_le_half r
    have h4 := arcHeight_nonneg hr
    cases top <;> simp only [squeeze, turnArc, level, outward] <;>
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have h' : ∀ c ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), c, r) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun c hc =>
    ⟨⟨by norm_num, hc.1, hr.1⟩, by norm_num, hc.2, hr.2⟩
  cases slid
  · rcases hx with rfl | rfl <;> exact h' _ (by norm_num)
  · rcases hx with rfl | rfl | rfl
    exacts [h false, h true, h' _ (by norm_num)]

variable {ρ : AttachingMap → Bool → ℝ} {C : Type*} [Category* C]

/-- **The picture in the box.**  If the cores run in the box exactly along the curves of a handle
slide, the picture shows these curves there. -/
theorem showsCurves_picture (hg : IsBandGerm (𝓡 3) g) (hρ : V.IsCut ρ)
    (hs : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, slidePoint p₀ δ q ∈ V.cut ρ)
    {slid : Bool} (h₁ : ∀ x ∈ boxCurves slid, ∀ r ∈ Icc (0 : ℝ) 1, ∃ i y,
      RunsAt p₀ δ V g i y x.1 x.2 r)
    (h₂ : ∀ i y, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, slidePoint p₀ δ q ∈ V.region.trace {g i (y, 0)} →
      ∃ x ∈ boxCurves slid, ∃ r ∈ Icc (0 : ℝ) 1, x.1 r = q ∧ RunsAt p₀ δ V g i y x.1 x.2 r)
    (X : C) (u : AttachingMap → Bool → Arrow C) :
    ShowsCurves (toCube V.height ∘ slidePoint p₀ δ) slid X (V.picture ρ g X u) := by
  have hf : ∀ φ ∈ V.region.feet, ∀ e, ∀ v, ‖v‖ ≤ ρ φ e → φ e v ∉ slidePoint p₀ δ '' Icc 0 1 := by
    rintro φ hφ e v hv ⟨q, hq, h⟩
    exact hv.not_gt ((mem_cut.1 (hs q hq)).2 φ hφ e v h.symm)
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩, q, hq, e⟩
    obtain rfl := V.injective_toCube e
    have hp := (hp.isFrame hρ (V.mem_region_carrier.1 (mem_cut.1 (hs q hq)).1)).1
    obtain ⟨i, y, κ, -, hκ, hκ', -⟩ := id hp
    have hκ := hκ.self_of_nhds
    rw [hκ'] at hκ
    obtain ⟨x, hx, r, hr, rfl, hrun⟩ := h₂ i y q hq hκ
    obtain ⟨hγ, hσ⟩ := contDiff_of_mem_boxCurves hx
    obtain ⟨m, hm, -, h3⟩ := hrun.isFrame hγ
    obtain ⟨rfl, rfl⟩ := h3 hg _ _ hp
    refine ⟨_, mem_boxFigure.2 ⟨x, hx, r, hr, a * (m * x.2), mul_pos ha hm, b, hb, k * m, rfl⟩, ?_⟩
    simp only [map_add, map_smul, fderiv_toCube_comp_slidePoint, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (a * (m * x.2) * x.2) • _ = (a * m) • _
    rw [mul_assoc a, mul_assoc m, hσ, mul_one]
  · rintro _ ⟨_, hz, rfl⟩
    obtain ⟨x, hx, r, hr, a, ha, b, hb, k, rfl⟩ := mem_boxFigure.1 hz
    obtain ⟨hγ, hσ⟩ := contDiff_of_mem_boxCurves hx
    obtain ⟨i, y, hrun⟩ := h₁ x hx r hr
    obtain ⟨m, hm, h3, -⟩ := hrun.isFrame hγ
    have hm0 : m ≠ 0 := fun h => by simp [h] at hm
    have hxr := mem_Icc_of_mem_boxCurves hx hr
    refine ⟨⟨_, _, _, .outside h3 ?_, a * x.2 / m, ?_, b, hb, k / m, ?_⟩, _, hxr, rfl⟩
    · rintro φ hφ e ⟨v, hv, h⟩
      exact hf φ hφ e v (mem_ball_zero_iff.1 hv).le ⟨_, hxr, h.symm⟩
    · have h4 : a * x.2 / m = a * (m * x.2) / (m * m) := by field_simp
      rw [h4]
      have := mul_self_pos.2 hm0
      positivity
    · simp only [map_add, map_smul, fderiv_toCube_comp_slidePoint, smul_smul]
      rw [div_mul_cancel₀ _ hm0, div_mul_cancel₀ _ hm0]
      rfl
  · rintro _ ⟨φ, hφ, e, rfl⟩
    rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨q, hq, e'⟩
    exact hf φ hφ e _ (norm_couponSquare_le (by linarith [(hρ.mem φ hφ e).1]) e z.2)
      ⟨q, hq, V.injective_toCube e'⟩

end

end FurtherNotions.KirbySlide

end
