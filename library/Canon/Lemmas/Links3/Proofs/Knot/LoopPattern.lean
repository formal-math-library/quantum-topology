import Canon.Knot.Satellite
import Canon.Lemmas.Checks.Knot.Proofs.KnottedGenus
import Canon.Lemmas.Checks.Proofs.SatellitePatterns
import Canon.Lemmas.Knot.ClaspPattern
import Canon.Lemmas.Knot.SolidTorusPattern
import Canon.Lemmas.Knot.SolidTorusSpread
import Canon.Lemmas.Knot.TubeClosedCircle
import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern

/-!
# Loop patterns and patterns in the solid torus

A loop pattern (`Canon.IsLoopPattern`) is a smooth closed curve in `ℝ × ℂ`, the cover of the open
solid torus, that becomes a knot in the solid torus. It goes no times around the solid torus.

* As a curve, a loop pattern in the open unit solid torus is the same as a pattern of the official
  satellite links `Knot.IsSatelliteLink` that is closed in `ℝ × ℂ`.
* As a subset of the solid torus, it is a pattern in the sense of `Knot.IsPattern` exactly when it
  lies in no ball: it always has a tube and is never isotopic to the core.

So the two notions differ: a meridian circle comes from a loop pattern and is no pattern, while the
clasp knot comes from a loop pattern and is a pattern.

## Main results

* `Published3.Links.LoopPattern.isLoopPattern_iff`
* `Published3.Links.LoopPattern.isPattern_imageOf_iff`
* `Published3.Links.LoopPattern.exists_isLoopPattern_not_isPattern`
* `Published3.Links.LoopPattern.isPattern_claspLoop`
-/

noncomputable section

open Function Set
open scoped Manifold ContDiff Real
open Metric (sphere closedBall)
open Real (pi two_pi_pos)

namespace Published3.Links.LoopPattern

variable {P : ℝ → ℝ × ℂ}

/-- The curve with angles instead of turns: period `2π` in the parameter and around the torus. -/
def turned (P : ℝ → ℝ × ℂ) (s : ℝ) : ℝ × ℂ :=
  (2 * π * (P ((2 * π)⁻¹ * s)).1, (P ((2 * π)⁻¹ * s)).2)

/-- The subset of the solid torus `S¹ × D²` covered by a curve of `ℝ × ℂ`. -/
def imageOf (P : ℝ → ℝ × ℂ) : Set (Circle × closedBall (0 : ℂ) 1) :=
  {p | ∃ t, p.1 = Circle.exp (2 * π * (P t).1) ∧ (p.2 : ℂ) = (P t).2}

/-- The values of the curve with angles. -/
theorem turned_two_pi_mul (P : ℝ → ℝ × ℂ) (t : ℝ) :
    turned P (2 * π * t) = (2 * π * (P t).1, (P t).2) := by
  simp only [turned, inv_mul_cancel_left₀ two_pi_pos.ne']

/-- The curve with angles is smooth. -/
theorem contDiff_turned (h : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (turned P) := by
  have h' := h.comp (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun s : ℝ => (2 * π)⁻¹ * s)
  exact (contDiff_const.mul h'.fst).prodMk h'.snd

/-- The velocity of the curve with angles. -/
theorem deriv_turned (h : ContDiff ℝ ∞ P) (t : ℝ) :
    deriv (turned P) (2 * π * t) = ((deriv P t).1, (2 * π)⁻¹ • (deriv P t).2) := by
  have hpi : (2 * π) ≠ 0 := two_pi_pos.ne'
  have h1 : HasDerivAt P (deriv P t) ((2 * π)⁻¹ * (2 * π * t)) := by
    rw [inv_mul_cancel_left₀ hpi]
    exact (h.differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => P ((2 * π)⁻¹ * s)) ((2 * π)⁻¹ • deriv P t) (2 * π * t) :=
    HasDerivAt.scomp (h := fun s : ℝ => (2 * π)⁻¹ * s) _ h1
      (by simpa using (hasDerivAt_id _).const_mul (2 * π)⁻¹)
  have h3 := ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt _ h2).const_mul (2 * π)
  have h4 := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt _ h2
  exact (h3.prodMk h4).deriv.trans (Prod.ext (mul_inv_cancel_left₀ hpi _) rfl)

/-- **Curves.** A curve in the open unit solid torus is a loop pattern exactly when it is smooth and
closed in `ℝ × ℂ` and decorates some framed link, here the component `j` of `(L, f)`. -/
theorem isLoopPattern_iff {l : ℕ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {f : Fin l → ℤ} {j : Fin l}
    (hn : ∀ t, ‖(P t).2‖ < 1) :
    Canon.IsLoopPattern P ↔ ContDiff ℝ ∞ P ∧ Periodic P 1 ∧
      ∃ S, Knot.IsSatelliteLink o L f (fun _ : Fin 1 => j) (fun _ => turned P) S := by
  have hpi : (2 * π) ≠ 0 := two_pi_pos.ne'
  have hall : ∀ s : ℝ, ∃ t, s = 2 * π * t := fun s => ⟨_, (mul_inv_cancel_left₀ hpi s).symm⟩
  have key : ∀ hP : ContDiff ℝ ∞ P, _ := fun hP =>
    Checks.exists_isSatelliteLink_iff (o := o) (L := L) (f := f) (c := fun _ : Fin 1 => j)
      (P := fun _ => turned P) (fun _ => contDiff_turned hP) fun _ s => hn _
  constructor
  · intro h
    refine ⟨h.contDiff, h.periodic, (key h.contDiff).2 ⟨fun _ => ⟨0, fun s => ?_⟩, fun _ s e => ?_,
      fun _ _ s s' _ h₂ ⟨k, h₁⟩ => ⟨Subsingleton.elim _ _, ?_⟩⟩⟩
    · obtain ⟨t, rfl⟩ := hall s
      rw [show 2 * π * t + 2 * π = 2 * π * (t + 1) by ring, turned_two_pi_mul, h.periodic,
        turned_two_pi_mul]
      simp
    · obtain ⟨t, rfl⟩ := hall s
      rw [deriv_turned h.contDiff, Prod.mk_eq_zero] at e
      exact h.deriv_ne_zero _ (Prod.ext e.1 ((smul_eq_zero.1 e.2).resolve_left (inv_ne_zero hpi)))
    · obtain ⟨t, rfl⟩ := hall s
      obtain ⟨t', rfl⟩ := hall s'
      rw [turned_two_pi_mul, turned_two_pi_mul] at h₁ h₂
      obtain ⟨m, hm⟩ := h.injective t' t k (Prod.ext (mul_left_cancel₀ hpi (by
        simp only [Prod.fst_add] at h₁ ⊢
        linarith)) (by simpa using h₂))
      exact ⟨m, by rw [hm]; ring⟩
  · rintro ⟨hP, hper, hS⟩
    obtain ⟨-, hd, hi⟩ := (key hP).1 hS
    refine ⟨hP, hper, fun t t' k e => ?_, fun t e => hd 0 (2 * π * t) ?_⟩
    · obtain ⟨-, m, hm⟩ := hi 0 0 (2 * π * t') (2 * π * t) rfl
        (by simp [turned_two_pi_mul, e])
        ⟨k, by simp only [turned_two_pi_mul, e, Prod.fst_add]; ring⟩
      exact ⟨m, by linarith [mul_left_cancel₀ hpi (show 2 * π * (t' - t) = 2 * π * m by linarith)]⟩
    · rw [deriv_turned hP, e]
      simp

/-- The curve of a loop pattern on the circle, in the solid torus. -/
private theorem exists_curve (h : Canon.IsLoopPattern P) (hn : ∀ t, ‖(P t).2‖ < 1) :
    ∃ (γ : Circle → Circle × closedBall (0 : ℂ) 1) (θ : Circle → ℝ), Continuous γ ∧
      Injective γ ∧ Continuous θ ∧ (∀ z, (γ z).1 = Circle.exp (θ z)) ∧ range γ = imageOf P := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have hc : Continuous (h.periodic.lift : AddCircle (1 : ℝ) → ℝ × ℂ) :=
    continuous_coinduced_dom.2 h.contDiff.continuous
  have hb : ∀ x : AddCircle (1 : ℝ), (h.periodic.lift x).2 ∈ closedBall (0 : ℂ) 1 := fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H t => exact mem_closedBall_zero_iff.2 (hn t).le
  let g : AddCircle (1 : ℝ) → Circle × closedBall (0 : ℂ) 1 := fun x =>
    (Circle.exp (2 * π * (h.periodic.lift x).1), ⟨(h.periodic.lift x).2, hb x⟩)
  have hg : Continuous g := by fun_prop
  have hi : Injective g := fun x y hxy => by
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      induction y using QuotientAddGroup.induction_on with
      | H t' =>
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
        obtain ⟨m, hm⟩ := h.injective t' t k (Prod.ext
          (mul_left_cancel₀ two_pi_pos.ne' (by
            simp only [Periodic.lift_coe, Prod.fst_add] at hk ⊢
            linarith))
          (by simpa [g] using congrArg Subtype.val h2))
        have h0 : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := (AddCircle.coe_eq_zero_iff _).2 ⟨m, by simp⟩
        show (t : AddCircle (1 : ℝ)) = t'
        rw [hm, AddCircle.coe_add, h0, add_zero]
  refine ⟨g ∘ e.symm, fun z => 2 * π * (h.periodic.lift (e.symm z)).1, hg.comp e.symm.continuous,
    hi.comp e.symm.injective, by fun_prop, fun z => rfl, ?_⟩
  rw [e.symm.surjective.range_comp]
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | H t => exact ⟨t, rfl, rfl⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨t, Prod.ext h1.symm (Subtype.ext h2.symm)⟩

/-- The knot of a loop pattern in the solid torus has a tube there. -/
theorem exists_isTube_imageOf (h : Canon.IsLoopPattern P) (hn : ∀ t, ‖(P t).2‖ < 1) :
    ∃ ν, Knot.IsTube (imageOf P) ν := by
  obtain ⟨-, -, S, -, -, T, -, -, D, hD, -⟩ :=
    (isLoopPattern_iff (o := Manifold.sphereOrientation 3) (L := Knot.unknot.toSphere) (f := 0)
      (j := 0) hn).1 h
  have he : Topology.IsEmbedding (T.closedCircleTube 0) :=
    (T.isClosedEmbedding_solidTorusMap 0).isEmbedding.comp (Homeomorph.prodComm _ _).isEmbedding
  have key : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1), (w : ℂ) = (P t).2 →
      T.closedCircleTube 0 (Circle.exp (2 * π * (P t).1), w) = D 0 (2 * π * t) := fun t w hw => by
    rw [T.closedCircleTube_exp, show D 0 _ = T 0 (turned P _) from hD 0 _, turned_two_pi_mul, hw]
  refine Knot.Pattern.exists_isTube_of_exists_isTube_image he (fun p ⟨t, _, ht⟩ => ht ▸ hn t) ?_
  suffices e : T.closedCircleTube 0 '' imageOf P = D.carrier from
    e ▸ Checks.KnottedGenus.isTame_carrier D
  ext x
  rw [Knot.Link.carrier, mem_iUnion]
  constructor
  · rintro ⟨p, ⟨t, h1, h2⟩, rfl⟩
    exact ⟨0, 2 * π * t, (key t p.2 h2).symm.trans (congrArg _ (Prod.ext h1.symm rfl))⟩
  · rintro ⟨i, s, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * π * t := ⟨_, (mul_inv_cancel_left₀ two_pi_pos.ne' s).symm⟩
    exact ⟨(_, ⟨(P t).2, mem_closedBall_zero_iff.2 (hn t).le⟩), ⟨t, rfl, rfl⟩, key t _ rfl⟩

/-- **Subsets of the solid torus.** The knot of a loop pattern in the solid torus is a pattern in
the sense of `Knot.IsPattern` exactly when it lies in no ball. -/
theorem isPattern_imageOf_iff (h : Canon.IsLoopPattern P) (hn : ∀ t, ‖(P t).2‖ < 1) :
    Knot.IsPattern (imageOf P) ↔ ¬ Knot.LiesInBall (imageOf P) := by
  obtain ⟨γ, θ, hγ, hi, hθ, he, hr⟩ := exists_curve h hn
  exact ⟨fun hP => hP.2.1, fun hb => ⟨exists_isTube_imageOf h hn, hb,
    hr ▸ Knot.Pattern.not_ambientIsotopic_core_of_fst_eq_exp hγ hi hθ he⟩⟩

/-! ### Examples -/

/-- A circle round the solid torus, in one of its discs. -/
def meridianLoop (t : ℝ) : ℝ × ℂ := (0, Complex.exp (2 * π * t * Complex.I) / 2)

/-- A thin loop along three quarters of the solid torus whose two ends hook into each other. -/
def claspLoop (t : ℝ) : ℝ × ℂ :=
  (3 / 4 * Real.cos (2 * π * t), (Real.sin (2 * π * t) / 2 : ℝ) *
    Complex.exp ((3 * π / 8 * Real.cos (2 * π * t) : ℝ) * Complex.I))

/-- The distance of the meridian loop from the axis. -/
theorem norm_meridianLoop (t : ℝ) : ‖(meridianLoop t).2‖ = 1 / 2 := by
  have h := Complex.norm_exp_ofReal_mul_I (2 * π * t)
  push_cast at h
  rw [meridianLoop, norm_div, h]
  norm_num

/-- The meridian loop is a loop pattern. -/
theorem isLoopPattern_meridianLoop : Canon.IsLoopPattern meridianLoop := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (2 * π * t * Complex.I) / 2)
      (Complex.exp (2 * π * t * Complex.I) * (2 * π * Complex.I) / 2) t := fun t => by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π : ℂ)).mul_const Complex.I
    simpa using (h.cexp.div_const 2)
  refine ⟨?_, fun t => ?_, fun t t' k h => ?_, fun t h => ?_⟩
  · exact contDiff_const.prodMk ((Complex.contDiff_exp.comp ((contDiff_const.mul
      Complex.ofRealCLM.contDiff).mul contDiff_const)).div_const 2)
  · refine Prod.ext rfl ?_
    simp only [meridianLoop]
    rw [show 2 * (π : ℂ) * ((t + 1 : ℝ) : ℂ) * Complex.I =
      2 * π * t * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  · have h2 := congrArg Prod.snd h
    simp only [meridianLoop, Prod.snd_add, add_zero] at h2
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_right_cancel₀ (inv_ne_zero two_ne_zero) (by simpa [div_eq_mul_inv] using h2))
    refine ⟨m, ?_⟩
    have h3 := congrArg Complex.im hm
    simp at h3
    exact mul_left_cancel₀ two_pi_pos.ne' (by linarith)
  · have h2 := congrArg Prod.snd (((hasDerivAt_const t (0 : ℝ)).prodMk (hd t)).deriv.symm.trans h)
    simp [Complex.exp_ne_zero, Real.pi_ne_zero] at h2

/-- **The two notions differ.** A meridian circle comes from a loop pattern, but it lies in a ball
of the solid torus and is no pattern in the sense of `Knot.IsPattern`. -/
theorem exists_isLoopPattern_not_isPattern : ∃ P, Canon.IsLoopPattern P ∧
    (∀ t, ‖(P t).2‖ < 1) ∧ ¬ Knot.IsPattern (imageOf P) := by
  refine ⟨meridianLoop, isLoopPattern_meridianLoop, fun t => by rw [norm_meridianLoop]; norm_num,
    fun h => h.2.1 ⟨Knot.Pattern.meridianBall, Knot.Pattern.isEmbedding_meridianBall, ?_⟩⟩
  rintro p ⟨t, h1, h2⟩
  refine Knot.Pattern.meridianCircle_subset_image_meridianBall ⟨?_, ?_⟩
  · simpa [meridianLoop] using h1
  · rw [h2, norm_meridianLoop]

/-- The clasp loop runs along the clasp curve of the solid torus. -/
private theorem claspCurve_exp (t : ℝ) :
    (Knot.Pattern.claspCurve (Circle.exp (2 * π * t))).1 =
        Circle.exp (2 * π * (claspLoop t).1) ∧
      ((Knot.Pattern.claspCurve (Circle.exp (2 * π * t))).2 : ℂ) = (claspLoop t).2 := by
  have hre : (Circle.exp (2 * π * t) : ℂ).re = Real.cos (2 * π * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : (Circle.exp (2 * π * t) : ℂ).im = Real.sin (2 * π * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine ⟨?_, ?_⟩
  · rw [Knot.Pattern.claspCurve_fst, hre, claspLoop]
    congr 1
    ring
  · rw [Knot.Pattern.claspCurve_snd, hre, him, claspLoop, Circle.coe_exp]

/-- The clasp loop is a loop pattern. -/
theorem isLoopPattern_claspLoop : Canon.IsLoopPattern claspLoop := by
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.cos (2 * π * t))
      (-Real.sin (2 * π * t) * (2 * π)) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (2 * π)).cos
  have hs : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.sin (2 * π * t))
      (Real.cos (2 * π * t) * (2 * π)) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (2 * π)).sin
  refine ⟨?_, fun t => ?_, fun t t' k h => ?_, fun t h => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.cos (2 * π * t) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * π * t) := by fun_prop
    exact (contDiff_const.mul h1).prodMk ((Complex.ofRealCLM.contDiff.comp (h2.div_const 2)).mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul h1)).mul contDiff_const)))
  · simp only [claspLoop, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have e : Knot.Pattern.claspCurve (Circle.exp (2 * π * t')) =
        Knot.Pattern.claspCurve (Circle.exp (2 * π * t)) := by
      obtain ⟨h1, h2⟩ := claspCurve_exp t
      obtain ⟨h1', h2'⟩ := claspCurve_exp t'
      refine Prod.ext ?_ (Subtype.ext ?_)
      · rw [h1, h1', h]
        exact Circle.exp_eq_exp.2 ⟨k, by simp only [Prod.fst_add]; ring⟩
      · rw [h2, h2', h]
        exact add_zero _
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Knot.Pattern.injective_claspCurve e)
    exact ⟨m, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩
  · have h1 := (hc t).const_mul (3 / 4)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((3 * π / 8 * Real.cos (2 * π * t) : ℝ) *
        Complex.I)) _ t := (((hc t).const_mul (3 * π / 8)).ofReal_comp.mul_const Complex.I).cexp
    have h2 := (((hs t).div_const 2).ofReal_comp).mul hexp
    have h3 := (h1.prodMk h2).deriv.symm.trans h
    have hsin : Real.sin (2 * π * t) = 0 := by
      simpa [Real.pi_ne_zero] using congrArg Prod.fst h3
    have hcos : Real.cos (2 * π * t) ≠ 0 := fun h0 => by
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      rw [hsin, h0] at this
      norm_num at this
    have h4 := congrArg Prod.snd h3
    simp only [hsin] at h4
    simp [Real.pi_ne_zero, Complex.exp_ne_zero] at h4
    exact hcos (Complex.ofReal_eq_zero.1 (by push_cast; exact h4))

/-- The clasp loop comes from a loop pattern, and it is a pattern in the sense of
`Knot.IsPattern`. -/
theorem isPattern_claspLoop : (∀ t, ‖(claspLoop t).2‖ < 1) ∧
    Knot.IsPattern (imageOf claspLoop) := by
  have hn : ∀ t, ‖(claspLoop t).2‖ < 1 := fun t => by
    rw [claspLoop, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_two]
    linarith [Real.abs_sin_le_one (2 * π * t)]
  refine ⟨hn, (isPattern_imageOf_iff isLoopPattern_claspLoop hn).2 fun ⟨b, hb, hsub⟩ =>
    Knot.Pattern.not_range_claspCurve_subset_range hb ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = z :=
    ⟨(2 * π)⁻¹ * Complex.arg z, by rw [mul_inv_cancel_left₀ two_pi_pos.ne', Circle.exp_arg]⟩
  exact image_subset_range _ _ (hsub ⟨t, claspCurve_exp t⟩)

end Published3.Links.LoopPattern
