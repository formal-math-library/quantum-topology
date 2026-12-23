/-
The coordinates of the second band of a crossing change.
-/
import Canon.Lemmas.Lasagna.Twist.Crossing
import Canon.Lemmas.Lasagna.Twist.Winding.Oval
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface

/-!
# The second plane

In the picture of a crossing change the vertical line over `1` lies in the plane of the real axis
and the height.  `Lasagna.Winding.secondMap` gives coordinates in which this is the picture plane,
the vertical line is the graph `re w = -4 + 25/4 * heightBump (im w)`, the straight line over
`-4` pierces it at `-13/2` and the oval at `1/2` and at a point right of `3`.  So the band that
joins the vertical line with a small circle round one of the oval's points is again the band of
`Lasagna.Winding.bandLevel`.

## Main definitions

* `Lasagna.Winding.secondMap`, `Lasagna.Winding.secondInv`: the coordinates and their inverse.
* `Lasagna.Winding.secondDomain`: the coordinates off the straight line and the oval.

## Main results

* `Lasagna.Winding.secondInv_graphPoint`, `Lasagna.Winding.secondMap_graphPoint`: the two lines.
* `Lasagna.Winding.mem_secondDomain_of_bandLevel`: the band avoids the line and the oval.
-/

open Set Lasagna.LevelSheet
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.Winding

/-- The coordinates of the second plane: the plane `im w = 0`, sheared along the height. -/
def secondMap (p : Slice) : Slice :=
  (((1 + 4 / 7 * (p.1.re - 25 / 4 * heightBump p.1.im + 4) : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I,
    p.1.im)

/-- The inverse of the coordinates of the second plane. -/
def secondInv (p : Slice) : Slice :=
  (((7 / 4 * (p.1.re - 1) - 4 + 25 / 4 * heightBump p.2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I,
    p.1.im)

/-- The coordinates are smooth. -/
theorem contDiff_secondMap : ContDiff ℝ ∞ secondMap := by
  refine ContDiff.prodMk ((Complex.ofRealCLM.contDiff.comp ?_).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
    (Complex.imCLM.contDiff.comp contDiff_fst)
  exact contDiff_const.add (contDiff_const.mul (((Complex.reCLM.contDiff.comp contDiff_fst).sub
    (contDiff_const.mul (contDiff_heightBump.comp
      (Complex.imCLM.contDiff.comp contDiff_fst)))).add contDiff_const))

/-- The inverse coordinates are smooth. -/
theorem contDiff_secondInv : ContDiff ℝ ∞ secondInv := by
  refine ContDiff.prodMk ((Complex.ofRealCLM.contDiff.comp ?_).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
    (Complex.imCLM.contDiff.comp contDiff_fst)
  exact ((contDiff_const.mul ((Complex.reCLM.contDiff.comp contDiff_fst).sub contDiff_const)).sub
    contDiff_const).add (contDiff_const.mul (contDiff_heightBump.comp contDiff_snd))

/-- The inverse undoes the coordinates. -/
theorem secondInv_secondMap (p : Slice) : secondInv (secondMap p) = p := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [secondInv, secondMap]
  ring

/-- The coordinates undo the inverse. -/
theorem secondMap_secondInv (p : Slice) : secondMap (secondInv p) = p := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [secondInv, secondMap]
  ring

/-- The coordinates are injective. -/
theorem secondMap_injective : Function.Injective secondMap :=
  Function.LeftInverse.injective secondInv_secondMap

/-- The coordinates are an immersion. -/
theorem fderiv_secondMap_injective (p : Slice) :
    Function.Injective (fderiv ℝ secondMap p) := by
  have d := contDiff_secondMap.differentiable (by simp) p
  have d' := contDiff_secondInv.differentiable (by simp) (secondMap p)
  have e : (fderiv ℝ secondInv (secondMap p)).comp (fderiv ℝ secondMap p) =
      ContinuousLinearMap.id ℝ Slice := by
    rw [← fderiv_comp p d' d, show secondInv ∘ secondMap = id from funext secondInv_secondMap,
      fderiv_id]
  exact Function.LeftInverse.injective (g := fderiv ℝ secondInv (secondMap p))
    fun v => congrArg (fun φ => φ v) e

/-- The vertical line is the right-hand graph of the second plane. -/
theorem secondMap_graphPoint (r : ℝ) : secondMap (graphPoint (25 / 4) r) = ((1 : ℂ), r) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [secondMap, graphPoint]

/-- The straight line pierces the second plane left of the picture. -/
theorem secondInv_graphPoint (y : ℝ) :
    secondInv (graphPoint 0 y) = ((((-13 / 2 : ℝ) : ℂ)), y) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [secondInv, graphPoint, heightBump_zero]
  norm_num

/-- The normal of the second plane is the imaginary direction. -/
theorem fderiv_secondMap_normal (p : Slice) :
    fderiv ℝ secondMap p ((0 : ℂ), (1 : ℝ)) = (Complex.I, (0 : ℝ)) := by
  have h1 := (contDiff_secondMap.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℂ), (1 : ℝ))).const_add p) (by simp)
  have h2 : HasDerivAt (fun t : ℝ => secondMap p + t • ((Complex.I, (0 : ℝ)) : Slice))
      (Complex.I, (0 : ℝ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const ((Complex.I, (0 : ℝ)) : Slice)).const_add
      (secondMap p))
  have e : (secondMap ∘ fun t : ℝ => p + id t • ((0 : ℂ), (1 : ℝ))) =
      fun t => secondMap p + t • ((Complex.I, (0 : ℝ)) : Slice) := funext fun t => by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [secondMap]
  rw [e] at h1
  have h3 := h1.unique h2
  simpa using h3

/-- The coordinates off the straight line and the oval. -/
def secondDomain : Set Slice :=
  secondMap ⁻¹' (range (graphPoint 0) ∪ range fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice))ᶜ

/-- The domain is open. -/
theorem isOpen_secondDomain : IsOpen secondDomain := by
  refine IsOpen.preimage contDiff_secondMap.continuous
    (isOpen_compl_iff.2 (IsClosed.union ?_ ?_))
  · have : range (graphPoint 0) = {p : Slice | p.1.re = -4 ∧ p.2 = 0} := by
      ext p
      constructor
      · rintro ⟨y, rfl⟩
        simp [graphPoint]
      · rintro ⟨h1, h2⟩
        exact ⟨p.1.im, Prod.ext (Complex.ext (by simp [graphPoint, h1]) (by simp [graphPoint]))
          (by simp [graphPoint, h2])⟩
    rw [this]
    exact (isClosed_eq (Complex.continuous_re.comp continuous_fst) continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
  · have hc : Continuous fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice) :=
      contDiff_ovalPoint.continuous.prodMk continuous_const
    have hp : Function.Periodic (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) (2 * Real.pi) :=
      fun θ => by simp [periodic_ovalPoint θ]
    exact (hp.compact_of_continuous Real.two_pi_pos.ne' hc).isClosed

/-- Where the oval meets the middle line it is at one of its ends. -/
theorem ovalPoint_re_of_im_eq_zero {θ : ℝ} (h : (ovalPoint θ).im = 0) :
    (ovalPoint θ).re = 0 ∨ (ovalPoint θ).re = Real.sqrt 7 - 1 := by
  rw [im_ovalPoint, neg_eq_zero, mul_eq_zero, mul_eq_zero] at h
  have hs : Real.sin θ = 0 := (h.resolve_right (ovalStretch_pos θ).ne').resolve_left
    ovalRadius_pos.ne'
  rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc
  · left
    rw [re_ovalPoint, ovalRe, hc]
    ring
  · right
    rw [re_ovalPoint, ovalRe, hc, ovalRadius]
    ring

/-- **A point of the second plane off the two rays and inside the picture is off the straight
line and the oval.** -/
theorem mem_secondDomain {w : ℂ}
    (h : w.im ≠ 0 ∨ (w.re ≠ -13 / 2 ∧ w.re ≠ 1 / 2 ∧ w.re < 3)) :
    ((w, (0 : ℝ)) : Slice) ∈ secondDomain := by
  rintro (⟨y, hy⟩ | ⟨θ, hθ⟩)
  · have e := congrArg secondInv hy
    rw [secondInv_secondMap, secondInv_graphPoint] at e
    obtain ⟨e1, -⟩ := Prod.ext_iff.1 e
    subst e1
    exact h.elim (fun h => h (by simp)) fun h => h.1 (by simp)
  · have h1 := congrArg Prod.fst hθ
    have h2 := congrArg Prod.snd hθ
    have him : (ovalPoint θ).im = 0 := by
      have := congrArg Complex.im h1
      simpa [secondMap] using this
    have hre := congrArg Complex.re h1
    have hy : w.im = 0 := by simpa [secondMap] using h2.symm
    rcases h with h | h
    · exact h hy
    simp only [secondMap, hy, heightBump_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      mul_one] at hre
    rcases ovalPoint_re_of_im_eq_zero him with e | e <;> rw [e] at hre
    · exact h.2.1 (by linarith)
    · have h7 : (18 / 7 : ℝ) < Real.sqrt 7 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith [h.2.2]

/-- The zeros of the band and the pictures of its families lie in the domain of the second
plane. -/
theorem mem_secondDomain_of_bandLevel {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (h : bandLevel s w = 0) : ((w, (0 : ℝ)) : Slice) ∈ secondDomain := by
  refine mem_secondDomain ?_
  rcases eq_or_ne w.im 0 with hy | hy
  · refine Or.inr ⟨fun e => ?_, fun e => ?_, lt_of_not_ge fun e => ?_⟩
    · exact bandLevel_ne_zero hs hy (Or.inl (by linarith)) h
    · exact bandLevel_ne_zero hs hy (Or.inr (Or.inl ⟨by linarith, by linarith⟩)) h
    · exact bandLevel_ne_zero hs hy (Or.inr (Or.inr e)) h
  · exact Or.inl hy

/-- The domain of the passing family lies in the second plane's domain. -/
theorem mem_secondDomain_of_mem_passDomain {w : ℂ} (h : w ∈ passDomain) :
    ((w, (0 : ℝ)) : Slice) ∈ secondDomain := by
  refine mem_secondDomain ?_
  rcases eq_or_ne w.im 0 with hy | hy
  · have h2 : ¬ (w.im = 0 ∧ (w.re ≤ 1 ∨ 3 ≤ w.re)) := h.2
    refine Or.inr ⟨fun e => ?_, fun e => ?_, lt_of_not_ge fun e => ?_⟩
    · exact h2 ⟨hy, Or.inl (by linarith)⟩
    · exact h2 ⟨hy, Or.inl (by linarith)⟩
    · exact h2 ⟨hy, Or.inr e⟩
  · exact Or.inl hy

end Lasagna.Winding

end
