/-
The value of a closed ribbon in the plane.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.PlaneLoop
import Canon.Lemmas.Skein.SLnCounit.InteriorUnknot

/-!
# The value of a plane loop

A simple closed curve in the open square that is deformed into a circle run counterclockwise has,
as a closed ribbon of colour `U` framed to the front, the dimension of `U` as its value.

## Main results

* `FurtherTheory.FRSCorrelator.presentedVal_eq_of_family`: a smooth family of plane loops keeps
  the value.
* `FurtherTheory.FRSCorrelator.presentedVal_planeLoop`: the value is the dimension.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Skein.SLnCounit
open scoped ContDiff

universe w v u

noncomputable section

namespace FurtherTheory.FRSCorrelator

/-- A circle of radius less than `1 / 2` is a plane loop, from whichever point it starts. -/
theorem isPlaneLoop_roundLoop {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 2) (a : ℝ) :
    IsPlaneLoop fun s => roundLoop r (s + a) := by
  have hd : ∀ s, HasDerivAt (fun s => roundLoop r (s + a))
      (-(r * (Real.cos (2 * Real.pi * (s + a)) * (2 * Real.pi))),
        r * (-Real.sin (2 * Real.pi * (s + a)) * (2 * Real.pi))) s := fun s => by
    have hi : HasDerivAt (fun s : ℝ => 2 * Real.pi * (s + a)) (2 * Real.pi) s := by
      simpa using ((hasDerivAt_id s).add_const a).const_mul (2 * Real.pi)
    exact ((hi.sin.const_mul r).const_sub (1 / 2)).prodMk ((hi.cos.const_mul r).const_add (1 / 2))
  refine ⟨?_, fun s => ?_, fun s e => ?_, fun s hs s' hs' e => ?_, fun s => ?_⟩
  · unfold roundLoop
    fun_prop
  · simp only [roundLoop, show 2 * Real.pi * (s + 1 + a) = 2 * Real.pi * (s + a) + 2 * Real.pi by
      ring, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [(hd s).deriv] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have hp : r * (2 * Real.pi) ≠ 0 := by positivity
    have hc : Real.cos (2 * Real.pi * (s + a)) = 0 :=
      (mul_eq_zero.1 (show r * (2 * Real.pi) * Real.cos (2 * Real.pi * (s + a)) = 0 by
        simp only [Prod.fst_zero] at e1
        linarith)).resolve_left hp
    have hs : Real.sin (2 * Real.pi * (s + a)) = 0 :=
      (mul_eq_zero.1 (show r * (2 * Real.pi) * Real.sin (2 * Real.pi * (s + a)) = 0 by
        simp only [Prod.snd_zero] at e2
        linarith)).resolve_left hp
    simpa [hc, hs] using Real.sin_sq_add_cos_sq (2 * Real.pi * (s + a))
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have hs0 : Real.sin (2 * Real.pi * (s + a)) = Real.sin (2 * Real.pi * (s' + a)) :=
      mul_left_cancel₀ h0.ne' (by simp only [roundLoop] at e1; linarith)
    have hc : Real.cos (2 * Real.pi * (s + a)) = Real.cos (2 * Real.pi * (s' + a)) :=
      mul_left_cancel₀ h0.ne' (by simp only [roundLoop] at e2; linarith)
    obtain ⟨k, hk⟩ := roundStrand_eq_iff.1
      (show roundStrand (s + a) = roundStrand (s' + a) by simp only [roundStrand, hc, hs0])
    have h1' : (-2 : ℤ) < k := by exact_mod_cast (show (-2 : ℝ) < k by linarith [hs.1, hs'.2])
    have h2' : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by linarith [hs.2, hs'.1])
    have hk' : s - s' = k := by linarith
    interval_cases k
    · exact Or.inr (by rw [hk']; norm_num)
    · exact Or.inl (by simpa [sub_eq_zero] using hk')
    · exact Or.inr (by rw [hk']; norm_num)
  · have hs := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * (s + a)))
    have hc := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * (s + a)))
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [roundLoop] <;> nlinarith [hs.1, hs.2, hc.1, hc.2]

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A smooth family of plane loops keeps the value.** -/
theorem presentedVal_eq_of_family (hθ : TensorCat.IsRibbon θ) {c c' : ℝ → ℝ × ℝ}
    (hc : IsPlaneLoop c) (hc' : IsPlaneLoop c') {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsPlaneLoop fun s => F (u, s)) (h0 : ∀ s, F (0, s) = c s)
    (h1 : ∀ s, F (1, s) = c' s) (U : C) :
    (Diagram.ofLoops hc.isLoopSystem fun _ => U).presentedVal hθ
        Boundary.isCentred_empty Boundary.isCentred_empty =
      (Diagram.ofLoops hc'.isLoopSystem fun _ => U).presentedVal hθ
        Boundary.isCentred_empty Boundary.isCentred_empty := by
  obtain rfl : (fun s => F (0, s)) = c := funext h0
  obtain rfl : (fun s => F (1, s)) = c' := funext h1
  exact (Diagram.isDeformableTo_ofLoops (γ := fun _ z => ((1 / 2 : ℝ), F z))
    (ν := fun _ _ => (1, 0, 0)) (fun _ => contDiff_const.prodMk hF) (fun _ => contDiff_const)
    (fun u hu => (h u hu).isLoopSystem) fun _ => U).presentedVal_eq hθ _ _

/-- The value of the round annulus is the dimension of its colour. -/
theorem presentedVal_roundAnnulus {k : Type w} [CommRing k] [Linear k C]
    (hθ : TensorCat.IsRibbon θ) (U : C) {a : k}
    (ha : TensorCat.ribbonDim θ U = a • 𝟙 (𝟙_ C)) :
    (Diagram.roundAnnulus U true).presentedVal hθ
      Boundary.isCentred_empty Boundary.isCentred_empty = a • 𝟙 _ := by
  obtain ⟨D, hD, hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus U
  rw [← (hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty).presentedVal_eq hθ]
  have h := RibbonDiagramB.hasValue_presentedVal hθ
    (RibbonDiagramB.id (FreeMonoidalCategory.of (U, true))).closure D hD
  have he : RibbonDiagramB.eval θ
      (RibbonDiagramB.id (FreeMonoidalCategory.of (U, true))).closure = a • 𝟙 (𝟙_ C) := by
    rw [← ha, RibbonDiagramB.eval_closure, TensorCat.ribbonDim,
      TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
    rfl
  rw [he] at h
  refine h.trans ?_
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  rfl

/-- The circle of radius `1 / 6` in the plane of the centres has the dimension as its value. -/
theorem presentedVal_roundLoop {k : Type w} [CommRing k] [Linear k C]
    (hθ : TensorCat.IsRibbon θ) {c : ℝ → ℝ × ℝ} (h : IsPlaneLoop c)
    (hc : ∀ s, c s = roundLoop (1 / 6) s) (U : C) {a : k}
    (ha : TensorCat.ribbonDim θ U = a • 𝟙 (𝟙_ C)) :
    (Diagram.ofLoops h.isLoopSystem fun _ => U).presentedVal hθ
      Boundary.isCentred_empty Boundary.isCentred_empty = a • 𝟙 _ := by
  have h0 : (Diagram.ofLoops (isLoopSystem_turnedStrand (left_mem_Icc.2 zero_le_one))
      fun _ => U).figure = (Diagram.roundAnnulus U true).figure := by
    rw [Diagram.figure_ofLoops, iUnion_const, turnedStrand_zero.1, turnedStrand_zero.2]
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun z => ⟨False.elim, ?_⟩)
    · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨(0 : Fin 1), s, hs, a, ha, b, hb, e, rfl⟩
    · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨s, hs, a, ha, b, hb, e, rfl⟩
    · rintro ⟨d, -⟩
      exact d.elim0
  have h1 : (Diagram.ofLoops h.isLoopSystem fun _ => U).figure =
      (Diagram.ofLoops (isLoopSystem_turnedStrand (right_mem_Icc.2 zero_le_one))
        fun _ => U).figure := by
    rw [Diagram.figure_ofLoops, Diagram.figure_ofLoops, iUnion_const, iUnion_const,
      (turnedStrand_one 0).2]
    refine congrArg (fun γ => ((curveFigure γ (fun _ => (1, 0, 0)) 1 U).1, ∅)) (funext fun s => ?_)
    norm_num [hc, roundLoop, turnedStrand, turnX, turnY]
    ring
  rw [Diagram.presentedVal_eq_of_figure_eq hθ _ _ h1, ← (Diagram.isDeformableTo_ofLoops
    (γ := fun _ => turnedStrand) (ν := fun _ z => turnZ z.1) (fun _ => contDiff_turnedStrand)
    (fun _ => by unfold turnZ; fun_prop) (fun t ht => isLoopSystem_turnedStrand ht)
    fun _ => U).presentedVal_eq hθ, Diagram.presentedVal_eq_of_figure_eq hθ _ _ h0]
  exact presentedVal_roundAnnulus hθ U ha

/-- **The value of a plane loop** that is deformed into a circle is the dimension of its colour. -/
theorem presentedVal_planeLoop {k : Type w} [CommRing k] [Linear k C]
    (hθ : TensorCat.IsRibbon θ) {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsPlaneLoop fun s => F (u, s)) {ρ : ℝ}
    (h0 : ∀ s, F (0, s) = roundLoop ρ s) (U : C) {a : k}
    (ha : TensorCat.ribbonDim θ U = a • 𝟙 (𝟙_ C)) :
    (Diagram.ofLoops (h 1 (right_mem_Icc.2 zero_le_one)).isLoopSystem fun _ => U).presentedVal hθ
      Boundary.isCentred_empty Boundary.isCentred_empty = a • 𝟙 _ := by
  have hρ := h 0 (left_mem_Icc.2 zero_le_one)
  simp only [h0] at hρ
  -- the radius
  have hr0 : 0 < |ρ| := abs_pos.2 fun e => hρ.deriv_ne_zero 0 (by
    rw [show roundLoop ρ = fun _ => (1 / 2, 1 / 2) from funext fun s => by simp [roundLoop, e]]
    exact deriv_const _ _)
  have hr1 : |ρ| < 1 / 2 := by
    have h1 := (hρ.mem_openSquare 0).2
    simp only [roundLoop, mul_zero, Real.cos_zero, mul_one] at h1
    exact abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  -- a circle of negative radius starts at the opposite point
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, ∀ s, roundLoop ρ s = roundLoop |ρ| (s + τ) := by
    rcases abs_choice ρ with e | e
    · exact ⟨0, fun s => by rw [e, add_zero]⟩
    · refine ⟨1 / 2, fun s => ?_⟩
      rw [e, roundLoop, roundLoop, show 2 * Real.pi * (s + 1 / 2) = 2 * Real.pi * s + Real.pi by
        ring, Real.sin_add_pi, Real.cos_add_pi]
      simp
  have h6 : IsPlaneLoop fun s => roundLoop (1 / 6) (s + 0) :=
    isPlaneLoop_roundLoop (by norm_num) (by norm_num) 0
  have hF1 := h 1 (right_mem_Icc.2 zero_le_one)
  rw [← presentedVal_eq_of_family hθ hρ hF1 hF h h0 (fun s => rfl) U,
    presentedVal_eq_of_family hθ hρ h6
      (F := fun z => roundLoop ((1 - z.1) * |ρ| + z.1 * (1 / 6)) (z.2 + (1 - z.1) * τ))
      (by unfold roundLoop; fun_prop) (fun u hu => isPlaneLoop_roundLoop
        (r := (1 - u) * |ρ| + u * (1 / 6)) (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
        ((1 - u) * τ))
      (fun s => by simp [hτ]) (fun s => by simp) U]
  exact presentedVal_roundLoop hθ h6 (fun s => by rw [add_zero]) U ha

end FurtherTheory.FRSCorrelator

end
